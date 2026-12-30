/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Normal
public import Mathlib.Topology.Connected.PathConnected

/-!
# The repair, and paths to normalized weights

The sequential repair can be done along a path of constant loss. From a live tuple there is a path that
does not raise the loss to the normalized weights with the same matrices `A_j`. This is Section 1 of the
written proof. The file proves `repair_facts`.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open MeasureTheory ProbabilityTheory
open scoped Matrix

universe u

variable {N : Network}

/-! ### Changes that do not alter the network map -/

lemma isZeroUnit_succ (W : Weights N) (j : Fin N.L) (i : Fin (N.dim j.succ)) :
    IsZeroUnit N W j.succ i ↔ W.1 j i = 0 := Iff.rfl

lemma isZeroUnit_cast {W : Weights N} {m m' : Fin (N.L + 1)} (hm : m = m') {k : Fin (N.dim m)}
    {k' : Fin (N.dim m')} (hk : k.val = k'.val) : IsZeroUnit N W m k ↔ IsZeroUnit N W m' k' := by
  subst hm
  rw [Fin.ext hk]

lemma maskedPrefix_eq_zero (D : ∀ j : Fin N.L, Fin (N.n j) → ℝ) {W : Weights N} {m : Fin (N.L + 1)}
    {k : Fin (N.dim m)} (h : IsZeroUnit N W m k) (c : Fin N.d) : maskedPrefix N D W m k c = 0 := by
  induction m using Fin.cases with
  | zero => exact h.elim
  | succ j =>
    have h' : W.1 j k = 0 := h
    refine (maskedPrefix_succ_apply D W j k c).trans ?_
    rw [Matrix.mul_apply]
    simp [h']

/-- Entries in the columns of zero units do not matter. -/
lemma maskedProduct_congr_columns (D : ∀ j : Fin N.L, Fin (N.n j) → ℝ) {X Y : Weights N}
    (h : ∀ l i k, Y.1 l i k = X.1 l i k ∨ (IsZeroUnit N X l.castSucc k ∧ IsZeroUnit N Y l.castSucc k))
    (h' : ∀ i k, Y.2 i k = X.2 i k ∨
      (IsZeroUnit N X (Fin.last N.L) k ∧ IsZeroUnit N Y (Fin.last N.L) k)) :
    maskedProduct N D Y = maskedProduct N D X := by
  have key : ∀ m, maskedPrefix N D Y m = maskedPrefix N D X m := by
    intro m
    induction m using Fin.induction with
    | zero => rfl
    | succ l ih =>
      rw [maskedPrefix_succ, maskedPrefix_succ]
      congr 1
      ext i c
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases h l i k with e | ⟨e1, e2⟩
      · rw [e, ih]
      · rw [maskedPrefix_eq_zero D e1, maskedPrefix_eq_zero D e2, mul_zero, mul_zero]
  rw [maskedProduct_eq, maskedProduct_eq]
  ext i c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases h' i k with e | ⟨e1, e2⟩
  · rw [e, key]
  · rw [maskedPrefix_eq_zero D e1, maskedPrefix_eq_zero D e2, mul_zero, mul_zero]

/-- All outgoing entries of the unit `k` of layer `m` are zero. -/
def OutZero (X : Weights N) (m : Fin (N.L + 1)) (k : Fin (N.dim m)) : Prop :=
  (∀ (l : Fin N.L) (k' : Fin (N.dim l.castSucc)), l.castSucc = m → k'.val = k.val → ∀ i, X.1 l i k' = 0) ∧
    ∀ k' : Fin (N.dim (Fin.last N.L)), Fin.last N.L = m → k'.val = k.val → ∀ i, X.2 i k' = 0

/-- The rows of units without outgoing entries do not matter. -/
lemma maskedProduct_congr_rows (D : ∀ j : Fin N.L, Fin (N.n j) → ℝ) {X Y : Weights N}
    (h : ∀ l i, Y.1 l i = X.1 l i ∨ (OutZero X l.succ i ∧ OutZero Y l.succ i)) (h' : Y.2 = X.2) :
    maskedProduct N D Y = maskedProduct N D X := by
  have key : ∀ m k, (∀ c, maskedPrefix N D Y m k c = maskedPrefix N D X m k c) ∨
      (OutZero X m k ∧ OutZero Y m k) := by
    intro m
    induction m using Fin.induction with
    | zero => exact fun k => Or.inl fun c => rfl
    | succ l ih =>
      intro i
      rcases h l i with e | e
      · left
        intro c
        refine (maskedPrefix_succ_apply D Y l i c).trans (Eq.trans ?_ (maskedPrefix_succ_apply D X l i c).symm)
        rw [Matrix.mul_apply, Matrix.mul_apply, e]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rcases ih k with e' | ⟨e1, e2⟩
        · rw [e' c]
        · have h1 := e1.1 l k rfl rfl i
          rw [h1, zero_mul, zero_mul]
      · exact Or.inr e
  rw [maskedProduct_eq, maskedProduct_eq, h']
  ext i c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases key _ k with e | ⟨e1, e2⟩
  · rw [e c]
  · rw [e1.2 k rfl rfl i, zero_mul, zero_mul]

section loss

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ}

lemma loss_congr {X Y : Weights N} (h : ∀ D, maskedProduct N D Y = maskedProduct N D X) :
    loss N μ ξ Y = loss N μ ξ X := by simp only [loss, h]

lemma continuous_loss (hξ : IsMaskFamily N μ ξ) : Continuous (loss N μ ξ) := by
  have h1 : ∀ m, Continuous fun W : Weights N => meanPrefix N W m := by
    intro m
    induction m using Fin.induction with
    | zero => exact continuous_const
    | succ j ih => exact ((continuous_apply j).comp continuous_fst).matrix_mul ih
  have h2 : ∀ m, Continuous fun W : Weights N => secondMoment N W m := by
    intro m
    induction m using Fin.induction with
    | zero => exact continuous_const
    | succ j ih =>
      have hW : Continuous fun W : Weights N => W.1 j := (continuous_apply j).comp continuous_fst
      have hP : Continuous fun W : Weights N => W.1 j * secondMoment N W j.castSucc * (W.1 j)ᵀ :=
        (hW.matrix_mul ih).matrix_mul hW.matrix_transpose
      exact hP.add ((Continuous.matrix_diagonal
        (continuous_pi fun i => hP.matrix_elem i i)).const_smul (N.a j))
  have e : loss N μ ξ = fun W => N.d - 2 * (W.2 * meanPrefix N W (Fin.last N.L)).trace +
      (W.2 * secondMoment N W (Fin.last N.L) * W.2ᵀ).trace := funext fun W => loss_eq hξ W
  rw [e]
  exact (continuous_const.sub (continuous_const.mul (continuous_snd.matrix_mul (h1 _)).matrix_trace)).add
    ((continuous_snd.matrix_mul (h2 _)).matrix_mul continuous_snd.matrix_transpose).matrix_trace

/-- A segment of weights. -/
lemma joinedIn_segment {T : Set (Weights N)} {X Y : Weights N}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, X + t • (Y - X) ∈ T) : JoinedIn T X Y := by
  refine JoinedIn.ofLine (f := fun t => X + t • (Y - X)) (by fun_prop) (by simp) (by simp) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

/-- One step of the repair along a path of constant loss. -/
lemma IsRepairStep.joinedIn {j : Fin N.L} {X Y : Weights N} (h : IsRepairStep N j X Y) :
    JoinedIn {W | loss N μ ξ W = loss N μ ξ X} X Y := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  let X' : Weights N := (fun l => if l = j then X.1 l else Y.1 l, Y.2)
  have ne_succ : j.castSucc ≠ j.succ := ne_of_lt (Fin.castSucc_lt_succ)
  -- first the outgoing columns, then the rows
  have s1 : ∀ t : ℝ, ∀ D, maskedProduct N D (X + t • (X' - X)) = maskedProduct N D X := by
    intro t D
    have hj : (X + t • (X' - X)).1 j = X.1 j := by
      ext i k; simp [X']
    have hz : ∀ {m : Fin (N.L + 1)} {k : Fin (N.dim m)}, m = j.succ → IsZeroUnit N X m k →
        IsZeroUnit N (X + t • (X' - X)) m k := by
      rintro m k rfl hk
      rw [isZeroUnit_succ] at hk ⊢
      rw [hj, hk]
    refine maskedProduct_congr_columns D (fun l i k => ?_) fun i k => ?_
    · by_cases hl : l = j
      · subst hl; left; rw [hj]
      · by_cases hk : l.castSucc = j.succ ∧ IsZeroUnit N X l.castSucc k
        · exact Or.inr ⟨hk.2, hz hk.1 hk.2⟩
        · left
          have := (h2 l hl i k).2 hk
          simp [X', hl, this]
    · by_cases hk : Fin.last N.L = j.succ ∧ IsZeroUnit N X (Fin.last N.L) k
      · exact Or.inr ⟨hk.2, hz hk.1 hk.2⟩
      · left
        have := (h3 i k).2 hk
        simp [X', this]
  have s2 : ∀ t : ℝ, ∀ D, maskedProduct N D (X' + t • (Y - X')) = maskedProduct N D X' := by
    intro t D
    refine maskedProduct_congr_rows D (fun l i => ?_) (by simp [X'])
    by_cases hl : l = j
    · subst hl
      by_cases hi : X.1 l i = 0
      · have hout : ∀ Z : Weights N, (∀ l', l' ≠ l → Z.1 l' = Y.1 l') → Z.2 = Y.2 →
            OutZero Z l.succ i := by
          intro Z hZ hZ'
          refine ⟨fun l' k' hl' hk' i' => ?_, fun k' hl' hk' i' => ?_⟩
          · have hne : l' ≠ l := by rintro rfl; exact ne_succ hl'
            rw [hZ l' hne]
            exact (h2 l' hne i' k').1 ⟨hl', (isZeroUnit_cast hl' hk').2 hi⟩
          · rw [hZ']
            exact (h3 i' k').1 ⟨hl', (isZeroUnit_cast hl' hk').2 hi⟩
        right
        refine ⟨hout X' (fun l' hl' => by simp [X', hl']) rfl, hout _ (fun l' hl' => ?_) ?_⟩
        · simp [X', hl']
        · simp [X']
      · left
        have := (h1 i).1 hi
        funext k
        simp [X', this]
    · left
      simp [X', hl]
  have e : loss N μ ξ X' = loss N μ ξ X := loss_congr fun D => by simpa using s1 1 D
  exact (joinedIn_segment fun t _ => loss_congr (s1 t)).trans
    (joinedIn_segment fun t _ => (loss_congr (s2 t)).trans e)

/-- The repair along a path of constant loss. -/
theorem IsRepair.joinedIn {W V : Weights N} (h : IsRepair N W V) :
    JoinedIn {X | loss N μ ξ X = loss N μ ξ W} W V := by
  obtain ⟨X, h0, h1, hs⟩ := h
  have key : ∀ m, JoinedIn {Y | loss N μ ξ Y = loss N μ ξ W} W (X m) := by
    intro m
    induction m using Fin.induction with
    | zero => rw [h0]; exact JoinedIn.refl rfl
    | succ j ih =>
      have := (hs j).joinedIn (μ := μ) (ξ := ξ)
      rw [show loss N μ ξ (X j.castSucc) = loss N μ ξ W from ih.target_mem] at this
      exact ih.trans this
  rw [← h1]
  exact key _

end loss

lemma dim_pos (N : Network) (m : Fin (N.L + 1)) : 0 < N.dim m := by
  induction m using Fin.cases with
  | zero => exact lt_of_lt_of_le two_pos N.two_le_d
  | succ j => exact lt_of_lt_of_le two_pos (N.two_le_n j)

lemma exists_isRepairStep (j : Fin N.L) (X : Weights N) : ∃ Y, IsRepairStep N j X Y := by
  classical
  refine ⟨(fun l i k => if l = j then (if X.1 l i = 0 then 1 else X.1 l i k) else
      if l.castSucc = j.succ ∧ IsZeroUnit N X l.castSucc k then 0 else X.1 l i k,
    fun i k => if Fin.last N.L = j.succ ∧ IsZeroUnit N X (Fin.last N.L) k then 0 else X.2 i k), ?_, ?_, ?_⟩
  · intro i
    constructor
    · intro hi; funext k; simp [hi]
    · intro hi h0
      have := congrFun h0 ⟨0, dim_pos N _⟩
      simp [hi] at this
  · intro l hl i k
    constructor
    · intro hk; simp [hl, hk]
    · intro hk; simp only [hl, ite_false, ite_eq_right hk]
  · intro i k
    constructor
    · intro hk; simp [hk]
    · intro hk; simp only [ite_eq_right hk]

lemma exists_isRepair (W : Weights N) : ∃ V, IsRepair N W V := by
  choose R hR using fun j : Fin N.L => exists_isRepairStep (N := N) j
  exact ⟨_, fun m => Fin.induction (motive := fun _ => Weights N) W (fun j X => R j X) m, rfl, rfl,
    fun j => hR j _⟩

lemma IsRepair.isLive {W V : Weights N} (h : IsRepair N W V) : IsLive N V := by
  obtain ⟨X, h0, h1, hs⟩ := h
  have key : ∀ m : Fin (N.L + 1), ∀ j : Fin N.L, j.val < m.val → ∀ i, (X m).1 j i ≠ 0 := by
    intro m
    induction m using Fin.induction with
    | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
    | succ l ih =>
      intro j hj i
      by_cases hl : j = l
      · subst hl
        by_cases hi : (X j.castSucc).1 j i = 0
        · exact ((hs j).1 i).2 hi
        · rw [((hs j).1 i).1 hi]; exact hi
      · have hlt : j.val < l.val := by
          have : j.val ≠ l.val := fun h => hl (Fin.ext h)
          simp only [Fin.val_succ] at hj
          omega
        have hne : ∀ k, ¬ (j.castSucc = l.succ ∧ IsZeroUnit N (X l.castSucc) j.castSucc k) := by
          rintro k ⟨h, -⟩
          have := congrArg Fin.val h
          simp at this
          omega
        have : (X l.succ).1 j i = (X l.castSucc).1 j i := by
          funext k; exact ((hs l).2.1 j hl i k).2 (hne k)
        rw [this]
        exact ih j hlt i
  intro j i
  rw [← h1]
  exact key _ j j.2 i

lemma IsRepair.eq_of_isLive {W V : Weights N} (h : IsRepair N W V) (hW : IsLive N W) : V = W := by
  obtain ⟨X, h0, h1, hs⟩ := h
  have key : ∀ m, X m = W := by
    intro m
    induction m using Fin.induction with
    | zero => exact h0
    | succ l ih =>
      obtain ⟨a1, a2, a3⟩ := hs l
      rw [ih] at a1 a2 a3
      refine Prod.ext (funext fun j => ?_) ?_
      · by_cases hl : j = l
        · subst hl; funext i; exact (a1 i).1 (hW j i)
        · ext i k; exact (a2 j hl i k).2 fun h => not_isZeroUnit_of_isLive hW _ _ h.2
      · ext i k; exact (a3 i k).2 fun h => not_isZeroUnit_of_isLive hW _ _ h.2
  rw [← h1]
  exact key _

/-- **The repair.** See `Challenge.lean`. -/
theorem repair_facts (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (hξ : IsMaskFamily N μ ξ) (W : Weights N) :
    (∃ V, IsRepair N W V) ∧
    ∀ V, IsRepair N W V → IsLive N V ∧ loss N μ ξ V = loss N μ ξ W ∧ (IsLive N W → V = W) :=
  ⟨exists_isRepair W, fun _ hV => ⟨hV.isLive, (hV.joinedIn (μ := μ) (ξ := ξ)).target_mem, hV.eq_of_isLive⟩⟩

/-! ### From live weights to normalized weights -/

section normal

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ}

/-- The normalized weights of a tuple with unit rows: all row norms are one. -/
noncomputable def unitWeights (A : HiddenTuple N) : Weights N := weightsOf A fun _ _ => 1

lemma loss_unitWeights (hξ : IsMaskFamily N μ ξ) {A : HiddenTuple N} (hA : UnitRowTuple N A) :
    loss N μ ξ (unitWeights A) = N.d - tupleGain N A := loss_weightsOf hξ hA fun _ _ => one_pos

lemma continuousOn_weightsOf_comp {X : Type*} [TopologicalSpace X] {T : Set X} {A : X → HiddenTuple N}
    {S : X → ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ} (hA : ContinuousOn A T) (hS : ContinuousOn S T)
    (h : ∀ x ∈ T, ∀ j i, 0 < S x j i) : ContinuousOn (fun x => weightsOf (A x) (S x)) T := by
  have := ContinuousOn.comp (f := fun x => (A x, S x)) continuousOn_weightsOf (hA.prodMk hS) h
  exact this

lemma continuous_unitWeights : Continuous (unitWeights (N := N)) :=
  continuousOn_univ.1 (continuousOn_weightsOf_comp (A := fun A : HiddenTuple N => A)
    (S := fun _ _ _ => (1 : ℝ)) continuousOn_id continuousOn_const fun _ _ _ _ => one_pos)

/-- The change of the row norms at constant loss. -/
lemma joinedIn_scales (hξ : IsMaskFamily N μ ξ) {A : HiddenTuple N}
    {S S' : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ} (hA : UnitRowTuple N A) (hS : ∀ j i, 0 < S j i)
    (hS' : ∀ j i, 0 < S' j i) :
    JoinedIn {W | loss N μ ξ W = N.d - tupleGain N A} (weightsOf A S) (weightsOf A S') := by
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j i, 0 < S j i + t * (S' j i - S j i) := by
    intro t ht j i
    have h1 := hS j i
    have h2 := hS' j i
    rcases ht.2.eq_or_lt with h | h
    · rw [h]; linarith
    · nlinarith [mul_nonneg ht.1 h2.le, mul_pos (sub_pos.2 h) h1]
  refine JoinedIn.ofLine (f := fun t => weightsOf A fun j i => S j i + t * (S' j i - S j i))
    ?_ (by simp) (by simp) ?_
  · refine continuousOn_weightsOf_comp (A := fun _ => A)
      (S := fun t : ℝ => fun j i => S j i + t * (S' j i - S j i)) continuousOn_const ?_ hpos
    exact (continuous_pi fun j => continuous_pi fun i => by fun_prop).continuousOn
  · rintro _ ⟨t, ht, rfl⟩
    exact loss_weightsOf hξ hA (hpos t ht)

/-- From a live tuple to the normalized weights without an increase of the loss. -/
lemma Factors.joinedIn (hξ : IsMaskFamily N μ ξ) {W : Weights N} {A : HiddenTuple N}
    {S : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ} (h : Factors N W A S) :
    JoinedIn {X | loss N μ ξ X ≤ loss N μ ξ W} W (unitWeights A) := by
  let O : Matrix (Fin N.d) (Fin (N.dim (Fin.last N.L))) ℝ :=
    (fullTransfer N A)ᵀ * (scaledRoot N A S (Fin.last N.L))⁻¹
  have hO : O * scaledRoot N A S (Fin.last N.L) = (fullTransfer N A)ᵀ := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_scaledRoot_det h.pos _), Matrix.mul_one]
  have hf : ∀ O' : Matrix (Fin N.d) (Fin (N.dim (Fin.last N.L))) ℝ, Factors N (W.1, O') A S := fun O' =>
    ⟨h.pos, h.unit, h.eq⟩
  have h1 : JoinedIn {X | loss N μ ξ X ≤ loss N μ ξ W} W (W.1, O) := by
    refine joinedIn_segment fun t ht => ?_
    have e : W + t • (((W.1, O) : Weights N) - W) = (W.1, W.2 + t • (O - W.2)) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [e, Set.mem_ofPred_eq, (hf _).loss_eq hξ, h.loss_eq hξ]
    have e2 : (W.2 + t • (O - W.2)) * scaledRoot N A S (Fin.last N.L) - (fullTransfer N A)ᵀ =
        (1 - t) • (W.2 * scaledRoot N A S (Fin.last N.L) - (fullTransfer N A)ᵀ) := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, hO]
      module
    change _ + ((((W.2 + t • (O - W.2)) * scaledRoot N A S (Fin.last N.L) - (fullTransfer N A)ᵀ) *
      ((W.2 + t • (O - W.2)) * scaledRoot N A S (Fin.last N.L) - (fullTransfer N A)ᵀ)ᵀ).trace) ≤ _
    rw [e2, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      smul_eq_mul]
    have h3 := Factors.trace_mul_transpose_nonneg
      (W.2 * scaledRoot N A S (Fin.last N.L) - (fullTransfer N A)ᵀ)
    have h4 : (1 - t) * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
    have := mul_le_mul_of_nonneg_right h4 h3
    linarith
  have h2 : ((W.1, O) : Weights N) = weightsOf A S := (hf O).eq_weightsOf hO
  rw [h2] at h1
  refine h1.trans ((joinedIn_scales hξ h.unit h.pos fun _ _ => one_pos).mono fun X hX => ?_)
  have := h.le_loss hξ
  rw [Set.mem_ofPred_eq] at hX ⊢
  rw [hX]
  exact this

/-- From any tuple to normalized weights, by any repair. -/
theorem IsRepair.joinedIn_unitWeights (hξ : IsMaskFamily N μ ξ) {W V : Weights N} (h : IsRepair N W V) :
    UnitRowTuple N (normalizedWeight N V) ∧
    N.d - tupleGain N (normalizedWeight N V) ≤ loss N μ ξ W ∧
    JoinedIn {X | loss N μ ξ X ≤ loss N μ ξ W} W (unitWeights (normalizedWeight N V)) := by
  have hf := factors_of_isLive h.isLive
  have h1 := h.joinedIn (μ := μ) (ξ := ξ)
  have h2 := hf.le_loss hξ
  have h3 := hf.joinedIn hξ
  have e : loss N μ ξ V = loss N μ ξ W := h1.target_mem
  rw [e] at h2 h3
  exact ⟨hf.unit, h2, (h1.mono fun X hX => le_of_eq hX).trans h3⟩

/-- A path of tuples with unit rows and large gain is a path of weights with small loss. -/
lemma joinedIn_unitWeights_of_gain (hξ : IsMaskFamily N μ ξ) {A A' : HiddenTuple N} {g : ℝ}
    (h : JoinedIn {B | UnitRowTuple N B ∧ g ≤ tupleGain N B} A A') :
    JoinedIn {X | loss N μ ξ X ≤ N.d - g} (unitWeights A) (unitWeights A') :=
  (h.map continuous_unitWeights.continuousOn).mono (by
    rintro _ ⟨B, ⟨hB, hg⟩, rfl⟩
    rw [Set.mem_ofPred_eq, loss_unitWeights hξ hB]
    linarith)

end normal

end ExactDropoutLossBarriersBetweenArbitraryDeep
