/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Symmetry
public import ExactDropoutLossBarriersBetweenArbitraryDeep.Uniform
public import ExactDropoutLossBarriersBetweenArbitraryDeep.Rotations

/-!
# The uniform families

The tuples of `E_r` are the normalized weights of the tuples with `r` equal channels, for a certain choice
of the row norms. This gives their loss and rank, and `E_r` is connected up to hidden signed
permutations. The file proves `rank_levels`.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set
open scoped Matrix

universe u

variable {N : Network} {r : ℕ}

/-- The matrices `U, F_1, …, F_L` as one family over the layers. -/
def nodeFrame (U : Matrix (Fin N.d) (Fin r) ℝ) (F : ∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ)
    (m : Fin (N.L + 1)) : Matrix (Fin (N.dim m)) (Fin r) ℝ :=
  Fin.cases (motive := fun j => Matrix (Fin (N.dim j)) (Fin r) ℝ) U F m

/-- The numbers `1, c_1, …, c_L`. -/
noncomputable def nodeMass (N : Network) (r : ℕ) : Fin (N.L + 1) → ℝ := Fin.cons 1 fun i => (N.n i : ℝ) / r

/-- The weights of the family `E_r` with the data `U` and `F`. -/
noncomputable def familyWeights (N : Network) (r : ℕ) (U : Matrix (Fin N.d) (Fin r) ℝ)
    (F : ∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ) : Weights N :=
  (fun j => (nodeMass N r j.castSucc)⁻¹ • (nodeFrame U F j.succ * (nodeFrame U F j.castSucc)ᵀ),
    (gain N (fun j => N.n j / r) / nodeMass N r (Fin.last N.L)) • (U * (nodeFrame U F (Fin.last N.L))ᵀ))

/-- The conditions on the data of `E_r`. -/
structure FamilyData (N : Network) (r : ℕ) (U : Matrix (Fin N.d) (Fin r) ℝ)
    (F : ∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ) : Prop where
  orth : Uᵀ * U = 1
  row : ∀ j i, ∑ l, F j i l ^ 2 = 1
  frame : ∀ j, (F j)ᵀ * F j = ((N.n j : ℝ) / r) • (1 : Matrix (Fin r) (Fin r) ℝ)

lemma mem_uniformFamily {W : Weights N} :
    W ∈ uniformFamily N r ↔ ∃ U F, FamilyData N r U F ∧ W = familyWeights N r U F := by
  constructor
  · rintro ⟨U, F, h1, h2, h3, h4, h5⟩
    exact ⟨U, F, ⟨h1, h2, h3⟩, Prod.ext (funext h4) h5⟩
  · rintro ⟨U, F, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨U, F, h1, h2, h3, fun _ => rfl, rfl⟩

lemma nodeMass_pos (hr : 1 ≤ r) (m : Fin (N.L + 1)) : 0 < nodeMass N r m := by
  induction m using Fin.cases with
  | zero => exact one_pos
  | succ j => exact uniformRow_pos hr j

/-- The orthonormal columns `U_j = F_j / √c_j`. -/
noncomputable def unitFrame (r : ℕ) (U : Matrix (Fin N.d) (Fin r) ℝ)
    (F : ∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ) (m : Fin (N.L + 1)) :
    Matrix (Fin (N.dim m)) (Fin r) ℝ := (√(nodeMass N r m))⁻¹ • nodeFrame U F m

lemma smul_gram {n : ℕ} {F : Matrix (Fin n) (Fin r) ℝ} {c : ℝ} (hc : 0 < c)
    (h : Fᵀ * F = c • (1 : Matrix (Fin r) (Fin r) ℝ)) : ((√c)⁻¹ • F)ᵀ * ((√c)⁻¹ • F) = 1 := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul, ← mul_inv,
    Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne', one_smul]

namespace FamilyData

variable {U : Matrix (Fin N.d) (Fin r) ℝ} {F : ∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ}

lemma unitFrame_orth (h : FamilyData N r U F) (hr : 1 ≤ r) (m : Fin (N.L + 1)) :
    (unitFrame r U F m)ᵀ * unitFrame r U F m = 1 := by
  refine smul_gram (nodeMass_pos hr m) ?_
  induction m using Fin.cases with
  | zero => exact h.orth.trans (one_smul ℝ _).symm
  | succ j => exact h.frame j

/-- The normalized tuple `A_j = F_j U_{j-1}ᵀ`. -/
noncomputable def tuple (_ : FamilyData N r U F) : HiddenTuple N :=
  channelTuple (unitFrame r U F) fun _ => uniformRow N r

lemma tuple_eq (h : FamilyData N r U F) (hr : 1 ≤ r) (j : Fin N.L) :
    h.tuple j = nodeFrame U F j.succ * (unitFrame r U F j.castSucc)ᵀ := by
  have h1 : (Matrix.diagonal fun _ : Fin r => √(uniformRow N r j)) =
      √(uniformRow N r j) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [Matrix.smul_one_eq_diagonal]
  have h2 : √(uniformRow N r j) ≠ 0 := (Real.sqrt_pos.2 (uniformRow_pos hr j)).ne'
  change (√(uniformRow N r j))⁻¹ • nodeFrame U F j.succ * (Matrix.diagonal fun _ : Fin r => √(uniformRow N r j)) * _ = _
  rw [h1, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ h2, one_smul]

lemma channels (h : FamilyData N r U F) (hr : 1 ≤ r) :
    Channels h.tuple (unitFrame r U F) fun _ => uniformRow N r :=
  channels_channelTuple (h.unitFrame_orth hr) fun _ j => (uniformRow_pos hr j).le

lemma tuple_unit (h : FamilyData N r U F) (hr : 1 ≤ r) : UnitRowTuple N h.tuple := by
  refine channelTuple_unit (h.unitFrame_orth hr) fun j i => ?_
  have h1 := uniformRow_pos (N := N) hr j
  have h2 : ∑ k, unitFrame r U F j.succ i k ^ 2 = (uniformRow N r j)⁻¹ * ∑ k, F j i k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ((√(uniformRow N r j))⁻¹ * F j i k) ^ 2 = _
    rw [mul_pow, inv_pow, Real.sq_sqrt h1.le]
  have h3 : ∑ k, F j i k ^ 2 = 1 := h.row j i
  rw [h2, h3, mul_one]
  exact mul_inv_cancel₀ h1.ne'

end FamilyData

lemma sum_uniformRow (hr : 1 ≤ r) (j : Fin N.L) : ∑ _i : Fin r, uniformRow N r j = N.n j := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, uniformRow]
  have : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  field_simp

lemma tupleGain_uniform {A : HiddenTuple N} {U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ}
    (hr : 1 ≤ r) (hA : UnitRowTuple N A) (hc : Channels A U fun _ => uniformRow N r) :
    tupleGain N A = N.d - rankLoss N r := by
  rw [hc.gain_eq_sum hA (sum_uniformRow hr), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    rankLoss, sub_sub_cancel]
  rfl

/-- The row norms `s_j` of the family. -/
noncomputable def familyScale (N : Network) (r : ℕ) (m : Fin (N.L + 1)) : ℝ :=
  ∏ j : Fin N.L, if j.val < m.val then √((uniformRow N r j + N.a j) / uniformRow N r j) else 1

lemma familyScale_pos (hr : 1 ≤ r) (m : Fin (N.L + 1)) : 0 < familyScale N r m := by
  refine Finset.prod_pos fun j _ => ?_
  split_ifs
  · exact Real.sqrt_pos.2 (div_pos (add_pos (uniformRow_pos hr j) (N.a_pos j)) (uniformRow_pos hr j))
  · exact one_pos

lemma scaledRoot_mul_frame {n p : ℕ} {a c s : ℝ} (ha : 0 < a) (hc : 0 < c) {A : Matrix (Fin n) (Fin p) ℝ}
    {F : Matrix (Fin n) (Fin r) ℝ}
    (h : A * Aᵀ * ((√c)⁻¹ • F) = ((√c)⁻¹ • F) * Matrix.diagonal fun _ => c) :
    Fᵀ * (Matrix.diagonal (fun _ => s) * gramRoot a A) =
      (√((c + a) / c) * s * c) • ((√c)⁻¹ • F)ᵀ := by
  have h1 := gramRoot_mul_of_eigen ha (fun _ => hc.le) h
  have hsc : 0 < √c := Real.sqrt_pos.2 hc
  have h2 : (Matrix.diagonal fun _ : Fin r => √(c + a)) = √(c + a) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [Matrix.smul_one_eq_diagonal]
  have h3 : gramRoot a A * F = √(c + a) • F := by
    have h4 := congrArg (fun X => √c • X) h1
    simp only [Matrix.mul_smul, h2, smul_smul, Matrix.mul_one] at h4
    rw [mul_inv_cancel₀ hsc.ne', one_smul] at h4
    rw [h4, mul_left_comm, mul_inv_cancel₀ hsc.ne', mul_one]
  have h5 : Fᵀ * gramRoot a A = √(c + a) • Fᵀ := by
    rw [← Matrix.transpose_smul, ← h3, Matrix.transpose_mul, gramRoot_transpose]
  have h6 : (Matrix.diagonal fun _ : Fin n => s) = s • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.smul_one_eq_diagonal]
  rw [h6, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, h5, smul_smul, Matrix.transpose_smul, smul_smul]
  congr 1
  rw [Real.sqrt_div (by linarith)]
  have h7 := Real.mul_self_sqrt hc.le
  field_simp
  rw [sq, h7]

lemma FamilyData.frame_mul_root {U : Matrix (Fin N.d) (Fin r) ℝ}
    {F : ∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ} (h : FamilyData N r U F) (hr : 1 ≤ r)
    (m : Fin (N.L + 1)) :
    (nodeFrame U F m)ᵀ * scaledRoot N h.tuple (fun j _ => familyScale N r j.castSucc) m =
      (familyScale N r m * nodeMass N r m) • (unitFrame r U F m)ᵀ := by
  induction m using Fin.cases with
  | zero =>
    have h1 : familyScale N r 0 = 1 := Finset.prod_eq_one fun j _ => ite_eq_right (Nat.not_lt_zero _)
    have h2 : ∀ {n : ℕ} (V : Matrix (Fin n) (Fin r) ℝ),
        Vᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) = ((1 : ℝ) * 1) • ((√1)⁻¹ • V)ᵀ := by
      intro n V; simp
    rw [h1]
    exact h2 U
  | succ j =>
    have h1 : familyScale N r j.succ =
        √((uniformRow N r j + N.a j) / uniformRow N r j) * familyScale N r j.castSucc :=
      prod_lt_succ (fun j => √((uniformRow N r j + N.a j) / uniformRow N r j)) j
    rw [h1]
    exact scaledRoot_mul_frame (F := F j) (N.a_pos j) (uniformRow_pos hr j) ((h.channels hr).gram_mul j)

/-- The weights of `E_r` in the normal form (2) of the written proof. -/
lemma FamilyData.factors {U : Matrix (Fin N.d) (Fin r) ℝ}
    {F : ∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ} (h : FamilyData N r U F) (hr : 1 ≤ r) :
    Factors N (familyWeights N r U F) h.tuple fun j _ => familyScale N r j.castSucc := by
  refine ⟨fun j _ => familyScale_pos hr _, h.tuple_unit hr, fun j => ?_⟩
  change (nodeMass N r j.castSucc)⁻¹ • (nodeFrame U F j.succ * (nodeFrame U F j.castSucc)ᵀ) * _ = _
  have h1 : (Matrix.diagonal fun _ : Fin (N.dim j.succ) => familyScale N r j.castSucc) =
      familyScale N r j.castSucc • (1 : Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ) := by
    rw [Matrix.smul_one_eq_diagonal]
  rw [Matrix.smul_mul, Matrix.mul_assoc, h.frame_mul_root hr, Matrix.mul_smul, smul_smul, h1, Matrix.smul_mul,
    Matrix.one_mul, h.tuple_eq hr]
  congr 1
  have := (nodeMass_pos (N := N) hr j.castSucc).ne'
  field_simp

lemma scale_mul_gain (hr : 1 ≤ r) :
    gain N (uniformRow N r) * familyScale N r (Fin.last N.L) =
      ∏ j, √(uniformRow N r j / (uniformRow N r j + N.a j)) := by
  have h1 : familyScale N r (Fin.last N.L) = ∏ j, √((uniformRow N r j + N.a j) / uniformRow N r j) :=
    Finset.prod_congr rfl fun j _ => by simp
  rw [h1, gain, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h2 := uniformRow_pos (N := N) hr j
  have h3 := N.a_pos j
  have h4 : 0 < uniformRow N r j / (uniformRow N r j + N.a j) := by positivity
  have h5 : (uniformRow N r j + N.a j) / uniformRow N r j = (uniformRow N r j / (uniformRow N r j + N.a j))⁻¹ :=
    (inv_div _ _).symm
  rw [h5, Real.sqrt_inv]
  have h6 := Real.sqrt_pos.2 h4
  have h7 := Real.mul_self_sqrt h4.le
  nth_rewrite 1 [← h7]
  field_simp

lemma FamilyData.fullTransfer_eq {U : Matrix (Fin N.d) (Fin r) ℝ}
    {F : ∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ} (h : FamilyData N r U F) (hr : 1 ≤ r) :
    fullTransfer N h.tuple = (gain N (uniformRow N r) * familyScale N r (Fin.last N.L)) •
      (unitFrame r U F (Fin.last N.L) * Uᵀ) := by
  have h1 := sub_eq_zero.1 ((h.channels hr).full_eq (h.tuple_unit hr) (sum_uniformRow hr))
  have h2 : atInput (unitFrame r U F) = U := by
    have : ∀ V : Matrix (Fin N.d) (Fin r) ℝ, (√1)⁻¹ • V = V := fun V => by simp
    exact this U
  have h3 : (Matrix.diagonal fun _ : Fin r => ∏ j, √(uniformRow N r j / (uniformRow N r j + N.a j))) =
      (gain N (uniformRow N r) * familyScale N r (Fin.last N.L)) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [scale_mul_gain hr, Matrix.smul_one_eq_diagonal]
  rw [h1, (h.channels hr).full_mul, h2, h3, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

lemma FamilyData.output {U : Matrix (Fin N.d) (Fin r) ℝ}
    {F : ∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ} (h : FamilyData N r U F) (hr : 1 ≤ r) :
    (familyWeights N r U F).2 * scaledRoot N h.tuple (fun j _ => familyScale N r j.castSucc) (Fin.last N.L) =
      (fullTransfer N h.tuple)ᵀ := by
  change (gain N (uniformRow N r) / nodeMass N r (Fin.last N.L)) • (U * (nodeFrame U F (Fin.last N.L))ᵀ) * _ = _
  rw [Matrix.smul_mul, Matrix.mul_assoc, h.frame_mul_root hr, Matrix.mul_smul, smul_smul, h.fullTransfer_eq hr,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  congr 1
  have := (nodeMass_pos (N := N) hr (Fin.last N.L)).ne'
  field_simp

lemma FamilyData.eq_weightsOf {U : Matrix (Fin N.d) (Fin r) ℝ}
    {F : ∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ} (h : FamilyData N r U F) (hr : 1 ≤ r) :
    familyWeights N r U F = weightsOf h.tuple fun j _ => familyScale N r j.castSucc :=
  (h.factors hr).eq_weightsOf (h.output hr)

/-! ### Data of a uniform tuple -/

lemma exists_familyData {A : HiddenTuple N} {V : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ}
    (hr : 1 ≤ r) (hA : UnitRowTuple N A) (hc : Channels A V fun _ => uniformRow N r) :
    ∃ U F, ∃ h : FamilyData N r U F, h.tuple = A := by
  have hAe : A = channelTuple V fun _ => uniformRow N r := funext fun j => hc.eq_of_sum hA (sum_uniformRow hr j)
  have hs : ∀ j : Fin N.L, 0 < √(uniformRow N r j) := fun j => Real.sqrt_pos.2 (uniformRow_pos hr j)
  have hF : ∀ {n p : ℕ} {c : ℝ} (_ : 0 < c) {B : Matrix (Fin n) (Fin p) ℝ} {X : Matrix (Fin n) (Fin r) ℝ}
      {Y : Matrix (Fin p) (Fin r) ℝ}, (∀ i, ∑ k, B i k ^ 2 = 1) → Xᵀ * X = 1 → Yᵀ * Y = 1 →
      B = X * (Matrix.diagonal fun _ => √c) * Yᵀ →
      (∀ i, ∑ l, (√c • X) i l ^ 2 = 1) ∧ (√c • X)ᵀ * (√c • X) = c • (1 : Matrix (Fin r) (Fin r) ℝ) ∧
        (√c)⁻¹ • (√c • X) = X := by
    intro n p c hc0 B X Y hB hX hY he
    have hd : (Matrix.diagonal fun _ : Fin r => √c) = √c • (1 : Matrix (Fin r) (Fin r) ℝ) := by
      rw [Matrix.smul_one_eq_diagonal]
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have h1 : B * Bᵀ = (√c • X) * (√c • X)ᵀ := by
        rw [he, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc, ← Matrix.mul_assoc Yᵀ, hY, Matrix.one_mul]
      rw [← gram_apply_self, ← h1, gram_apply_self, hB]
    · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hX, smul_smul, Real.mul_self_sqrt hc0.le]
    · rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 hc0).ne', one_smul]
  have key := fun j => hF (uniformRow_pos hr j) (hA j) (hc.orth j.succ) (hc.orth j.castSucc)
    (hc.eq_of_sum hA (sum_uniformRow hr j))
  refine ⟨atInput V, fun j => √(uniformRow N r j) • V j.succ, ⟨hc.orth 0, fun j => (key j).1, fun j => (key j).2.1⟩, ?_⟩
  have hV : unitFrame r (atInput V) (fun j => √(uniformRow N r j) • V j.succ) = V := by
    funext m
    induction m using Fin.cases with
    | zero =>
      have : ∀ {n : ℕ} (X : Matrix (Fin n) (Fin r) ℝ), (√1)⁻¹ • X = X := fun X => by simp
      exact this (V 0)
    | succ j => exact (key j).2.2
  change channelTuple (unitFrame r (atInput V) fun j => √(uniformRow N r j) • V j.succ) _ = A
  rw [hV, hAe]

section loss

variable {Ω : Type u} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ}

/-- The tuples of `E_r` with their normalized form. -/
lemma exists_of_mem {W : Weights N} (hr : 1 ≤ r) (hW : W ∈ uniformFamily N r) :
    ∃ (A : HiddenTuple N) (V : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ), UnitRowTuple N A ∧
      Channels A V (fun _ => uniformRow N r) ∧
      W = weightsOf A fun j _ => familyScale N r j.castSucc := by
  obtain ⟨U, F, h, rfl⟩ := mem_uniformFamily.1 hW
  exact ⟨h.tuple, _, h.tuple_unit hr, h.channels hr, h.eq_weightsOf hr⟩

lemma loss_of_mem (hξ : IsMaskFamily N μ ξ) {W : Weights N} (hr : 1 ≤ r) (hW : W ∈ uniformFamily N r) :
    loss N μ ξ W = rankLoss N r := by
  obtain ⟨A, V, hA, hc, rfl⟩ := exists_of_mem hr hW
  rw [loss_weightsOf hξ hA fun _ _ => familyScale_pos hr _, tupleGain_uniform hr hA hc, sub_sub_cancel]

/-- From a uniform tuple with normalized weights to the family. -/
lemma joinedIn_family (hξ : IsMaskFamily N μ ξ) {A : HiddenTuple N}
    {V : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ} (hr : 1 ≤ r) (hA : UnitRowTuple N A)
    (hc : Channels A V fun _ => uniformRow N r) :
    ∃ W ∈ uniformFamily N r, JoinedIn {X | loss N μ ξ X = rankLoss N r} (unitWeights A) W := by
  obtain ⟨U, F, h, rfl⟩ := exists_familyData hr hA hc
  refine ⟨_, mem_uniformFamily.2 ⟨U, F, h, rfl⟩, ?_⟩
  rw [h.eq_weightsOf hr]
  have := joinedIn_scales hξ hA (S := fun _ _ => 1) (S' := fun j _ => familyScale N r j.castSucc)
    (fun _ _ => one_pos) fun _ _ => familyScale_pos hr _
  rwa [tupleGain_uniform hr hA hc, sub_sub_cancel] at this

end loss

lemma uniformFamily_nonempty (hr : 1 ≤ r) (hrD : r ≤ maxRank N) : (uniformFamily N r).Nonempty := by
  obtain ⟨U, hU1, hU2⟩ := exists_uniform_tuple (N := N) hr hrD
  obtain ⟨U', F, h, -⟩ := exists_familyData hr (channelTuple_unit hU1 hU2)
    (channels_channelTuple hU1 fun _ j => (uniformRow_pos (N := N) hr j).le)
  exact ⟨_, mem_uniformFamily.2 ⟨U', F, h, rfl⟩⟩

lemma maskedPrefix_ones (W : Weights N) (m : Fin (N.L + 1)) :
    maskedPrefix N (fun _ _ => 1) W m = meanPrefix N W m := by
  induction m using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [maskedPrefix_succ, meanPrefix_succ, ih]
    have : ∀ {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ), (Matrix.diagonal fun _ : Fin n => (1 : ℝ)) * X = X := by
      intro n p X; rw [Matrix.diagonal_one, Matrix.one_mul]
    exact this _

lemma rank_of_mem {W : Weights N} (hr : 1 ≤ r) (hW : W ∈ uniformFamily N r) :
    (maskedProduct N (fun _ _ => 1) W).rank = r := by
  obtain ⟨U, F, h, rfl⟩ := mem_uniformFamily.1 hW
  have hp : 0 < gain N (uniformRow N r) * familyScale N r (Fin.last N.L) :=
    mul_pos (gain_pos N (uniformRow_pos hr)) (familyScale_pos hr _)
  rw [maskedProduct_eq, maskedPrefix_ones, (h.factors hr).mean, ← Matrix.mul_assoc, h.output hr]
  change ((fullTransfer N h.tuple)ᵀ * fullTransfer N h.tuple).rank = r
  rw [Matrix.rank_transpose_mul_self, h.fullTransfer_eq hr]
  have h1 := h.unitFrame_orth hr (Fin.last N.L)
  have h2 := h.orth
  generalize unitFrame r U F (Fin.last N.L) = V at h1
  generalize gain N (uniformRow N r) * familyScale N r (Fin.last N.L) = c at hp
  refine le_antisymm ?_ ?_
  · rw [← Matrix.smul_mul]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))
  · have h3 : Vᵀ * (c • (V * Uᵀ)) * U = Matrix.diagonal fun _ => c := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul, h2,
        Matrix.smul_one_eq_diagonal]
    have h4 : (Matrix.diagonal fun _ : Fin r => c).rank = r := by
      rw [Matrix.rank_diagonal]; simp [hp.ne']
    refine h4.symm.le.trans ?_
    rw [← h3]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- **The rank levels.** See `Challenge.lean`. -/
theorem rank_levels (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (hξ : IsMaskFamily N μ ξ) (r : ℕ) (hr : 1 ≤ r)
    (hrD : r ≤ maxRank N) :
    (uniformFamily N r).Nonempty ∧
    ∀ W ∈ uniformFamily N r,
      loss N μ ξ W = rankLoss N r ∧ (maskedProduct N (fun _ _ => 1) W).rank = r :=
  ⟨uniformFamily_nonempty hr hrD, fun _ hW => ⟨loss_of_mem hξ hr hW, rank_of_mem hr hW⟩⟩

end ExactDropoutLossBarriersBetweenArbitraryDeep
