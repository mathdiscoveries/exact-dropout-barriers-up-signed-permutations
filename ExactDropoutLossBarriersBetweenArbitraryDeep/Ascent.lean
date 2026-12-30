/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Normal
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Ascent of the gain

From every tuple with unit rows a path on which the gain never falls below its first value leads to a tuple
that no such path improves. This is the step of Section 5 of the written proof that takes a maximum on a
component, done here for tuples and not for lists of spectra.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set Filter Topology

variable {N : Network}

/-- The tuples with unit rows and gain at least `g`. -/
def GainAbove (N : Network) (g : ℝ) : Set (HiddenTuple N) := {B | UnitRowTuple N B ∧ g ≤ tupleGain N B}

/-- Some path of tuples with unit rows starts at `A`, never has a gain below that of `A`, and ends at a strictly
larger gain. -/
def Improvable (A : HiddenTuple N) : Prop :=
  ∃ B, tupleGain N A < tupleGain N B ∧ JoinedIn (GainAbove N (tupleGain N A)) A B

lemma isClosed_unitRowTuple : IsClosed {A : HiddenTuple N | UnitRowTuple N A} := by
  have : {A : HiddenTuple N | UnitRowTuple N A} = ⋂ j, ⋂ i, {A | ∑ k, A j i k ^ 2 = 1} := by
    ext A; simp [UnitRowTuple]
  rw [this]
  refine isClosed_iInter fun j => isClosed_iInter fun i => isClosed_eq ?_ continuous_const
  exact continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp ((continuous_apply i).comp (continuous_apply j))).pow 2

lemma isCompact_unitRowTuple : IsCompact {A : HiddenTuple N | UnitRowTuple N A} := by
  have hK : IsCompact (Set.pi univ fun j : Fin N.L => Set.pi univ fun i : Fin (N.dim j.succ) =>
      Set.pi univ fun k : Fin (N.dim j.castSucc) => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun j => isCompact_univ_pi fun i => isCompact_univ_pi fun k => isCompact_Icc
  refine hK.of_isClosed_subset isClosed_unitRowTuple fun A hA => ?_
  intro j _ i _ k _
  have h1 : A j i k ^ 2 ≤ 1 := by
    rw [← hA j i]
    exact Finset.single_le_sum (f := fun k => A j i k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ k)
  exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by rwa [← sq]))

lemma isClosed_gainAbove (g : ℝ) : IsClosed (GainAbove N g) :=
  isClosed_unitRowTuple.inter (isClosed_le continuous_const continuous_tupleGain)

/-- The rows divided by their norms, in all layers. -/
noncomputable def normalizeTuple (C : HiddenTuple N) : HiddenTuple N := fun j => unitRows (C j)

lemma normalizeTuple_unit {C : HiddenTuple N} (h : ∀ j i, C j i ≠ 0) : UnitRowTuple N (normalizeTuple C) :=
  fun j i => sum_sq_unitRows (h j i)

lemma normalizeTuple_eq {A : HiddenTuple N} (h : UnitRowTuple N A) : normalizeTuple A = A := by
  funext j
  ext i k
  simp only [normalizeTuple, unitRows, Matrix.of_apply, rowNorm]
  rw [h j i, Real.sqrt_one, div_one]

lemma UnitRowTuple.ne_zero {A : HiddenTuple N} (h : UnitRowTuple N A) (j : Fin N.L) (i : Fin (N.dim j.succ)) :
    A j i ≠ 0 := by
  rw [← sum_sq_pos_iff, h j i]; exact one_pos

lemma continuousAt_normalizeTuple {C : HiddenTuple N} (h : ∀ j i, C j i ≠ 0) :
    ContinuousAt (normalizeTuple (N := N)) C := by
  have hc : ∀ j i k, Continuous fun C : HiddenTuple N => C j i k := fun j i k =>
    (continuous_apply k).comp ((continuous_apply i).comp (continuous_apply j))
  refine continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => continuousAt_pi.2 fun k => ?_
  refine ContinuousAt.div (hc j i k).continuousAt ?_ (rowNorm_pos (h j i)).ne'
  exact (Real.continuous_sqrt.comp (continuous_finsetSum _ fun k _ => (hc j i k).pow 2)).continuousAt

/-- Nearby tuples with unit rows are joined at almost the same gain. -/
lemma eventually_joinedIn {A : HiddenTuple N} (hA : UnitRowTuple N A) {g : ℝ} (hg : g < tupleGain N A) :
    ∀ᶠ B in 𝓝 A, UnitRowTuple N B → JoinedIn (GainAbove N g) A B := by
  let c : HiddenTuple N × ℝ → HiddenTuple N := fun p => A + p.2 • (p.1 - A)
  have hc : Continuous c := by fun_prop
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ p : HiddenTuple N × ℝ in 𝓝 (A, t),
      (∀ j i, c p j i ≠ 0) ∧ g < tupleGain N (normalizeTuple (c p)) := by
    intro t _
    have e : c (A, t) = A := by simp [c]
    have h0 : ∀ j i, c (A, t) j i ≠ 0 := by rw [e]; exact hA.ne_zero
    refine (eventually_all.2 fun j => eventually_all.2 fun i => ?_).and ?_
    · have h3 : Continuous fun p => c p j i :=
        (continuous_apply i).comp ((continuous_apply j).comp hc)
      exact h3.continuousAt.eventually_ne (h0 j i)
    · have h2 : ContinuousAt (fun p => tupleGain N (normalizeTuple (c p))) (A, t) :=
        continuous_tupleGain.continuousAt.comp
          (ContinuousAt.comp (f := c) (continuousAt_normalizeTuple h0) hc.continuousAt)
      refine h2.eventually_const_lt ?_
      change g < tupleGain N (normalizeTuple (c (A, t)))
      rw [e, normalizeTuple_eq hA]; exact hg
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually (P := fun B t =>
    (∀ j i, c (B, t) j i ≠ 0) ∧ g < tupleGain N (normalizeTuple (c (B, t)))) h1] with B hB hBu
  refine JoinedIn.ofLine (f := fun t => normalizeTuple (c (B, t))) ?_ ?_ ?_ ?_
  · intro t ht
    exact (ContinuousAt.comp (f := fun t => c (B, t)) (continuousAt_normalizeTuple (hB t ht).1)
      (by fun_prop)).continuousWithinAt
  · simp only [c, zero_smul, add_zero]; exact normalizeTuple_eq hA
  · simp only [c, one_smul, add_sub_cancel]; exact normalizeTuple_eq hBu
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨normalizeTuple_unit (hB t ht).1, (hB t ht).2.le⟩

/-- The ascent ends at a tuple that cannot be improved. -/
theorem exists_not_improvable {A : HiddenTuple N} (hA : UnitRowTuple N A) :
    ∃ B, ¬ Improvable B ∧ JoinedIn (GainAbove N (tupleGain N A)) A B := by
  set g := tupleGain N A
  let R : Set (HiddenTuple N) := {B | JoinedIn (GainAbove N g) A B}
  have hAR : A ∈ R := JoinedIn.refl ⟨hA, le_rfl⟩
  have hRs : closure R ⊆ GainAbove N g :=
    closure_minimal (fun B hB => hB.target_mem) (isClosed_gainAbove g)
  have hcomp : IsCompact (closure R) :=
    isCompact_unitRowTuple.of_isClosed_subset isClosed_closure fun B hB => (hRs hB).1
  obtain ⟨M, hM, hmax⟩ := hcomp.exists_isMaxOn ⟨A, subset_closure hAR⟩ continuous_tupleGain.continuousOn
  have key : ∀ C ∈ R, tupleGain N M ≤ tupleGain N C → ¬ Improvable C := by
    rintro C hC hMC ⟨B, hB, hj⟩
    have h1 : g ≤ tupleGain N C := hC.target_mem.2
    have : B ∈ R := JoinedIn.trans hC (hj.mono fun X hX => ⟨hX.1, h1.trans hX.2⟩)
    exact absurd (hmax (subset_closure this)) (not_le.2 (hMC.trans_lt hB))
  rcases (hRs hM).2.eq_or_lt with h | h
  · exact ⟨A, key A hAR h.symm.le, hAR⟩
  · obtain ⟨C, hC, hCR⟩ := mem_closure_iff_frequently.1 hM |>.and_eventually
      (eventually_joinedIn (hRs hM).1 h) |>.exists
    have hMR : M ∈ R := JoinedIn.trans hC (hCR hC.target_mem.1).symm
    exact ⟨M, key M hMR le_rfl, hMR⟩

/-! ### Criteria for an improvement -/

lemma improvable_of_curve {A : HiddenTuple N} {γ : ℝ → HiddenTuple N} {δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn γ (Icc 0 δ)) (h0 : γ 0 = A) (hu : ∀ s ∈ Icc 0 δ, UnitRowTuple N (γ s))
    (h1 : ∀ s ∈ Icc 0 δ, tupleGain N A ≤ tupleGain N (γ s)) (h2 : tupleGain N A < tupleGain N (γ δ)) :
    Improvable A := by
  refine ⟨γ δ, h2, JoinedIn.ofLine (f := fun t => γ (t * δ)) ?_ (by simp [h0]) (by simp) ?_⟩
  · exact hc.comp (by fun_prop) fun t ht => ⟨mul_nonneg ht.1 hδ.le, mul_le_of_le_one_left hδ.le ht.2⟩
  · rintro _ ⟨t, ht, rfl⟩
    have : t * δ ∈ Icc 0 δ := ⟨mul_nonneg ht.1 hδ.le, mul_le_of_le_one_left hδ.le ht.2⟩
    exact ⟨hu _ this, h1 _ this⟩

/-- A positive derivative at the first point. -/
lemma exists_increase {g : ℝ → ℝ} {g' : ℝ} (h : HasDerivAt g g' 0) (hg : 0 < g') :
    ∃ δ > 0, ∀ s ∈ Ioc (0 : ℝ) δ, g 0 < g s := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hg)
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε / 2, half_pos hε, fun s hs => ?_⟩
  have h3 := h2 (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2]) hs.1.ne'
  rw [slope_def_field, sub_zero] at h3
  have := (div_pos_iff_of_pos_right hs.1).1 h3
  linarith

lemma improvable_of_deriv {A : HiddenTuple N} {γ : ℝ → HiddenTuple N} (hc : Continuous γ) (h0 : γ 0 = A)
    (hu : ∀ s, UnitRowTuple N (γ s)) {g' : ℝ} (h : HasDerivAt (fun s => tupleGain N (γ s)) g' 0)
    (hg : g' ≠ 0) : Improvable A := by
  have key : ∀ {γ : ℝ → HiddenTuple N}, Continuous γ → γ 0 = A → (∀ s, UnitRowTuple N (γ s)) → ∀ {g' : ℝ},
      HasDerivAt (fun s => tupleGain N (γ s)) g' 0 → 0 < g' → Improvable A := by
    intro γ hc h0 hu g' h hg
    obtain ⟨δ, hδ, h1⟩ := exists_increase h hg
    simp only [h0] at h1
    refine improvable_of_curve hδ hc.continuousOn h0 (fun s _ => hu s) (fun s hs => ?_) (h1 δ ⟨hδ, le_rfl⟩)
    rcases hs.1.eq_or_lt with h2 | h2
    · rw [← h2, h0]
    · exact (h1 s ⟨h2, hs.2⟩).le
  rcases lt_or_gt_of_ne hg with h1 | h1
  · refine key (γ := fun s => γ (-s)) (hc.comp continuous_neg) (by simpa using h0) (fun s => hu _)
      (g' := -g') ?_ (neg_pos.2 h1)
    have h2 : HasDerivAt (fun s => tupleGain N (γ s)) g' (-(0 : ℝ)) := by rwa [neg_zero]
    simpa [Function.comp_def] using HasDerivAt.comp (0 : ℝ) h2 (hasDerivAt_neg (0 : ℝ))
  · exact key hc h0 hu h h1

/-! ### Any two tuples with unit rows are joined -/

lemma joinedIn_row {n : ℕ} (hn : 2 ≤ n) {a b : Fin n → ℝ} (ha : ∑ k, a k ^ 2 = 1) (hb : ∑ k, b k ^ 2 = 1) :
    JoinedIn {c : Fin n → ℝ | ∑ k, c k ^ 2 = 1} a b := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast hn
  have h1 : ∀ c : Fin n → ℝ, WithLp.toLp 2 c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↔
      ∑ k, c k ^ 2 = 1 := by
    intro c
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp
  have h2 := (isPathConnected_sphere hr 0 zero_le_one).joinedIn _ ((h1 a).2 ha) _ ((h1 b).2 hb)
  refine (h2.map (f := fun x : EuclideanSpace ℝ (Fin n) => x.ofLp)
    (PiLp.continuous_ofLp 2 _).continuousOn).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (h1 _).1 hx

lemma joinedIn_unitRowTuple {A B : HiddenTuple N} (hA : UnitRowTuple N A) (hB : UnitRowTuple N B) :
    JoinedIn {C | UnitRowTuple N C} A B := by
  have hd : ∀ m : Fin (N.L + 1), 2 ≤ N.dim m := by
    intro m
    induction m using Fin.cases with
    | zero => exact N.two_le_d
    | succ j => exact N.two_le_n j
  choose γ hγ using fun j i => joinedIn_row (hd (Fin.castSucc j)) (hA j i) (hB j i)
  refine ⟨⟨⟨fun t j i => γ j i t, ?_⟩, ?_, ?_⟩, fun t j i => hγ j i t⟩
  · exact continuous_pi fun j => continuous_pi fun i => (γ j i).continuous
  · funext j i; exact (γ j i).source
  · funext j i; exact (γ j i).target

/-- A tuple of gain zero can be improved, if some tuple has a positive gain. -/
lemma improvable_of_gain_zero {A B : HiddenTuple N} (hA : UnitRowTuple N A) (h0 : tupleGain N A = 0)
    (hB : UnitRowTuple N B) (h : 0 < tupleGain N B) : Improvable A :=
  ⟨B, by rwa [h0], (joinedIn_unitRowTuple hA hB).mono fun C hC => ⟨hC, by rw [h0]; exact tupleGain_nonneg C⟩⟩

end ExactDropoutLossBarriersBetweenArbitraryDeep
