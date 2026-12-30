/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.UnitDiagonal

/-!
# Lifting a path of spectra to orthogonal matrices

Let `λ_j(z)` be lists for `0 ≤ z ≤ 1` and every layer `j`. This file is about the pairs of a parameter `z` and
orthogonal matrices `Q_j` for which every `Q_j diag(λ_j(z)) Q_jᵀ` has unit diagonal. Suppose that such matrices
can be chosen continuously on each side of every `z`. Then a path of such pairs leads from any given pair with
`z = 0` to some pair with `z = 1`, and `z` need not be monotone on it. The supposition holds for lists with the
sum `n_j` that move on lines, with a continuous monotone parameter in each layer.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open scoped Matrix
open Set Filter Topology

variable {J : Type*} [Finite J] {n : J → ℕ}

/-- The pairs of a parameter `z` in `[0, 1]` and orthogonal matrices `Q_j` for which every
`Q_j diag(λ_j(z)) Q_jᵀ` has unit diagonal. -/
def LiftSpace (l : ℝ → ∀ j, Fin (n j) → ℝ) : Set (ℝ × ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) :=
  {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ ∀ j, UnitDiag (l p.1 j) (p.2 j)}

/-- A continuous choice, on a set of parameters `z`, of orthogonal matrices `Q_j` for which every
`Q_j diag(λ_j(z)) Q_jᵀ` has unit diagonal. -/
def HasSection (l : ℝ → ∀ j, Fin (n j) → ℝ) (T : Set ℝ) : Prop :=
  ∃ Q : ℝ → ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ, ContinuousOn Q T ∧
    ∀ z ∈ T, ∀ j, UnitDiag (l z j) (Q z j)

/-- Continuous choices on both sides of every point of `[0, 1]`. -/
def HasLocalSections (l : ℝ → ∀ j, Fin (n j) → ℝ) : Prop :=
  (∀ z ∈ Ico (0 : ℝ) 1, ∃ δ > 0, HasSection l (Icc z (z + δ))) ∧
    ∀ z ∈ Ioc (0 : ℝ) 1, ∃ δ > 0, HasSection l (Icc (z - δ) z)

/-- The action of signed permutations on the left, in every layer. -/
def signAct (P : ∀ j, Equiv.Perm (Fin (n j)) × (Fin (n j) → ℤˣ))
    (Q : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ :=
  fun j => signedPermMatrix (P j).1 (P j).2 * Q j

omit [Finite J] in
lemma continuous_signAct (P : ∀ j, Equiv.Perm (Fin (n j)) × (Fin (n j) → ℤˣ)) :
    Continuous (signAct P) :=
  continuous_pi fun j => continuous_const.matrix_mul (continuous_apply j)

omit [Finite J] in
/-- Over one parameter, any two choices of matrices are joined up to signed permutations. -/
lemma joinedIn_fiber {l : ℝ → ∀ j, Fin (n j) → ℝ} {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    {Q Q' : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} (hQ : ∀ j, UnitDiag (l z j) (Q j))
    (hQ' : ∀ j, UnitDiag (l z j) (Q' j)) :
    ∃ P, JoinedIn (LiftSpace l) (z, Q) (z, signAct P Q') := by
  choose σ s h using fun j => unitDiag_joined (hQ j) (hQ' j)
  choose γ hγ using h
  refine ⟨fun j => (σ j, s j), (Path.refl z).prod (Path.pi γ), fun t => ⟨hz, fun j => hγ j t⟩⟩

omit [Finite J] in
lemma joinedIn_section {l : ℝ → ∀ j, Fin (n j) → ℝ} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) {Q : ℝ → ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ}
    (hc : ContinuousOn Q (uIcc a b)) (hQ : ∀ z ∈ uIcc a b, ∀ j, UnitDiag (l z j) (Q z j))
    (P : ∀ j, Equiv.Perm (Fin (n j)) × (Fin (n j) → ℤˣ)) :
    JoinedIn (LiftSpace l) (a, signAct P (Q a)) (b, signAct P (Q b)) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ uIcc a b := by
    intro t ht
    have := (convex_uIcc a b).add_smul_sub_mem left_mem_uIcc right_mem_uIcc ht
    simpa [smul_eq_mul] using this
  refine JoinedIn.ofLine (f := fun t => (a + t * (b - a), signAct P (Q (a + t * (b - a))))) ?_
    (by simp) (by simp) ?_
  · refine ContinuousOn.prodMk (by fun_prop) ((continuous_signAct P).comp_continuousOn
      (hc.comp (by fun_prop) hmem))
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨uIcc_subset_Icc ha hb (hmem t ht), fun j => (hQ _ (hmem t ht) j).signedPerm _ _⟩

omit [Finite J] in
/-- The lift of a path of lists. It stands in for the statement of the written proof that the spectra map
respects components. -/
theorem exists_lift {l : ℝ → ∀ j, Fin (n j) → ℝ} (hl : HasLocalSections l)
    {Q0 : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} (hQ0 : ∀ j, UnitDiag (l 0 j) (Q0 j)) :
    ∃ Q1, JoinedIn (LiftSpace l) (0, Q0) (1, Q1) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  let R : Set ℝ := {z | ∃ Q1, JoinedIn (LiftSpace l) (0, Q0) (z, Q1)}
  -- one section carries reachability from one of its points to every other point
  have step : ∀ {a b : ℝ}, a ∈ R → b ∈ Icc (0 : ℝ) 1 → HasSection l (uIcc a b) → b ∈ R := by
    rintro a b ⟨Q1, h⟩ hb ⟨Q, hc, hQ⟩
    have ha := h.target_mem.1
    obtain ⟨P, hP⟩ := joinedIn_fiber ha h.target_mem.2 (hQ a left_mem_uIcc)
    exact ⟨_, h.trans (hP.trans (joinedIn_section ha hb hc hQ P))⟩
  have hmono : ∀ {T T' : Set ℝ}, T' ⊆ T → HasSection l T → HasSection l T' :=
    fun hT ⟨Q, hc, hQ⟩ => ⟨Q, hc.mono hT, fun z hz => hQ z (hT hz)⟩
  have hR0 : (0 : ℝ) ∈ R := ⟨Q0, JoinedIn.refl ⟨h01, hQ0⟩⟩
  have hRsub : R ⊆ Icc 0 1 := fun z ⟨Q1, h⟩ => h.target_mem.1
  have hbdd : BddAbove R := ⟨1, fun z hz => (hRsub hz).2⟩
  set c := sSup R with hcdef
  have hc0 : 0 ≤ c := le_csSup hbdd hR0
  have hc1 : c ≤ 1 := csSup_le ⟨0, hR0⟩ fun z hz => (hRsub hz).2
  have hcR : c ∈ R := by
    rcases hc0.eq_or_lt with h | h
    · rw [← h]; exact hR0
    obtain ⟨δ, hδ, hs⟩ := hl.2 c ⟨h, hc1⟩
    obtain ⟨a, haR, ha⟩ := exists_lt_of_lt_csSup ⟨0, hR0⟩ (show c - δ < sSup R by rw [← hcdef]; linarith)
    have hac : a ≤ c := le_csSup hbdd haR
    refine step haR ⟨hc0, hc1⟩ (hmono ?_ hs)
    rw [uIcc_of_le hac]
    exact Icc_subset_Icc_left ha.le
  rcases hc1.eq_or_lt with h | h
  · rw [h] at hcR; exact hcR
  · obtain ⟨δ, hδ, hs⟩ := hl.1 c ⟨hc0, h⟩
    have hle : c ≤ min (c + δ) 1 := le_min (by linarith) hc1
    have : min (c + δ) 1 ∈ R := by
      refine step hcR ⟨hc0.trans hle, min_le_right _ _⟩ (hmono ?_ hs)
      rw [uIcc_of_le hle]
      exact Icc_subset_Icc_right (min_le_left _ _)
    have h1 := le_csSup hbdd this
    have h2 : c < min (c + δ) 1 := lt_min (by linarith) h
    exact absurd h1 (not_le.2 h2)

/-- Common choices for all layers from choices in each layer. -/
lemma hasSection_pi {l : ℝ → ∀ j, Fin (n j) → ℝ} {T : ℝ → Set ℝ} (hT : ∀ δ δ', δ ≤ δ' → T δ ⊆ T δ')
    (h : ∀ j, ∃ δ > 0, ∃ Q : ℝ → Matrix (Fin (n j)) (Fin (n j)) ℝ, ContinuousOn Q (T δ) ∧
      ∀ z ∈ T δ, UnitDiag (l z j) (Q z)) : ∃ δ > 0, HasSection l (T δ) := by
  choose δ hδ Q hQ hQ' using h
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, ε ≤ δ j :=
    eventually_all.2 fun j => mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hδ j))
  obtain ⟨ε, hε, hε0⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨ε, hε0, fun z j => Q j z, continuousOn_pi.2 fun j => (hQ j).mono (hT _ _ (hε j)),
    fun z hz j => hQ' j z (hT _ _ (hε j) hz)⟩

/-- One side of a point, for lists that move on a line with a monotone parameter. -/
lemma exists_section_right {m : ℕ} {α β : Fin m → ℝ} (hα : ∑ k, α k = m) (hβ : ∑ k, β k = 0)
    {t : ℝ → ℝ} {z0 δ0 : ℝ} (hδ0 : 0 < δ0) (ht : ContinuousOn t (Icc z0 (z0 + δ0)))
    (hm : ∀ z ∈ Icc z0 (z0 + δ0), t z0 ≤ t z) :
    ∃ δ > 0, ∃ Q : ℝ → Matrix (Fin m) (Fin m) ℝ, ContinuousOn Q (Icc z0 (z0 + δ)) ∧
      ∀ z ∈ Icc z0 (z0 + δ), UnitDiag (fun k => α k + t z * β k) (Q z) := by
  obtain ⟨ε, hε, Q, hQ, hQ'⟩ := exists_local_section (α := fun k => α k + t z0 * β k - 1) (β := β)
    (by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hα, hβ]; simp) hβ
  have h0 : z0 ∈ Icc z0 (z0 + δ0) := ⟨le_refl _, by linarith⟩
  have h1 : ∀ᶠ z in 𝓝[Icc z0 (z0 + δ0)] z0, t z < t z0 + ε :=
    (ht z0 h0).eventually_lt_const (by linarith)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have hz : ∀ z ∈ Icc z0 (z0 + min δ0 (η / 2)), z ∈ Icc z0 (z0 + δ0) ∧ t z - t z0 ∈ Icc 0 ε := by
    intro z hz
    have h2 : z ∈ Icc z0 (z0 + δ0) := ⟨hz.1, hz.2.trans (by linarith [min_le_left δ0 (η / 2)])⟩
    have h3 : t z < t z0 + ε := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hz.1])]
      linarith [hz.2, min_le_right δ0 (η / 2)], h2⟩
    exact ⟨h2, by linarith [hm z h2], by linarith⟩
  refine ⟨min δ0 (η / 2), lt_min hδ0 (by linarith), fun z => Q (t z - t z0),
    hQ.comp ((ht.mono fun z h => (hz z h).1).sub continuousOn_const) fun z h => (hz z h).2, ?_⟩
  intro z h
  obtain ⟨h1, h2⟩ := hQ' _ (hz z h).2
  refine (unitDiag_iff _ _).2 ⟨h1, fun i => ?_⟩
  rw [← h2 i]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The lists of the written proof move on lines, with a parameter that is monotone in each layer. -/
theorem hasLocalSections_of_monotone {α β : ∀ j, Fin (n j) → ℝ} (hα : ∀ j, ∑ k, α j k = n j)
    (hβ : ∀ j, ∑ k, β j k = 0) {t : J → ℝ → ℝ} (ht : ∀ j, ContinuousOn (t j) (Icc 0 1))
    (hm : ∀ j, MonotoneOn (t j) (Icc 0 1)) :
    HasLocalSections fun z j k => α j k + t j z * β j k := by
  constructor
  · intro z hz
    refine hasSection_pi (T := fun δ => Icc z (z + δ))
      (fun δ δ' h => Icc_subset_Icc_right (by linarith)) fun j => ?_
    have hsub : Icc z (z + (1 - z)) ⊆ Icc 0 1 := by
      rw [add_sub_cancel]; exact Icc_subset_Icc_left hz.1
    exact exists_section_right (hα j) (hβ j) (by linarith [hz.2]) ((ht j).mono hsub)
      fun y hy => hm j ⟨hz.1, hz.2.le⟩ (hsub hy) hy.1
  · intro z hz
    refine hasSection_pi (T := fun δ => Icc (z - δ) z)
      (fun δ δ' h => Icc_subset_Icc_left (by linarith)) fun j => ?_
    have hmaps : ∀ y ∈ Icc (-z) (-z + z), -y ∈ Icc (0 : ℝ) 1 := fun y hy =>
      ⟨by linarith [hy.2], by linarith [hy.1, hz.2]⟩
    obtain ⟨δ, hδ, Q, hQ, hQ'⟩ := exists_section_right (α := α j) (β := fun k => -β j k)
      (t := fun y => -t j (-y)) (z0 := -z) (hα j) (by simp [hβ j]) hz.1
      ((ht j).comp continuous_neg.continuousOn hmaps).neg fun y hy => by
        have h0 : -z ∈ Icc (-z) (-z + z) := ⟨le_refl _, by linarith [hz.1]⟩
        have := hm j (hmaps y hy) (hmaps _ h0) (by linarith [hy.1])
        linarith
    have hmaps' : ∀ y ∈ Icc (z - δ) z, -y ∈ Icc (-z) (-z + δ) := fun y hy =>
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
    refine ⟨δ, hδ, fun y => Q (-y), hQ.comp continuous_neg.continuousOn hmaps', fun y hy => ?_⟩
    have := hQ' _ (hmaps' y hy)
    convert this using 2
    rw [neg_neg]
    ring

end ExactDropoutLossBarriersBetweenArbitraryDeep
