/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The allocation equations and the gradient of the gain

For `k ≥ 2` and `0 ≤ z ≤ 1` the equations of `IsAllocation` have exactly one solution, so `allocation` is
that solution. The partial derivatives of the gain `f` are computed at points with nonnegative
coordinates.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

/-- One layer of the existence part of the allocation equations, by the intermediate value theorem in
`t`. -/
lemma exists_layer_allocation {m n a z : ℝ} (hm : 1 ≤ m) (hn : 0 ≤ n) (ha : 0 < a) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    ∃ b t : ℝ, 0 ≤ t ∧ t ≤ b ∧ m * b + t = n ∧ t * (t + a) = z * (b * (b + a)) := by
  have hm0 : 0 < m := by linarith
  let g : ℝ → ℝ := fun t => t * (t + a) - z * ((n - t) / m * ((n - t) / m + a))
  have hg : ContinuousOn g (Set.Icc 0 (n / (m + 1))) := by
    apply Continuous.continuousOn
    fun_prop
  have hT : 0 ≤ n / (m + 1) := by positivity
  have h0 : g 0 ≤ 0 := by
    have : 0 ≤ z * (n / m * (n / m + a)) := by positivity
    simp only [g, sub_zero, zero_mul]
    linarith
  have h1 : 0 ≤ g (n / (m + 1)) := by
    have e : (n - n / (m + 1)) / m = n / (m + 1) := by field_simp; ring
    have : 0 ≤ (1 - z) * (n / (m + 1) * (n / (m + 1) + a)) :=
      mul_nonneg (by linarith) (by positivity)
    simp only [g, e]
    linarith
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := intermediate_value_Icc hT hg ⟨h0, h1⟩
  refine ⟨(n - t) / m, t, ht0, ?_, by field_simp; ring, sub_eq_zero.1 ht⟩
  rw [le_div_iff₀ hm0]
  rw [le_div_iff₀ (by linarith)] at ht1
  linarith

/-- One layer of the uniqueness part: a larger `t` forces a smaller `b`. -/
lemma layer_allocation_le {m n a z b t b' t' : ℝ} (hm : 1 ≤ m) (ha : 0 < a) (hz0 : 0 ≤ z)
    (ht : 0 ≤ t) (htb : t ≤ b) (hs : m * b + t = n) (he : t * (t + a) = z * (b * (b + a)))
    (ht' : 0 ≤ t') (htb' : t' ≤ b') (hs' : m * b' + t' = n)
    (he' : t' * (t' + a) = z * (b' * (b' + a))) : t ≤ t' := by
  by_contra! h
  have hb : b < b' := by nlinarith
  have h1 : t' * (t' + a) < t * (t + a) := by nlinarith
  have h2 : b * (b + a) ≤ b' * (b' + a) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hz0
  linarith

lemma IsAllocation.unique {N : Network} {k : ℕ} (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    {b t b' t' : Fin N.L → ℝ} (h : IsAllocation N k z b t) (h' : IsAllocation N k z b' t') :
    b = b' ∧ t = t' := by
  have hm : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have ht : t = t' := by
    funext j
    obtain ⟨h1, h2, h3, h4⟩ := h j
    obtain ⟨h1', h2', h3', h4'⟩ := h' j
    exact le_antisymm (layer_allocation_le hm (N.a_pos j) hz.1 h1 h2 h3 h4 h1' h2' h3' h4')
      (layer_allocation_le hm (N.a_pos j) hz.1 h1' h2' h3' h4' h1 h2 h3 h4)
  refine ⟨?_, ht⟩
  funext j
  have h3 := (h j).2.2.1
  have h3' := (h' j).2.2.1
  rw [ht] at h3
  have : ((k : ℝ) - 1) * (b j - b' j) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h <;> linarith

lemma exists_isAllocation (N : Network) {k : ℕ} (hk : 2 ≤ k) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : ∃ b t : Fin N.L → ℝ, IsAllocation N k z b t := by
  have hm : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  choose b t h using fun j : Fin N.L =>
    exists_layer_allocation (n := N.n j) hm (Nat.cast_nonneg _) (N.a_pos j) hz.1 hz.2
  exact ⟨b, t, h⟩

lemma isAllocation_allocation (N : Network) {k : ℕ} (hk : 2 ≤ k) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    IsAllocation N k z (allocation N k z).1 (allocation N k z).2 := by
  obtain ⟨b, t, h⟩ := exists_isAllocation N hk hz
  exact Classical.epsilon_spec
    (p := fun q : (Fin N.L → ℝ) × (Fin N.L → ℝ) => IsAllocation N k z q.1 q.2) ⟨(b, t), h⟩

/-- The first statement of `barrier_heights`. -/
lemma isAllocation_iff (N : Network) {k : ℕ} (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (b t : Fin N.L → ℝ) : IsAllocation N k z b t ↔ allocation N k z = (b, t) := by
  have h := isAllocation_allocation N hk hz
  constructor
  · intro h'
    obtain ⟨h1, h2⟩ := h.unique hk hz h'
    exact Prod.ext h1 h2
  · intro e
    rw [e] at h
    exact h

lemma differentiableAt_gain (N : Network) {x : Fin N.L → ℝ} (hx : ∀ j, 0 ≤ x j) :
    DifferentiableAt ℝ (gain N) x := by
  have h : ∀ j, x j + N.a j ≠ 0 := fun j => (add_pos_of_nonneg_of_pos (hx j) (N.a_pos j)).ne'
  unfold gain
  have hd : ∀ j, DifferentiableAt ℝ (fun y : Fin N.L → ℝ => y j / (y j + N.a j)) x := by
    intro j
    have h1 : DifferentiableAt ℝ (fun u : ℝ => u / (u + N.a j)) (x j) :=
      differentiableAt_id.fun_div (differentiableAt_id.add_const _) (h j)
    have h2 : DifferentiableAt ℝ (fun y : Fin N.L → ℝ => y j) x := differentiableAt_apply j x
    exact DifferentiableAt.comp x h1 h2
  exact (HasFDerivAt.finsetProd fun j _ => (hd j).hasFDerivAt).differentiableAt

/-- The partial derivatives of the gain, in the form that also holds where coordinates vanish. -/
lemma fderiv_gain_single (N : Network) {x : Fin N.L → ℝ} (hx : ∀ j, 0 ≤ x j) (j : Fin N.L) :
    fderiv ℝ (gain N) x (Pi.single j 1) =
      N.a j / (x j + N.a j) ^ 2 * ∏ i ∈ Finset.univ.erase j, x i / (x i + N.a i) := by
  have hj : x j + N.a j ≠ 0 := (add_pos_of_nonneg_of_pos (hx j) (N.a_pos j)).ne'
  rw [← (differentiableAt_gain N hx).lineDeriv_eq_fderiv, lineDeriv]
  have e : (fun s : ℝ => gain N (x + s • Pi.single j 1)) =
      fun s => (x j + s) / (x j + s + N.a j) *
        ∏ i ∈ Finset.univ.erase j, x i / (x i + N.a i) := by
    funext s
    rw [gain, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
  rw [e]
  have h1 : HasDerivAt (fun s : ℝ => x j + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x j)
  have h2 := h1.div (h1.add_const (N.a j)) (by simpa using hj)
  refine (h2.mul_const _).deriv.trans ?_
  congr 1
  simp only [add_zero]
  congr 1
  ring

end ExactDropoutLossBarriersBetweenArbitraryDeep
