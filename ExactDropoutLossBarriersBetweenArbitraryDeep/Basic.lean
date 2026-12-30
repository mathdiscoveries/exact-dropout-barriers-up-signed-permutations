/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Defs
public import Mathlib.Probability.Independence.Integration

/-!
# First facts about the loss and the repair

The second moments of the masks, the sign of the loss, and the repair of a live tuple.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open MeasureTheory ProbabilityTheory

universe u

variable {N : Network} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ}

/-- The second moment `1 + a_j`, used where the written proof takes the diagonal part. -/
lemma IsMaskFamily.integral_sq (hξ : IsMaskFamily N μ ξ) (j : Fin N.L) (i : Fin (N.n j)) :
    ∫ ω, ξ j ω i ^ 2 ∂μ = 1 + N.a j := by
  have := hξ.isProbabilityMeasure
  have h1 := (hξ.square_integrable j i).integrable one_le_two
  have h2 := (hξ.square_integrable j i).integrable_sq
  have h := hξ.variance j i
  have e : (fun ω => (ξ j ω i - 1) ^ 2) = fun ω => ξ j ω i ^ 2 - 2 * ξ j ω i + 1 := by
    funext ω
    ring
  have h3 : Integrable (fun ω => ξ j ω i ^ 2 - 2 * ξ j ω i) μ := h2.sub (h1.const_mul 2)
  rw [e, integral_add h3 (integrable_const _),
    integral_sub h2 (h1.const_mul 2), integral_const_mul, hξ.mean_one j i] at h
  simp only [integral_const, probReal_univ, smul_eq_mul] at h
  linarith

lemma loss_nonneg (W : Weights N) : 0 ≤ loss N μ ξ W :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Two units in different layers, in the form that the expansion of a squared product needs. -/
lemma IsMaskFamily.integral_mul (hξ : IsMaskFamily N μ ξ) {j j' : Fin N.L} (hj : j ≠ j')
    (i : Fin (N.n j)) (i' : Fin (N.n j')) :
    Integrable (fun ω => ξ j ω i * ξ j' ω i') μ ∧
    ∫ ω, ξ j ω i * ξ j' ω i' ∂μ = 1 ∧
    Integrable (fun ω => ξ j ω i ^ 2 * ξ j' ω i' ^ 2) μ ∧
    ∫ ω, ξ j ω i ^ 2 * ξ j' ω i' ^ 2 ∂μ = (1 + N.a j) * (1 + N.a j') := by
  have := hξ.isProbabilityMeasure
  have hind := hξ.layers_independent.indepFun hj
  have h1 : IndepFun (fun ω => ξ j ω i) (fun ω => ξ j' ω i') μ :=
    hind.comp (measurable_pi_apply i) (measurable_pi_apply i')
  have h2 : IndepFun (fun ω => ξ j ω i ^ 2) (fun ω => ξ j' ω i' ^ 2) μ :=
    hind.comp ((measurable_pi_apply i).pow_const 2) ((measurable_pi_apply i').pow_const 2)
  have m := hξ.square_integrable j i
  have m' := hξ.square_integrable j' i'
  refine ⟨h1.integrable_mul (m.integrable one_le_two) (m'.integrable one_le_two), ?_,
    h2.integrable_mul m.integrable_sq m'.integrable_sq, ?_⟩
  · rw [h1.integral_fun_mul_eq_mul_integral m.aestronglyMeasurable m'.aestronglyMeasurable,
      hξ.mean_one, hξ.mean_one, one_mul]
  · rw [h2.integral_fun_mul_eq_mul_integral m.integrable_sq.aestronglyMeasurable
      m'.integrable_sq.aestronglyMeasurable, hξ.integral_sq, hξ.integral_sq]

lemma not_isZeroUnit_of_isLive {W : Weights N} (hW : IsLive N W) (m : Fin (N.L + 1))
    (k : Fin (N.dim m)) : ¬ IsZeroUnit N W m k := by
  induction m using Fin.cases with
  | zero => exact id
  | succ j => exact hW j k

/-- One half of the last statement of `repair_facts`. -/
lemma isRepair_self {W : Weights N} (hW : IsLive N W) : IsRepair N W W := by
  refine ⟨fun _ => W, rfl, rfl, fun j => ⟨fun i => ⟨fun _ => rfl, fun h => absurd h (hW j i)⟩,
    fun l _ i k => ⟨fun h => absurd h.2 (not_isZeroUnit_of_isLive hW _ _), fun _ => rfl⟩,
    fun i k => ⟨fun h => absurd h.2 (not_isZeroUnit_of_isLive hW _ _), fun _ => rfl⟩⟩⟩

end ExactDropoutLossBarriersBetweenArbitraryDeep
