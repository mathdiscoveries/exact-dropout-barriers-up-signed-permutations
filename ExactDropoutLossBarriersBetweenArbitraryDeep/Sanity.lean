/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Main
public import ExactDropoutLossBarriersBetweenArbitraryDeep.TestWeights

/-!
# Witnesses and tests

The first part gives, for each compared theorem, objects that satisfy all its hypotheses. The second
part tests the definitions, each time with one statement that holds and one inequality or negation.
Most tests use `testNetwork`, which has two hidden layers, all sizes `2` and both variances `4/3`.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open MeasureTheory ProbabilityTheory

universe u

/-! ## Witnesses for the hypotheses -/

/-- The test network with Bernoulli masks. Both tuples have identity matrices in the hidden layers, and
each is its own repair. -/
theorem endpoint_barrier_formula_witness :
    ∃ (N : Network) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (_ : IsMaskFamily N μ ξ)
      (W W' V V' : Weights N) (_ : IsRepair N W V) (_ : IsRepair N W' V'), True := by
  obtain ⟨Ω, mΩ, μ, ξ, hξ⟩ := exists_maskFamily testNetwork
  exact ⟨testNetwork, Ω, mΩ, μ, ξ, hξ, eyeTuple _ 1, eyeTuple _ 0, _, _,
    isRepair_self (isLive_eyeTuple 1), isRepair_self (isLive_eyeTuple 0), trivial⟩

/-- Independent entries on a product space, for the test network. -/
theorem bernoulli_masks_witness :
    ∃ (N : Network) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (_ : IsBernoulliMaskFamily N μ ξ), True := by
  obtain ⟨Ω, mΩ, μ, ξ, hξ⟩ := exists_bernoulliMaskFamily testNetwork
  exact ⟨testNetwork, Ω, mΩ, μ, ξ, hξ, trivial⟩

/-- The zero tuple of the test network, in which every row is zero. -/
theorem repair_facts_witness :
    ∃ (N : Network) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (_ : IsMaskFamily N μ ξ) (_ : Weights N),
      True := by
  obtain ⟨Ω, mΩ, μ, ξ, hξ⟩ := exists_maskFamily testNetwork
  exact ⟨testNetwork, Ω, mΩ, μ, ξ, hξ, 0, trivial⟩

/-- A tuple of `E_2` of the test network has loss `80/49`, below the barrier `81/49`. -/
theorem test_independent_of_repair_witness :
    ∃ (N : Network) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (_ : IsMaskFamily N μ ξ) (k : ℕ) (_ : 2 ≤ k)
      (_ : k ≤ maxRank N) (_ : strictness N k < 1) (W V V' : Weights N)
      (_ : loss N μ ξ W < barrier N k) (_ : IsRepair N W V) (_ : IsRepair N W V'), True := by
  obtain ⟨Ω, mΩ, μ, ξ, hξ⟩ := exists_maskFamily testNetwork
  refine ⟨testNetwork, Ω, mΩ, μ, ξ, hξ, 2, le_rfl, maxRank_test.ge, ?_, eyeTuple _ (9 / 49), _, _,
    ?_, isRepair_self (isLive_eyeTuple _), isRepair_self (isLive_eyeTuple _), trivial⟩
  · rw [strictness_test]
    norm_num
  · rw [loss_eyeTuple hξ, barrier_test]
    norm_num

/-- The rank `1` in the test network. -/
theorem rank_levels_witness :
    ∃ (N : Network) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (_ : IsMaskFamily N μ ξ) (r : ℕ) (_ : 1 ≤ r)
      (_ : r ≤ maxRank N), True := by
  obtain ⟨Ω, mΩ, μ, ξ, hξ⟩ := exists_maskFamily testNetwork
  exact ⟨testNetwork, Ω, mΩ, μ, ξ, hξ, 1, le_rfl, by rw [maxRank_test]; norm_num, trivial⟩

/-- The edge `k = 2` of the test network. -/
theorem barrier_heights_witness :
    ∃ (N : Network) (k : ℕ) (_ : 2 ≤ k) (_ : k ≤ maxRank N), True :=
  ⟨testNetwork, 2, le_rfl, maxRank_test.ge, trivial⟩

/-- The test network with Bernoulli masks. -/
theorem sublevel_classification_witness :
    ∃ (N : Network) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (_ : IsMaskFamily N μ ξ), True := by
  obtain ⟨Ω, mΩ, μ, ξ, hξ⟩ := exists_maskFamily testNetwork
  exact ⟨testNetwork, Ω, mΩ, μ, ξ, hξ, trivial⟩

/-- The network of the exact instance with Bernoulli masks. -/
theorem components_meet_uniform_families_witness :
    ∃ (N : Network) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (_ : IsMaskFamily N μ ξ), True := by
  obtain ⟨Ω, mΩ, μ, ξ, hξ⟩ := exists_maskFamily exactNetwork
  exact ⟨exactNetwork, Ω, mΩ, μ, ξ, hξ, trivial⟩

/-- The ranks `1` and `2` in the test network. -/
theorem free_endpoint_law_witness :
    ∃ (N : Network) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (_ : IsMaskFamily N μ ξ) (r q : ℕ) (_ : 1 ≤ r)
      (_ : r < q) (_ : q ≤ maxRank N), True := by
  obtain ⟨Ω, mΩ, μ, ξ, hξ⟩ := exists_maskFamily testNetwork
  exact ⟨testNetwork, Ω, mΩ, μ, ξ, hξ, 1, 2, le_rfl, one_lt_two, maxRank_test.ge, trivial⟩

/-- Identity matrices give a tuple of `E_4`, and columns of ones give one of `E_1`. -/
theorem exact_instance_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ξ : ∀ j : Fin exactNetwork.L, Ω → Fin (exactNetwork.n j) → ℝ)
      (_ : IsMaskFamily exactNetwork μ ξ) (V V' : Weights exactNetwork)
      (_ : V ∈ uniformFamily exactNetwork 4) (_ : V' ∈ uniformFamily exactNetwork 1), True := by
  obtain ⟨Ω, mΩ, μ, ξ, hξ⟩ := exists_maskFamily exactNetwork
  exact ⟨Ω, mΩ, μ, ξ, hξ, _, _,
    uniformTuple_eye_mem exactNetwork 4 four_ne_zero rfl (fun _ => rfl),
    uniformTuple_ones_mem exactNetwork, trivial⟩

/-! ## The network and its loss -/

/-- There is a network with two hidden layers and `d = 4`. -/
theorem network_exists : ∃ N : Network, N.L = 2 ∧ N.d = 4 := ⟨exactNetwork, rfl, rfl⟩

/-- No network has input dimension `1`. -/
theorem network_not_one : ¬ ∃ N : Network, N.d = 1 := by
  rintro ⟨N, h⟩
  have := N.two_le_d
  omega

/-- The size in front of the first hidden layer is `d`. -/
theorem dim_input (N : Network) : N.dim 0 = N.d := rfl

/-- The exact instance has no layer of size `5`. -/
theorem dim_ne (j : Fin (exactNetwork.L + 1)) : exactNetwork.dim j ≠ 5 := by
  induction j using Fin.cases with
  | zero => exact Nat.ne_of_beq_eq_false rfl
  | succ j => exact Nat.ne_of_beq_eq_false rfl

/-- Without masks, identity matrices have the product `I`. -/
theorem maskedProduct_ones : maskedProduct testNetwork (fun _ _ => 1) (eyeTuple testNetwork 1) =
    (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [maskedProduct_test, product_eyeTuple]
  simp only [mul_one]
  exact Matrix.diagonal_one

/-- If all units are removed, the product is not `I`. -/
theorem maskedProduct_zeros : maskedProduct testNetwork (fun _ _ => 0) (eyeTuple testNetwork 1) ≠
    (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [maskedProduct_test, product_eyeTuple]
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this

/-- Every network has masks with the required moments. -/
theorem isMaskFamily_exists (N : Network) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ), IsMaskFamily N μ ξ := exists_maskFamily N

/-- Masks that remove every unit do not have mean `1`. -/
theorem isMaskFamily_zero {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) :
    ¬ IsMaskFamily testNetwork μ (fun _ _ _ => 0) := by
  intro h
  have := h.mean_one (0 : Fin 2) (0 : Fin 2)
  simp at this

/-- Every network has Bernoulli masks. -/
theorem isBernoulliMaskFamily_exists (N : Network) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ), IsBernoulliMaskFamily N μ ξ :=
  exists_bernoulliMaskFamily N

/-- Masks that remove every unit are not Bernoulli masks with positive variance. -/
theorem isBernoulliMaskFamily_zero {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) :
    ¬ IsBernoulliMaskFamily testNetwork μ (fun _ _ _ => 0) := by
  intro h
  exact isMaskFamily_zero μ (bernoulli_masks testNetwork μ _ h)

/-- The tuple with identity matrices and output `(9/49) I` has the loss `R_2 = 80/49`. -/
theorem loss_eye {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ∀ j : Fin testNetwork.L, Ω → Fin (testNetwork.n j) → ℝ}
    (hξ : IsMaskFamily testNetwork μ ξ) :
    loss testNetwork μ ξ (eyeTuple testNetwork (9 / 49)) = 80 / 49 := by
  rw [loss_eyeTuple hξ]
  norm_num

/-- The masks matter: the unmasked product `I` does not have loss `0`. -/
theorem loss_eye_ne {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ∀ j : Fin testNetwork.L, Ω → Fin (testNetwork.n j) → ℝ}
    (hξ : IsMaskFamily testNetwork μ ξ) :
    loss testNetwork μ ξ (eyeTuple testNetwork 1) ≠ 0 := by
  rw [loss_eyeTuple hξ]
  norm_num

/-! ## Symmetries and paths -/

/-- The identity permutation with positive signs gives the identity matrix. -/
theorem signedPermMatrix_one (n : ℕ) : signedPermMatrix (1 : Equiv.Perm (Fin n)) 1 = 1 := by
  ext i k
  simp [signedPermMatrix, Matrix.one_apply]

/-- Negative signs give another matrix. -/
theorem signedPermMatrix_neg_one : signedPermMatrix (1 : Equiv.Perm (Fin 2)) (-1) ≠ 1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  norm_num [signedPermMatrix] at this

/-- The hidden symmetry with identity permutations and positive signs. -/
def trivialSymmetry (N : Network) : HiddenSymmetry N := fun _ => (1, 1)

/-- The hidden symmetry with identity permutations and negative signs. -/
def flipSymmetry (N : Network) : HiddenSymmetry N := fun _ => (1, -1)

/-- The trivial symmetry has identity matrices at every layer. -/
theorem symmetryMatrix_trivial (N : Network) (j : Fin (N.L + 1)) :
    symmetryMatrix N (trivialSymmetry N) j = 1 := by
  induction j using Fin.cases with
  | zero => rfl
  | succ j => exact signedPermMatrix_one _

/-- The sign flip does not have the identity matrix at the first hidden layer. -/
theorem symmetryMatrix_flip :
    symmetryMatrix testNetwork (flipSymmetry testNetwork) (1 : Fin 3) ≠ 1 :=
  signedPermMatrix_neg_one

/-- The trivial symmetry fixes every tuple. -/
theorem act_trivial (N : Network) (W : Weights N) : act N (trivialSymmetry N) W = W := by
  refine Prod.ext (funext fun j => ?_) ?_
  · simp only [act, symmetryMatrix_trivial, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]
  · simp only [act, symmetryMatrix_trivial, Matrix.transpose_one, Matrix.mul_one]

/-- The sign flip changes the first hidden weight of a tuple with identity matrices. -/
theorem act_flip :
    act testNetwork (flipSymmetry testNetwork) (eyeTuple testNetwork 1) ≠ eyeTuple testNetwork 1 := by
  intro h
  have h0 : signedPermMatrix (1 : Equiv.Perm (Fin 2)) (-1) * eyeMatrix 2 2 *
      (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose = eyeMatrix 2 2 :=
    congrArg hidden0 h
  rw [eyeMatrix_self, Matrix.transpose_one, mul_one, mul_one] at h0
  exact signedPermMatrix_neg_one h0

section Paths

variable {N : Network} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ}

/-- The peak of a constant path is the loss at its point. -/
theorem isPathPeak_refl (W : Weights N) : IsPathPeak N μ ξ (Path.refl W) (loss N μ ξ W) := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact le_rfl

/-- The constant path at the zero tuple does not have peak `0`. -/
theorem isPathPeak_zero {ξ : ∀ j : Fin testNetwork.L, Ω → Fin (testNetwork.n j) → ℝ}
    (hξ : IsMaskFamily testNetwork μ ξ) :
    ¬ IsPathPeak testNetwork μ ξ (Path.refl 0) 0 := by
  intro h
  have : loss testNetwork μ ξ 0 ≤ 0 := h.2 ⟨0, rfl⟩
  rw [loss_zero hξ] at this
  norm_num at this

/-- The height between a tuple and itself is its loss. -/
theorem mergeHeight_self (W : Weights N) : mergeHeight N μ ξ W W = loss N μ ξ W := by
  refine IsLeast.csInf_eq ⟨⟨trivialSymmetry N, ?_⟩, ?_⟩
  · rw [act_trivial]
    exact ⟨Path.refl W, isPathPeak_refl W⟩
  · rintro x ⟨P, γ, h⟩
    exact h.2 ⟨0, by simp⟩

/-- The height between the zero tuple and itself is not `0`. -/
theorem mergeHeight_zero {ξ : ∀ j : Fin testNetwork.L, Ω → Fin (testNetwork.n j) → ℝ}
    (hξ : IsMaskFamily testNetwork μ ξ) : mergeHeight testNetwork μ ξ 0 0 ≠ 0 := by
  rw [mergeHeight_self, loss_zero hξ]
  norm_num

/-- Every tuple is joined to itself at its own loss. -/
theorem joinedModSymm_self (W : Weights N) : JoinedModSymm N μ ξ (loss N μ ξ W) W W := by
  refine ⟨trivialSymmetry N, ?_⟩
  rw [act_trivial]
  exact ⟨Path.refl W, fun _ => le_rfl⟩

/-- At level `1` the zero tuple is joined to no tuple, because its loss is `2`. -/
theorem joinedModSymm_zero {ξ : ∀ j : Fin testNetwork.L, Ω → Fin (testNetwork.n j) → ℝ}
    (hξ : IsMaskFamily testNetwork μ ξ) (W : Weights testNetwork) :
    ¬ JoinedModSymm testNetwork μ ξ 1 0 W := by
  rintro ⟨P, γ, h⟩
  have := h 0
  rw [γ.source, loss_zero hξ] at this
  norm_num at this

end Paths

/-! ## Rank levels -/

/-- The gain at `(1, 1)` is `(3/7)²`. -/
theorem gain_ones : gain testNetwork (fun _ => 1) = 9 / 49 := by
  rw [gain_test]
  norm_num

/-- The gain is not constant. -/
theorem gain_ne : gain testNetwork (fun _ => 2) ≠ gain testNetwork (fun _ => 1) := by
  rw [gain_test, gain_test]
  norm_num

/-- The largest rank of the test network is `2`. -/
theorem maxRank_eq : maxRank testNetwork = 2 := maxRank_test

/-- It is not `3`. -/
theorem maxRank_ne : maxRank testNetwork ≠ 3 := by
  rw [maxRank_test]
  norm_num

/-- The two levels `R_1 = 41/25` and `R_2 = 80/49` of the test network. -/
theorem rankLoss_values : rankLoss testNetwork 1 = 41 / 25 ∧ rankLoss testNetwork 2 = 80 / 49 :=
  ⟨rankLoss_test_one, rankLoss_test_two⟩

/-- They differ. -/
theorem rankLoss_ne : rankLoss testNetwork 1 ≠ rankLoss testNetwork 2 := by
  rw [rankLoss_test_one, rankLoss_test_two]
  norm_num

/-- Identity matrices with the output `(9/49) I` form a tuple of `E_2`. -/
theorem uniformFamily_eye : eyeTuple testNetwork (9 / 49) ∈ uniformFamily testNetwork 2 :=
  eyeTuple_mem

/-- The zero tuple is in no family `E_r`, because the rows of `F_1` have norm one. -/
theorem uniformFamily_zero (r : ℕ) : ¬ ((0 : Weights testNetwork) ∈ uniformFamily testNetwork r) := by
  rintro ⟨U, F, hU, hF, -, hW, -⟩
  refine frame_product_ne_zero (U := U) (F := F (0 : Fin 2)) hU (hF (0 : Fin 2) (0 : Fin 2)) ?_
  have h0 := hW (0 : Fin 2)
  have h1 : (0 : Matrix (Fin 2) (Fin 2) ℝ) = (1 : ℝ)⁻¹ •
      ((F (0 : Fin 2) : Matrix (Fin 2) (Fin r) ℝ) *
        (U : Matrix (Fin 2) (Fin r) ℝ).transpose) := h0
  rw [inv_one, one_smul] at h1
  exact h1.symm

/-! ## The barrier -/

/-- The allocation of the test network at `z = 1/16`. -/
theorem isAllocation_value :
    IsAllocation testNetwork 2 (1 / 16) (fun _ => 16 / 9) (fun _ => 2 / 9) :=
  (isAllocation_iff testNetwork (le_refl 2) mem_test _ _).2 allocation_test_value

/-- The equal split is not the allocation at `z = 1/16`. -/
theorem isAllocation_equal :
    ¬ IsAllocation testNetwork 2 (1 / 16) (fun _ => 1) (fun _ => 1) := by
  intro h
  have := (h (0 : Fin 2)).2.2.2
  change (1 : ℝ) * (1 + 4 / 3) = 1 / 16 * (1 * (1 + 4 / 3)) at this
  norm_num at this

/-- `allocation` finds this solution. -/
theorem allocation_value :
    allocation testNetwork 2 (1 / 16) = (fun _ => 16 / 9, fun _ => 2 / 9) := allocation_test_value

/-- It is not the equal split. -/
theorem allocation_ne : allocation testNetwork 2 (1 / 16) ≠ (fun _ => 1, fun _ => 1) := by
  rw [allocation_test_value]
  intro h
  have := congrFun (congrArg Prod.fst h) (0 : Fin 2)
  norm_num at this

/-- The gain on the edge at `z = 1/16`. -/
theorem edgeGain_value : edgeGain testNetwork 2 (1 / 16) = 17 / 49 := edgeGain_test_value

/-- It is not twice the gain at the equal split. -/
theorem edgeGain_ne : edgeGain testNetwork 2 (1 / 16) ≠ 18 / 49 := by
  rw [edgeGain_test_value]
  norm_num

/-- The barrier of the test network. -/
theorem barrier_value : barrier testNetwork 2 = 81 / 49 := barrier_test

/-- It is not the larger of `R_1` and `R_2`. -/
theorem barrier_ne : barrier testNetwork 2 ≠ max (rankLoss testNetwork 1) (rankLoss testNetwork 2) := by
  rw [barrier_test, rankLoss_test_one, rankLoss_test_two]
  norm_num

/-- `B_2 = 4/5` for the test network. -/
theorem strictness_value : strictness testNetwork 2 = 4 / 5 := strictness_test

/-- In the exact instance `B_4 = 1`, so the barrier at `k = 4` is not strict. -/
theorem strictness_exact : ¬ strictness exactNetwork 4 < 1 := by
  have h : strictness exactNetwork 4 = 1 := by
    refine (Fin.sum_univ_two (fun _ : Fin 2 =>
      (2 : ℝ) / (2 * ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) + 2))).trans ?_
    norm_num
  rw [h]
  exact lt_irrefl 1

/-- `z_2 = 1/16` for the test network. -/
theorem criticalParameter_value : criticalParameter testNetwork 2 = 1 / 16 := criticalParameter_test

/-- It is not the end `z = 1`, where the equation `f(t) = z f(b)` also holds. -/
theorem criticalParameter_ne : criticalParameter testNetwork 2 ≠ 1 := by
  rw [criticalParameter_test]
  norm_num

/-- The small part of the allocation at `z_2`. -/
theorem criticalPoint_value : criticalPoint testNetwork 2 = fun _ => 2 / 9 := criticalPoint_test

/-- It is not the large part. -/
theorem criticalPoint_ne : criticalPoint testNetwork 2 ≠ fun _ => 16 / 9 := by
  rw [criticalPoint_test]
  intro h
  have := congrFun h (0 : Fin 2)
  norm_num at this

/-- The gradient at the critical point. -/
theorem price_value (j : Fin testNetwork.L) : price testNetwork 2 j = 27 / 343 := price_test j

/-- It is not zero. -/
theorem price_ne (j : Fin testNetwork.L) : price testNetwork 2 j ≠ 0 := by
  rw [price_test]
  norm_num

/-! ## The tests on the endpoints -/

/-- Identity matrices in the hidden layers and output `0` give a live tuple. -/
theorem isLive_eye : IsLive testNetwork (eyeTuple testNetwork 0) := isLive_eyeTuple 0

/-- The zero tuple is not live. -/
theorem isLive_zero : ¬ IsLive testNetwork 0 := fun h => h (0 : Fin 2) (0 : Fin 2) rfl

/-- All units of the first hidden layer of the zero tuple have a zero incoming row. -/
theorem isZeroUnit_hidden (i : Fin 2) : IsZeroUnit testNetwork 0 (1 : Fin 3) i := rfl

/-- This never holds at the input. -/
theorem isZeroUnit_input (N : Network) (W : Weights N) (i : Fin N.d) : ¬ IsZeroUnit N W 0 i := id

/-- The first step replaces the zero rows of the first hidden weight. -/
theorem isRepairStep_first : IsRepairStep testNetwork (0 : Fin 2) 0 middleTuple := by
  refine ⟨fun i => ⟨fun h => absurd rfl h, fun _ => eyeMatrix_row_ne i⟩, fun l hl i k => ?_,
    fun i k => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  have h : middleTuple.1 l i k = 0 := by
    have hl0 : ¬ ((l : ℕ) = 0) := fun h => hl (Fin.ext h)
    simp only [middleTuple, hl0, ite_false]
    rfl
  exact ⟨fun _ => h, fun _ => h⟩

/-- A step may not leave a zero row in its layer. -/
theorem isRepairStep_zero : ¬ IsRepairStep testNetwork (0 : Fin 2) 0 0 :=
  fun h => (h.1 (0 : Fin 2)).2 rfl rfl

/-- The zero tuple has a repair with identity matrices in the hidden layers and output `0`. -/
theorem isRepair_zero_eye : IsRepair testNetwork 0 (eyeTuple testNetwork 0) := by
  refine ⟨(![0, middleTuple, eyeTuple testNetwork 0] : Fin 3 → Weights testNetwork), rfl, rfl,
    fun j => ?_⟩
  change Fin 2 at j
  fin_cases j
  · exact isRepairStep_first
  · change IsRepairStep testNetwork (1 : Fin 2) middleTuple (eyeTuple testNetwork 0)
    have h1 : ∀ i, middleTuple.1 (1 : Fin 2) i = 0 := fun _ => rfl
    refine ⟨fun i => ⟨fun h => absurd (h1 i) h, fun _ => eyeMatrix_row_ne i⟩, fun l hl i k => ?_,
      fun i k => ?_⟩
    · change Fin 2 at l
      fin_cases l
      · exact ⟨fun h => absurd (congrArg Fin.val h.1) (by decide), fun _ => rfl⟩
      · exact absurd rfl hl
    · have h : (eyeTuple testNetwork 0).2 i k = 0 := by
        simp [eyeTuple]
      exact ⟨fun _ => h, fun _ => h⟩

/-- The zero tuple is not a repair of itself. -/
theorem isRepair_zero : ¬ IsRepair testNetwork 0 0 := by
  rintro ⟨X, h0, h2, h⟩
  have s0 := (h (0 : Fin 2)).1 (0 : Fin 2)
  have e0 : X (Fin.castSucc (0 : Fin 2)) = 0 := h0
  have hne : (X (1 : Fin 3)).1 (0 : Fin 2) (0 : Fin 2) ≠ 0 := s0.2 (by rw [e0]; rfl)
  have s1 := (h (1 : Fin 2)).2.1 (0 : Fin 2) (fun h => absurd (congrArg Fin.val h) (by decide)) (0 : Fin 2)
  apply hne
  funext k
  have := (s1 k).2 (fun h => absurd (congrArg Fin.val h.1) (by decide))
  have e2 : X (Fin.succ (1 : Fin 2)) = 0 := h2
  rw [e2] at this
  exact this.symm

/-- The rows of `2 I` have norm `2`. -/
theorem rowNorm_two (i : Fin 2) : rowNorm ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i = 2 :=
  rowNorm_smul_one (by norm_num) i

/-- They do not have norm `1`. -/
theorem rowNorm_ne (i : Fin 2) : rowNorm ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i ≠ 1 := by
  rw [rowNorm_two]
  norm_num

/-- Dividing the rows of `2 I` by their norms gives `I`. -/
theorem unitRows_two : unitRows ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 :=
  unitRows_smul_one (by norm_num)

/-- It changes `2 I`. -/
theorem unitRows_ne : unitRows ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠ (2 : ℝ) • 1 := by
  rw [unitRows_two]
  intro h
  have := congrFun (congrFun h 0) 0
  norm_num at this

/-- `K_1 = √(1 + a_1) I` for a tuple with identity matrices. -/
theorem covarianceRoot_eye : covarianceRoot testNetwork (eyeTuple testNetwork 1) (1 : Fin 3) =
    √(1 + 4 / 3) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := root1_eyeTuple 1

/-- It is not the identity matrix, because the masks add variance. -/
theorem covarianceRoot_ne : covarianceRoot testNetwork (eyeTuple testNetwork 1) (1 : Fin 3) ≠
    (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [covarianceRoot_eye]
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 4 / 3 by norm_num)
  rw [h0] at h1
  norm_num at h1

/-- `A_2 = I` for a tuple with identity matrices. -/
theorem normalizedWeight_eye : normalizedWeight testNetwork (eyeTuple testNetwork 1) (1 : Fin 2) =
    (1 : Matrix (Fin 2) (Fin 2) ℝ) := normalized1_eyeTuple 1

/-- `A_1 ≠ I` for the tuple with all hidden entries `1`. -/
theorem normalizedWeight_ones :
    normalizedWeight testNetwork (onesTuple testNetwork) (0 : Fin 2) ≠
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h1 := spectralVector_onesTuple testNetwork (0 : Fin 2)
  have h2 : (Matrix.toEuclideanLin (normalized0 (onesTuple testNetwork))).singularValues 1 ^ 2 = 0 :=
    h1
  have h3 : normalized0 (onesTuple testNetwork) = 1 := h
  rw [h3, sq_singularValue_one one_lt_two] at h2
  norm_num at h2

/-- Both entries of `x_2` are `1` for a tuple with identity matrices. -/
theorem spectralVector_eye :
    spectralVector testNetwork 2 (eyeTuple testNetwork 1) (0 : Fin 2) = 1 ∧
      spectralVector testNetwork 2 (eyeTuple testNetwork 1) (1 : Fin 2) = 1 :=
  spectralVector_eyeTuple 1

/-- They are not `1` for the tuple with all hidden entries `1`, whose matrices have rank one. -/
theorem spectralVector_ones (j : Fin testNetwork.L) :
    spectralVector testNetwork 2 (onesTuple testNetwork) j ≠ 1 := by
  rw [spectralVector_onesTuple]
  norm_num

/-- The test holds for identity matrices. -/
theorem testBit_eye : TestBit testNetwork 2 (eyeTuple testNetwork 1) := by
  rw [testBit_test, (spectralVector_eyeTuple 1).1, (spectralVector_eyeTuple 1).2]
  norm_num

/-- It fails for the live tuple with all hidden entries `1`. -/
theorem testBit_ones : ¬ TestBit testNetwork 2 (onesTuple testNetwork) := by
  rw [testBit_test, spectralVector_onesTuple testNetwork (0 : Fin 2),
    spectralVector_onesTuple testNetwork (1 : Fin 2)]
  norm_num

/-! ## Sublevel sets and the rank graph -/

/-- The induced map sends the component of a tuple to the component of the same tuple. -/
theorem sublevelInclusion_mk (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) {h h' : ℝ} (hh : h ≤ h') (W : Sublevel N μ ξ h) :
    sublevelInclusion N μ ξ hh (Quot.mk _ W) = Quot.mk _ ⟨W.1, W.2.trans hh⟩ := rfl

/-- The induced map from the components at level `-1`, of which there are none, to those at level `2` is not
surjective. The components are those modulo hidden signed permutations. -/
theorem sublevelInclusion_not_surjective {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ∀ j : Fin testNetwork.L, Ω → Fin (testNetwork.n j) → ℝ}
    (hξ : IsMaskFamily testNetwork μ ξ) (hh : (-1 : ℝ) ≤ 2) :
    ¬ Function.Surjective (sublevelInclusion testNetwork μ ξ hh) := by
  intro h
  obtain ⟨c, -⟩ := h (Quot.mk _ ⟨0, (loss_zero hξ).le⟩)
  induction c using Quot.ind with
  | mk W =>
    have h1 := W.2
    have h2 := loss_nonneg (μ := μ) (ξ := ξ) W.1
    linarith

/-- At level `2`, above the barrier `81/49`, the ranks `1` and `2` are adjacent. -/
theorem rankGraph_adj : (rankGraph testNetwork 2).Adj
    ⟨1, vertex_mem le_rfl one_le_two (by norm_num)⟩
    ⟨2, vertex_mem one_le_two le_rfl (by norm_num)⟩ := by
  refine Or.inl ⟨rfl, ?_⟩
  rw [barrier_test]
  norm_num

/-- At level `41/25`, below the barrier, they are two vertices that are not adjacent. -/
theorem rankGraph_not_adj : ¬ (rankGraph testNetwork (41 / 25)).Adj
    ⟨1, vertex_mem le_rfl one_le_two le_rfl⟩ ⟨2, vertex_mem one_le_two le_rfl le_rfl⟩ := by
  rintro (⟨-, h⟩ | ⟨h, -⟩)
  · rw [barrier_test] at h
    norm_num at h
  · exact absurd h (by norm_num)

/-- The induced map sends the component of a vertex to the component of the same vertex. -/
theorem rankGraphInclusion_mk (N : Network) {h h' : ℝ} (hh : h ≤ h') (r : RankVertex N h) :
    rankGraphInclusion N hh ((rankGraph N h).connectedComponentMk r) =
      (rankGraph N h').connectedComponentMk ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.trans hh⟩ := rfl

/-- The induced map from the components of the empty graph at level `0` to those of the graph at level `2` is
not surjective. -/
theorem rankGraphInclusion_not_surjective (hh : (0 : ℝ) ≤ 2) :
    ¬ Function.Surjective (rankGraphInclusion testNetwork hh) := by
  intro h
  obtain ⟨c, -⟩ := h ((rankGraph testNetwork 2).connectedComponentMk
    ⟨1, vertex_mem le_rfl one_le_two (by norm_num)⟩)
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h r =>
    obtain ⟨r, h1, h2, h3⟩ := r
    rw [maxRank_test] at h2
    interval_cases r
    · rw [rankLoss_test_one] at h3
      norm_num at h3
    · rw [rankLoss_test_two] at h3
      norm_num at h3

/-- The exact instance has `D = 4`. -/
theorem exactNetwork_maxRank : maxRank exactNetwork = 4 := by
  have h : insert exactNetwork.d (Set.range exactNetwork.n) = {4} := by
    ext x
    simp only [exactNetwork, Set.mem_insert_iff, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h
      · exact h.symm
    · exact Or.inl
  rw [maxRank, h, csInf_singleton]

/-- Its variances are not `1`. -/
theorem exactNetwork_ne (j : Fin exactNetwork.L) : exactNetwork.a j ≠ 1 := by
  change (2 : ℝ) ≠ 1
  norm_num

end ExactDropoutLossBarriersBetweenArbitraryDeep
