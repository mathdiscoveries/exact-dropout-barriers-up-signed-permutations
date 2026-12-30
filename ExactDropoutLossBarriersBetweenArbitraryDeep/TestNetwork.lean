/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Allocation

/-!
# The scalar functions of a small test network

The network `testNetwork` has two hidden layers, `d = n_1 = n_2 = 2` and `a_1 = a_2 = 4/3`. Its barrier at
`k = 2` is strict, and all its scalar data are rational: `z_2 = 1/16`, `t^2 = (2/9, 2/9)` and
`H_2 = 81/49`. `Sanity.lean` tests the definitions on it.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

/-- The test network: two hidden layers, all sizes `2`, and both variances `4/3`. -/
noncomputable def testNetwork : Network where
  L := 2
  d := 2
  n := fun _ => 2
  a := fun _ => 4 / 3
  two_le_L := le_refl 2
  two_le_d := le_refl 2
  two_le_n := fun _ => le_refl 2
  a_pos := fun _ => by norm_num

lemma testNetwork_d : testNetwork.d = 2 := rfl

lemma testNetwork_n (j : Fin testNetwork.L) : testNetwork.n j = 2 := rfl

lemma testNetwork_a (j : Fin testNetwork.L) : testNetwork.a j = 4 / 3 := rfl

lemma gain_test (x : Fin testNetwork.L → ℝ) :
    gain testNetwork x =
      (x (0 : Fin 2) / (x (0 : Fin 2) + 4 / 3)) * (x (1 : Fin 2) / (x (1 : Fin 2) + 4 / 3)) :=
  Fin.prod_univ_two (fun j : Fin 2 => x j / (x j + 4 / 3))

lemma maxRank_test : maxRank testNetwork = 2 := by
  have h : insert testNetwork.d (Set.range testNetwork.n) = {2} := by
    ext x
    simp only [testNetwork, Set.mem_insert_iff, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h
      · exact h.symm
    · exact Or.inl
  rw [maxRank, h, csInf_singleton]

lemma rankLoss_test_one : rankLoss testNetwork 1 = 41 / 25 := by
  rw [rankLoss, gain_test]
  change ((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) *
    (((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) + 4 / 3) *
      (((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) + 4 / 3))) = _
  norm_num

lemma rankLoss_test_two : rankLoss testNetwork 2 = 80 / 49 := by
  rw [rankLoss, gain_test]
  change ((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) *
    (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) + 4 / 3) *
      (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) + 4 / 3))) = _
  norm_num

lemma strictness_test : strictness testNetwork 2 = 4 / 5 := by
  refine (Fin.sum_univ_two (fun _ : Fin 2 =>
    (4 / 3 : ℝ) / (2 * ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) + 4 / 3))).trans ?_
  norm_num

/-- What the allocation equations say for the test network at `k = 2`. -/
lemma allocation_test {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (j : Fin 2) :
    0 ≤ (allocation testNetwork 2 z).2 j ∧
    (allocation testNetwork 2 z).2 j ≤ (allocation testNetwork 2 z).1 j ∧
    (allocation testNetwork 2 z).1 j = 2 - (allocation testNetwork 2 z).2 j ∧
    (allocation testNetwork 2 z).2 j * ((allocation testNetwork 2 z).2 j + 4 / 3) =
      z * ((allocation testNetwork 2 z).1 j * ((allocation testNetwork 2 z).1 j + 4 / 3)) := by
  obtain ⟨h1, h2, h3, h4⟩ := isAllocation_allocation testNetwork (le_refl 2) hz j
  refine ⟨h1, h2, ?_, h4⟩
  have e : ((testNetwork.n j : ℕ) : ℝ) = 2 := by
    rw [show testNetwork.n j = 2 from rfl]
    norm_num
  rw [e] at h3
  push_cast at h3
  linarith

/-- The two layers of the test network are equal, so are the coordinates of the allocation. -/
lemma allocation_test_eq {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (allocation testNetwork 2 z).2 (0 : Fin 2) = (allocation testNetwork 2 z).2 (1 : Fin 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := allocation_test hz 0
  obtain ⟨h1', h2', h3', h4'⟩ := allocation_test hz 1
  have ha : (0 : ℝ) < 4 / 3 := by norm_num
  apply le_antisymm
  · exact layer_allocation_le (m := 1) (n := 2) le_rfl ha hz.1 h1 h2 (by linarith) h4 h1' h2'
      (by linarith) h4'
  · exact layer_allocation_le (m := 1) (n := 2) le_rfl ha hz.1 h1' h2' (by linarith) h4' h1 h2
      (by linarith) h4

lemma mem_test : (1 / 16 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num

lemma allocation_test_value :
    allocation testNetwork 2 (1 / 16) = (fun _ => 16 / 9, fun _ => 2 / 9) := by
  refine (isAllocation_iff testNetwork (le_refl 2) mem_test _ _).1 fun j => ?_
  rw [testNetwork_n, testNetwork_a]
  norm_num

lemma edgeGain_test_eq (z : ℝ) : edgeGain testNetwork 2 z =
    gain testNetwork (allocation testNetwork 2 z).1 +
      gain testNetwork (allocation testNetwork 2 z).2 := by
  rw [edgeGain]
  push_cast
  ring

lemma edgeGain_test_value : edgeGain testNetwork 2 (1 / 16) = 17 / 49 := by
  rw [edgeGain_test_eq, allocation_test_value, gain_test, gain_test]
  norm_num

/-- The lower bound `17/49` for the gain on the edge. The difference is a perfect square. -/
lemma edgeGain_test_ge {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    17 / 49 ≤ edgeGain testNetwork 2 z := by
  obtain ⟨h1, h2, h3, -⟩ := allocation_test hz 0
  obtain ⟨-, -, h3', -⟩ := allocation_test hz 1
  have e := allocation_test_eq hz
  rw [edgeGain_test_eq, gain_test, gain_test, h3', ← e, h3]
  rw [h3] at h2
  set t := (allocation testNetwork 2 z).2 (0 : Fin 2)
  obtain ⟨b, hb⟩ : ∃ b, b = 2 - t := ⟨_, rfl⟩
  rw [← hb] at h2 ⊢
  have hb0 : 0 < b := by linarith
  have key : b / (b + 4 / 3) * (b / (b + 4 / 3)) + t / (t + 4 / 3) * (t / (t + 4 / 3)) - 17 / 49 =
      (81 * (t * b) - 32) ^ 2 / (49 * 81 * ((b + 4 / 3) * (t + 4 / 3)) ^ 2) := by
    field_simp
    rw [hb]
    ring
  have : 0 ≤ (81 * (t * b) - 32) ^ 2 / (49 * 81 * ((b + 4 / 3) * (t + 4 / 3)) ^ 2) := by
    positivity
  linarith

lemma barrier_test : barrier testNetwork 2 = 81 / 49 := by
  have h : IsLeast (edgeGain testNetwork 2 '' Set.Icc 0 1) (17 / 49) := by
    refine ⟨⟨1 / 16, mem_test, edgeGain_test_value⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact edgeGain_test_ge hz
  rw [barrier, h.csInf_eq, testNetwork_d]
  norm_num

lemma criticalParameter_test : criticalParameter testNetwork 2 = 1 / 16 := by
  have hs := Classical.epsilon_spec (p := fun z : ℝ => z ∈ Set.Ioo (0 : ℝ) 1 ∧
    gain testNetwork (allocation testNetwork 2 z).2 =
      z * gain testNetwork (allocation testNetwork 2 z).1) ⟨1 / 16, by norm_num, by
        rw [allocation_test_value, gain_test, gain_test]
        norm_num⟩
  change criticalParameter testNetwork 2 ∈ Set.Ioo (0 : ℝ) 1 ∧ _ at hs
  obtain ⟨hz, he⟩ := hs
  change gain testNetwork (allocation testNetwork 2 (criticalParameter testNetwork 2)).2 =
    criticalParameter testNetwork 2 *
      gain testNetwork (allocation testNetwork 2 (criticalParameter testNetwork 2)).1 at he
  set z := criticalParameter testNetwork 2
  have hz' : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
  obtain ⟨h1, h2, h3, h4⟩ := allocation_test hz' 0
  obtain ⟨-, -, h3', -⟩ := allocation_test hz' 1
  have e := allocation_test_eq hz'
  rw [gain_test, gain_test, h3', ← e, h3] at he
  rw [h3] at h2 h4
  set t := (allocation testNetwork 2 z).2 (0 : Fin 2)
  have ht : 0 < t + 4 / 3 := by linarith
  have hb : 0 < 2 - t + 4 / 3 := by linarith
  have hb' : 0 < 2 - t := by linarith
  have ht0 : 0 < t := by
    rcases h1.eq_or_lt with h | h
    · rw [← h] at h4
      have := hz.1
      norm_num at h4
      linarith
    · exact h
  have hz2 : z = t * (t + 4 / 3) / ((2 - t) * (2 - t + 4 / 3)) := by
    rw [eq_div_iff (by positivity)]
    linarith
  have ht1 : t ≠ 1 := by
    intro h
    rw [h] at hz2
    norm_num at hz2
    linarith [hz.2]
  rw [hz2] at he
  have he2 : (t - 1) * (81 * (t * (2 - t)) - 32) = 0 := by
    field_simp at he
    have h5 : t * (2 - t + 4 / 3) ^ 3 = (2 - t) * (t + 4 / 3) ^ 3 := by
      have : (0 : ℝ) < t * (2 - t) := by positivity
      nlinarith
    nlinarith
  have he3 : 81 * (t * (2 - t)) - 32 = 0 :=
    (mul_eq_zero.1 he2).resolve_left (sub_ne_zero.2 ht1)
  have ht2 : t = 2 / 9 := by
    have : (t - 2 / 9) * (t - 16 / 9) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  rw [hz2, ht2]
  norm_num

lemma criticalPoint_test : criticalPoint testNetwork 2 = fun _ => 2 / 9 := by
  rw [criticalPoint, criticalParameter_test, allocation_test_value]

lemma price_test (j : Fin testNetwork.L) : price testNetwork 2 j = 27 / 343 := by
  rw [price, criticalPoint_test, fderiv_gain_single testNetwork (fun _ => by norm_num) j]
  change Fin 2 at j
  have h : ∏ i ∈ Finset.univ.erase j, (2 / 9 : ℝ) / (2 / 9 + 4 / 3) = 1 / 7 := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
    norm_num
  change (4 / 3 : ℝ) / (2 / 9 + 4 / 3) ^ 2 *
    ∏ i ∈ Finset.univ.erase j, (2 / 9 : ℝ) / (2 / 9 + 4 / 3) = 27 / 343
  rw [h]
  norm_num

/-- The test of the test network at `k = 2` compares the sum of the two squared singular values with
`4/9`. -/
lemma testBit_test (W : Weights testNetwork) : TestBit testNetwork 2 W ↔
    4 / 9 < spectralVector testNetwork 2 W (0 : Fin 2) +
      spectralVector testNetwork 2 W (1 : Fin 2) := by
  rw [TestBit]
  simp only [price_test, criticalPoint_test, ← Finset.mul_sum]
  rw [mul_lt_mul_iff_right₀ (by norm_num)]
  have h1 : ∑ _j : Fin testNetwork.L, (2 / 9 : ℝ) = 4 / 9 := by
    refine (Fin.sum_univ_two (fun _ : Fin 2 => (2 / 9 : ℝ))).trans ?_
    norm_num
  have h2 : ∑ j : Fin testNetwork.L, spectralVector testNetwork 2 W j =
      spectralVector testNetwork 2 W (0 : Fin 2) + spectralVector testNetwork 2 W (1 : Fin 2) :=
    Fin.sum_univ_two (fun j : Fin 2 => spectralVector testNetwork 2 W j)
  rw [h1, h2]

end ExactDropoutLossBarriersBetweenArbitraryDeep
