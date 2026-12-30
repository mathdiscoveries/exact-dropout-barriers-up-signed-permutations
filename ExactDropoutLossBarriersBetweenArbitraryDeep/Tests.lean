/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.FamilyPaths
public import ExactDropoutLossBarriersBetweenArbitraryDeep.Spectral
public import ExactDropoutLossBarriersBetweenArbitraryDeep.Prices

/-!
# The tests

A live tuple with equality in the test at `k` has loss at least `H_k`, and the test tells apart the
families on the two sides of a missing edge. These are the bounds (8) and (9) in Section 6 of the written
proof.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set
open scoped Matrix

universe u

variable {N : Network} {k : ℕ}

/-- The large part of the allocation at `z_k`. -/
noncomputable def criticalLarge (N : Network) (k : ℕ) : Fin N.L → ℝ := (allocation N k (criticalParameter N k)).1

/-- The price vector is the common gradient at the two parts of the allocation. -/
lemma pricePair (hk : 2 ≤ k) (hB : strictness N k < 1) :
    PricePair N (price N k) (criticalPoint N k) (criticalLarge N k) := by
  obtain ⟨hz, he⟩ := criticalParameter_spec hk hB
  have hz' : criticalParameter N k ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
  have ht : ∀ j, 0 < criticalPoint N k j := allocation_snd_pos hk ⟨hz.1, hz.2.le⟩
  have hb : ∀ j, 0 < criticalLarge N k j := allocation_fst_pos hk hz'
  have he' : gain N (criticalPoint N k) = criticalParameter N k * gain N (criticalLarge N k) := he
  have hal := isAllocation_allocation N hk hz'
  have hp : ∀ j, price N k j =
      gain N (criticalPoint N k) * (N.a j / (criticalPoint N k j * (criticalPoint N k j + N.a j))) := by
    intro j
    rw [price, fderiv_gain_single N (fun j => (ht j).le), gain, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have h1 := (ht j).ne'
    have h2 := (add_pos (ht j) (N.a_pos j)).ne'
    field_simp
  have hgt : ∀ j, price N k j * (criticalPoint N k j * (criticalPoint N k j + N.a j)) =
      gain N (criticalPoint N k) * N.a j := by
    intro j
    rw [hp]
    have h1 := (ht j).ne'
    have h2 := (add_pos (ht j) (N.a_pos j)).ne'
    field_simp
  refine ⟨fun j => ?_, ht, hb, hgt, fun j => ?_, ?_⟩
  · rw [hp]
    exact mul_pos (gain_pos N ht) (div_pos (N.a_pos j) (mul_pos (ht j) (add_pos (ht j) (N.a_pos j))))
  · have h1 : criticalPoint N k j * (criticalPoint N k j + N.a j) =
        criticalParameter N k * (criticalLarge N k j * (criticalLarge N k j + N.a j)) := (hal j).2.2.2
    have h2 := hgt j
    rw [h1, he'] at h2
    refine mul_left_cancel₀ hz.1.ne' ?_
    linear_combination h2
  · rw [he']
    exact mul_lt_of_lt_one_left (gain_pos N hb) hz.2

lemma critical_sum (hk : 2 ≤ k) (hB : strictness N k < 1) (j : Fin N.L) :
    ((k : ℝ) - 1) * criticalLarge N k j + criticalPoint N k j = N.n j := by
  obtain ⟨hz, -⟩ := criticalParameter_spec hk hB
  exact (isAllocation_allocation N hk ⟨hz.1.le, hz.2.le⟩ j).2.2.1

lemma critical_gain (hk : 2 ≤ k) (hkD : k ≤ maxRank N) (hB : strictness N k < 1) :
    N.d - barrier N k = ((k : ℝ) - 1) * gain N (criticalLarge N k) + gain N (criticalPoint N k) := by
  obtain ⟨-, hz, hmin, -⟩ := (barrier_heights N k hk hkD).2.2.1 hB
  have hz' : criticalParameter N k ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
  rw [barrier, sInf_image_of_isMinOn hz' hmin, sub_sub_cancel]; rfl

/-- The gain at the smaller point is below its cost. -/
lemma PricePair.gain_lt_cost {p t b : Fin N.L → ℝ} (h : PricePair N p t b) : gain N t < ∑ j, p j * t j := by
  have h1 := slope_of_two h.beta_pos h.t_pos h.b_pos (PricePair.stationary h.p_pos h.grad_t)
    (PricePair.stationary h.p_pos h.grad_b) h.lt
  have h2 : ∑ j, p j * t j = gain N t * ∑ j, N.a j / (t j + N.a j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 := h.grad_t j
    have h4 := (add_pos (h.t_pos j) (N.a_pos j)).ne'
    rw [mul_div_assoc', eq_div_iff h4, ← h3]; ring
  have h3 : slope N t ≤ ∑ j, N.a j / (t j + N.a j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h4 := h.t_pos j
    have h5 := N.a_pos j
    exact div_le_div_of_nonneg_left h5.le (by linarith) (by linarith)
  rw [h2]
  exact lt_mul_of_one_lt_right (gain_pos N h.t_pos) (h1.1.trans_le h3)

/-- **The bound (8).** Equality in the test bounds the gain by `d - H_k`. -/
theorem gain_le_of_test_eq (hk : 2 ≤ k) (hkD : k ≤ maxRank N) (hB : strictness N k < 1) {A : HiddenTuple N}
    (hA : UnitRowTuple N A)
    (he : ∑ j, price N k j * spectrumRow A (k - 1) j = ∑ j, price N k j * criticalPoint N k j) :
    tupleGain N A ≤ N.d - barrier N k := by
  have h := pricePair hk hB
  rw [critical_gain hk hkD hB]
  refine (tupleGain_le_sum A).trans ?_
  set p := price N k
  set t := criticalPoint N k
  set b := criticalLarge N k
  set T := ∑ j, p j * t j
  set c : ℕ → ℝ := fun i => ∑ j, p j * spectrumRow A i j
  have hanti : Antitone c := fun i i' hii => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (spectrumRow_antitone A j hii) (h.p_pos j).le
  have hT : 0 < T := h.cost_pos
  have hgT := h.gain_lt_cost
  have hkn : k ≤ N.dim (Fin.last N.L) := le_dim_of_le_maxRank hkD _
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkn
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at he
  have hck : c k' = T := he
  have h1 : ∀ i ∈ Finset.range k', gain N (spectrumRow A i) ≤ gain N b + c i - ∑ j, p j * b j := fun i hi =>
    h.gain_le_tangent (spectrumRow_nonneg A i) (by
      change T ≤ c i; rw [← hck]; exact hanti (Finset.mem_range.1 hi).le)
  have h2 : ∀ i, k' ≤ i → gain N (spectrumRow A i) ≤ c i / T * gain N t := by
    intro i hi
    have := h.gain_le_chord (spectrumRow_nonneg A i) (by change c i ≤ T; rw [← hck]; exact hanti hi)
    rw [div_mul_eq_mul_div, le_div_iff₀ hT]; exact this
  have h3 : ∀ i, k' ≤ i → gain N (spectrumRow A i) ≤ c i := by
    intro i hi
    have hc0 : 0 ≤ c i := Finset.sum_nonneg fun j _ => mul_nonneg (h.p_pos j).le (spectrumRow_nonneg A i j)
    refine (h2 i hi).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hT]
    exact mul_le_mul_of_nonneg_left hgT.le hc0
  have h4 : gain N (spectrumRow A k') ≤ gain N t := by
    have := h2 k' le_rfl
    rwa [hck, div_self hT.ne', one_mul] at this
  have hsum : ∑ i ∈ Finset.range (k' + 1 + m), c i ≤ ∑ j, p j * (N.n j : ℝ) := by
    simp only [c]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_spectrumRow_le hA j _) (h.p_pos j).le
  have hn : ∑ j, p j * (N.n j : ℝ) = k' * ∑ j, p j * b j + T := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := critical_sum hk hB j
    push_cast at this
    rw [← this]; ring
  rw [hm, Finset.sum_range_add, Finset.sum_range_succ]
  rw [Finset.sum_range_add, Finset.sum_range_succ] at hsum
  have h5 := Finset.sum_le_sum h1
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, nsmul_eq_mul] at h5
  have h6 : ∑ i ∈ Finset.range m, gain N (spectrumRow A (k' + 1 + i)) ≤ ∑ i ∈ Finset.range m, c (k' + 1 + i) :=
    Finset.sum_le_sum fun i _ => h3 _ (by omega)
  push_cast
  rw [hck] at hsum
  rw [hn] at hsum
  linarith

/-- The margin of the test at `k`. -/
noncomputable def testMargin (N : Network) (k : ℕ) (W : Weights N) : ℝ :=
  ∑ j, price N k j * spectralVector N k W j - ∑ j, price N k j * criticalPoint N k j

lemma testBit_iff (W : Weights N) : TestBit N k W ↔ 0 < testMargin N k W := sub_pos.symm

section loss

variable {Ω : Type u} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ}

lemma testMargin_ne_zero (hξ : IsMaskFamily N μ ξ) (hk : 2 ≤ k) (hkD : k ≤ maxRank N) (hB : strictness N k < 1)
    {W : Weights N} (hW : IsLive N W) (hl : loss N μ ξ W < barrier N k) : testMargin N k W ≠ 0 := by
  intro h0
  have h := factors_of_isLive hW
  have h1 := gain_le_of_test_eq hk hkD hB h.unit (sub_eq_zero.1 h0)
  have h2 := h.le_loss hξ
  linarith

end loss

lemma testMargin_act {W : Weights N} (hW : IsLive N W) (P : HiddenSymmetry N) :
    testMargin N k (act N P W) = testMargin N k W := by
  have h : ∀ j, spectralVector N k (act N P W) j = spectralVector N k W j := by
    intro j
    rw [spectralVector_eq, spectralVector_eq, (normalizedWeight_act hW P).2]
    exact congrFun (squaredSingular_mul_orth (symmetryMatrix_orth' P j.succ)
      (by rw [Matrix.transpose_transpose]; exact symmetryMatrix_orth' P j.castSucc)) _
  simp only [testMargin, h]

/-! ### The tests on the families -/

/-- The spectrum of a uniform tuple. -/
lemma squaredSingular_uniform {r : ℕ} (hr : 1 ≤ r) {A : HiddenTuple N}
    {U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ} (hA : UnitRowTuple N A)
    (hc : Channels A U fun _ => uniformRow N r) (j : Fin N.L) (i : ℕ) :
    squaredSingular (A j) i = if i < r then uniformRow N r j else 0 := by
  have hcp := uniformRow_pos (N := N) hr j
  have hrc : (r : ℝ) * uniformRow N r j = N.n j := by
    rw [← sum_uniformRow hr j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hAe := hc.eq_of_sum hA (sum_uniformRow hr j)
  have hd : (Matrix.diagonal fun _ : Fin r => √(uniformRow N r j)) =
      √(uniformRow N r j) • (1 : Matrix (Fin r) (Fin r) ℝ) := by rw [Matrix.smul_one_eq_diagonal]
  have hH : (A j)ᵀ * A j = uniformRow N r j • (U j.castSucc * (U j.castSucc)ᵀ) := by
    rw [hAe, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hcp.le]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U j.succ)ᵀ, hc.orth, Matrix.one_mul]
  obtain ⟨V, hV⟩ := exists_isSpectrum (A j)
  have htop : ∀ q, topSum (A j) q ≤ r * uniformRow N r j := fun q => by
    rw [hrc]; exact (topSum_le_trace (A j) q).trans (le_of_eq (trace_gram (hA j)))
  have hr1 : (r : ℝ) * uniformRow N r j ≤ topSum (A j) r := by
    have h1 := hV.trace_le (hc.orth j.castSucc)
    have h2 : (U j.castSucc)ᵀ * ((A j)ᵀ * A j) * U j.castSucc =
        uniformRow N r j • (1 : Matrix (Fin r) (Fin r) ℝ) := by
      rw [hH, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hc.orth, Matrix.one_mul, hc.orth]
    rw [h2, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm] at h1
    exact h1
  have h0 : squaredSingular (A j) 0 ≤ uniformRow N r j := by
    obtain ⟨E, hE, h1⟩ := hV.exists_trace_eq (q := 1) (by
      have := le_dim_of_le_maxRank hc.rank_le j.castSucc; omega)
    rw [Finset.sum_range_one] at h1
    rw [← h1, hH, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    refine mul_le_of_le_one_right hcp.le ?_
    have h2 := trace_projection (Z := Eᵀ) (hc.orth j.castSucc)
    have h3 := Factors.trace_mul_transpose_nonneg (Eᵀ - Eᵀ * U j.castSucc * (U j.castSucc)ᵀ)
    rw [Matrix.transpose_transpose, hE, Matrix.trace_one, Fintype.card_fin, Nat.cast_one] at h2
    have h4 : Eᵀ * (U j.castSucc * (U j.castSucc)ᵀ) * E = (Eᵀ * U j.castSucc) * (Eᵀ * U j.castSucc)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
    rw [h4]; linarith
  split_ifs with hi
  · -- all of the first `r` entries are at most `c`, and their sum is `r c`
    by_contra hne
    have hle : ∀ i, squaredSingular (A j) i ≤ uniformRow N r j := fun i =>
      (squaredSingular_antitone (A j) (Nat.zero_le i)).trans h0
    have h1 : topSum (A j) r < ∑ _i ∈ Finset.range r, uniformRow N r j :=
      Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_range.2 hi, lt_of_le_of_ne (hle i) hne⟩
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    linarith
  · have h1 := htop (i + 1)
    have h2 := topSum_mono (A j) (not_lt.1 hi)
    have h3 := squaredSingular_eq (A j) i
    exact le_antisymm (by linarith) (squaredSingular_nonneg _ _)

lemma spectralVector_of_mem {r : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) {W : Weights N} (hW : W ∈ uniformFamily N r) :
    IsLive N W ∧ ∀ j, spectralVector N k W j = if k ≤ r then uniformRow N r j else 0 := by
  obtain ⟨U, F, h, rfl⟩ := mem_uniformFamily.1 hW
  have hf := h.factors hr
  refine ⟨hf.isLive, fun j => ?_⟩
  rw [spectralVector_eq, hf.unique.1]
  refine (squaredSingular_uniform hr (h.tuple_unit hr) (h.channels hr) j (k - 1)).trans ?_
  have : k - 1 < r ↔ k ≤ r := by omega
  simp only [this]

/-- The test at `k` fails on the families of rank below `k`. -/
lemma not_testBit_of_lt {r : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) (hB : strictness N k < 1) (hrk : r < k) {W : Weights N}
    (hW : W ∈ uniformFamily N r) : ¬ TestBit N k W := by
  have h := pricePair (N := N) hk hB
  have h1 := (spectralVector_of_mem (k := k) hr (by omega) hW).2
  rw [TestBit, not_lt]
  simp only [h1, ite_eq_right (not_le.2 hrk), mul_zero, Finset.sum_const_zero]
  exact h.cost_pos.le

/-- **The bound (9).** The test at `k` holds on the families of rank at least `k` below the level `H_k`. -/
lemma testBit_of_le {q : ℕ} (hk : 2 ≤ k) (hkD : k ≤ maxRank N) (hB : strictness N k < 1) (hkq : k ≤ q)
    (hl : rankLoss N q < barrier N k) {W : Weights N} (hW : W ∈ uniformFamily N q) : TestBit N k W := by
  have h := pricePair (N := N) hk hB
  have hq : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 := (spectralVector_of_mem (k := k) hq (by omega) hW).2
  rw [TestBit]
  simp only [h1, ite_eq_left hkq]
  by_contra! hle
  have h2 := h.gain_le_chord (fun j => (uniformRow_pos (N := N) hq j).le) hle
  have h3 := critical_gain hk hkD hB
  have h4 := h.chord_lt
  have hT := h.cost_pos
  have h5 : q * ∑ j, price N k j * uniformRow N q j =
      ((k : ℝ) - 1) * ∑ j, price N k j * criticalLarge N k j + ∑ j, price N k j * criticalPoint N k j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h6 := critical_sum hk hB j
    have h7 : q * uniformRow N q j = N.n j := by rw [uniformRow]; field_simp
    calc _ = price N k j * (q * uniformRow N q j) := by ring
      _ = _ := by rw [h7, ← h6]; ring
  have h6 : rankLoss N q = N.d - q * gain N (uniformRow N q) := rfl
  have h7 : ((k : ℝ) - 1) * gain N (criticalLarge N k) + gain N (criticalPoint N k) <
      q * gain N (uniformRow N q) := by linarith
  have h8 := mul_lt_mul_of_pos_right h7 hT
  have h9 := mul_le_mul_of_nonneg_left h2 hq0.le
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := one_le_sub_one hk
  have h10 := mul_lt_mul_of_pos_left h4 (by linarith : (0 : ℝ) < (k : ℝ) - 1)
  have h11 : (q : ℝ) * ((∑ j, price N k j * uniformRow N q j) * gain N (criticalPoint N k)) =
      (((k : ℝ) - 1) * ∑ j, price N k j * criticalLarge N k j + ∑ j, price N k j * criticalPoint N k j) *
        gain N (criticalPoint N k) := by rw [← h5]; ring
  nlinarith

end ExactDropoutLossBarriersBetweenArbitraryDeep
