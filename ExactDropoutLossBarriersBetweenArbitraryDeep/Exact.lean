/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Endpoint

/-!
# The exact instance

This is Section 8 of the written proof: the four-dimensional network with two hidden layers of width
four and `a = 2`. The value `H_2 = 57/16` comes from a polynomial in the
common small allocation, and `H_3` and `H_4` are shown to be at most this value.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set
open scoped Matrix

universe u

variable {N : Network}

/-! ### The output rescaled -/

section scaled

variable {Ω : Type u} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ}

/-- The rescaled tuple has the same factors, which gives its loss by formula (1). -/
lemma loss_smul_output (hξ : IsMaskFamily N μ ξ) {r : ℕ} (hr : 1 ≤ r) {V : Weights N}
    (hV : V ∈ uniformFamily N r) (s : ℝ) :
    loss N μ ξ (V.1, s • V.2) = N.d - (1 - (1 - s) ^ 2) * (N.d - rankLoss N r) := by
  obtain ⟨U, F, h, rfl⟩ := mem_uniformFamily.1 hV
  have hf := h.factors hr
  have hf' : Factors N ((familyWeights N r U F).1, s • (familyWeights N r U F).2) h.tuple
      fun j _ => familyScale N r j.castSucc := ⟨hf.pos, hf.unit, hf.eq⟩
  have h1 : (s • (familyWeights N r U F).2) * scaledRoot N h.tuple (fun j _ => familyScale N r j.castSucc)
      (Fin.last N.L) = s • (fullTransfer N h.tuple)ᵀ := by
    rw [Matrix.smul_mul, h.output hr]
  have h2 : s • (fullTransfer N h.tuple)ᵀ - (fullTransfer N h.tuple)ᵀ = (s - 1) • (fullTransfer N h.tuple)ᵀ := by
    rw [sub_smul, one_smul]
  have h3 : ((fullTransfer N h.tuple)ᵀ * fullTransfer N h.tuple).trace = N.d - rankLoss N r :=
    tupleGain_uniform hr (h.tuple_unit hr) (h.channels hr)
  rw [hf'.loss_eq hξ]
  dsimp only
  rw [h1, h2, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, h3, tupleGain, h3, smul_eq_mul]
  ring

end scaled

lemma testBit_smul_output (k : ℕ) (V : Weights N) (s : ℝ) : TestBit N k (V.1, s • V.2) ↔ TestBit N k V := by
  have h1 : ∀ j, covarianceRoot N (V.1, s • V.2) j = covarianceRoot N V j := fun j => rfl
  have h2 : ∀ j, spectralVector N k (V.1, s • V.2) j = spectralVector N k V j := fun j => rfl
  rw [TestBit, TestBit]
  simp only [h2]

/-! ### The numbers of the network -/

lemma gain_exact (x : ℝ) : gain exactNetwork (fun _ => x) = (x / (x + 2)) ^ 2 := by
  change ∏ _j : Fin 2, x / (x + 2) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma maxRank_exact : maxRank exactNetwork = 4 := by
  have : (insert exactNetwork.d (Set.range exactNetwork.n) : Set ℕ) = {4} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨Or.inl rfl, ?_⟩
    rintro x (rfl | ⟨j, rfl⟩) <;> rfl
  rw [maxRank, this, csInf_singleton]

lemma strictness_exactNetwork (k : ℕ) : strictness exactNetwork k = 2 * (2 / (2 * 4 / k + 2)) := by
  change ∑ _j : Fin 2, (2 : ℝ) / (2 * ((4 : ℕ) : ℝ) / k + 2) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

lemma rankLoss_exact (r : ℕ) : rankLoss exactNetwork r = 4 - r * ((4 / r) / (4 / r + 2)) ^ 2 := by
  change ((4 : ℕ) : ℝ) - r * gain exactNetwork (fun _ => ((4 : ℕ) : ℝ) / r) = _
  rw [gain_exact]
  norm_num

/-- Along an edge all layers have the same allocation `(b, x)`. -/
lemma edgeGain_exact {k : ℕ} (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ∃ b x : ℝ, 0 ≤ x ∧ x ≤ b ∧ ((k : ℝ) - 1) * b + x = 4 ∧
      edgeGain exactNetwork k z = ((k : ℝ) - 1) * (b / (b + 2)) ^ 2 + (x / (x + 2)) ^ 2 := by
  obtain ⟨h1, h2, h3, -⟩ := isAllocation_allocation exactNetwork hk hz (0 : Fin 2)
  have e2 : (allocation exactNetwork k z).2 = fun _ => (allocation exactNetwork k z).2 (0 : Fin 2) :=
    funext fun j => (allocation_snd hk hz j).trans (allocation_snd (N := exactNetwork) hk hz (0 : Fin 2)).symm
  have e1 : (allocation exactNetwork k z).1 = fun _ => (allocation exactNetwork k z).1 (0 : Fin 2) :=
    funext fun j => by
      rw [allocation_fst hk hz j, allocation_fst (N := exactNetwork) hk hz (0 : Fin 2), congrFun e2 j]; rfl
  refine ⟨(allocation exactNetwork k z).1 (0 : Fin 2), (allocation exactNetwork k z).2 (0 : Fin 2), h1, h2,
    h3.trans (by change ((4 : ℕ) : ℝ) = 4; norm_num), ?_⟩
  rw [edgeGain]
  nth_rewrite 1 [e1]
  nth_rewrite 1 [e2]
  rw [gain_exact, gain_exact]

lemma edge_two_bound {b x : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) (h : b + x = 4) :
    7 / 16 ≤ (b / (b + 2)) ^ 2 + (x / (x + 2)) ^ 2 := by
  obtain rfl : b = 4 - x := by linarith
  have h1 : 0 < 4 - x + 2 := by linarith
  have h2 : 0 < x + 2 := by linarith
  have h3 : ((4 - x) / (4 - x + 2)) ^ 2 + (x / (x + 2)) ^ 2 - 7 / 16 =
      (5 * x ^ 2 - 20 * x + 4) ^ 2 / (16 * (4 - x + 2) ^ 2 * (x + 2) ^ 2) := by
    field_simp
    ring
  have h4 : 0 ≤ (5 * x ^ 2 - 20 * x + 4) ^ 2 / (16 * (4 - x + 2) ^ 2 * (x + 2) ^ 2) := by positivity
  linarith

lemma edge_three_bound {b x : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) (h : 2 * b + x = 4) :
    7 / 16 ≤ 2 * (b / (b + 2)) ^ 2 + (x / (x + 2)) ^ 2 := by
  obtain rfl : b = (4 - x) / 2 := by linarith
  have h1 : 0 < 8 - x := by linarith
  have h2 : 0 < x + 2 := by linarith
  have h5 : (4 - x) / 2 + 2 = (8 - x) / 2 := by ring
  have h3 : 2 * ((4 - x) / 2 / ((4 - x) / 2 + 2)) ^ 2 + (x / (x + 2)) ^ 2 - 7 / 16 =
      (41 * x ^ 4 - 300 * x ^ 3 + 612 * x ^ 2 - 320 * x + 256) / (16 * (8 - x) ^ 2 * (x + 2) ^ 2) := by
    rw [h5]
    field_simp
    ring
  have h6 : 0 ≤ 41 * x ^ 4 - 300 * x ^ 3 + 612 * x ^ 2 - 320 * x + 256 := by
    have h7 : x ≤ 4 / 3 := by linarith
    nlinarith [sq_nonneg (x ^ 2), sq_nonneg (x * (x - 4 / 3)), sq_nonneg (x - 1 / 2), mul_nonneg hx hx,
      mul_nonneg (mul_nonneg hx hx) (by linarith : 0 ≤ 4 / 3 - x), sq_nonneg (x - 2 / 3)]
  have h4 := div_nonneg h6 (by positivity : 0 ≤ 16 * (8 - x) ^ 2 * (x + 2) ^ 2)
  linarith

/-- The small allocation `2 - 4 / √5` at the minimum of the edge at rank two. -/
lemma exists_edge_two : ∃ z ∈ Icc (0 : ℝ) 1, edgeGain exactNetwork 2 z = 7 / 16 := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h50 : 0 < √5 := Real.sqrt_pos.2 (by norm_num)
  have h52 : 2 < √5 := by nlinarith
  obtain ⟨y, hy⟩ : ∃ y, y = 4 / √5 := ⟨_, rfl⟩
  have hy2 : 5 * y ^ 2 = 16 := by rw [hy, div_pow, sq √5, h5]; norm_num
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y < 2 := by nlinarith
  have hd : 0 < (2 + y) * (2 + y + 2) := by positivity
  have hz : (2 - y) * (2 - y + 2) / ((2 + y) * (2 + y + 2)) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le, (div_le_one hd).2 (by nlinarith)⟩
  refine ⟨_, hz, ?_⟩
  have h1 := (isAllocation_iff exactNetwork le_rfl hz (fun _ => 2 + y) (fun _ => 2 - y)).1 fun j => by
    change 0 ≤ 2 - y ∧ 2 - y ≤ 2 + y ∧ (((2 : ℕ) : ℝ) - 1) * (2 + y) + (2 - y) = ((4 : ℕ) : ℝ) ∧
      (2 - y) * (2 - y + 2) = _ * ((2 + y) * (2 + y + 2))
    refine ⟨by linarith, by linarith, by push_cast; ring, (div_mul_cancel₀ _ hd.ne').symm⟩
  rw [edgeGain, h1, gain_exact, gain_exact]
  have e1 : 2 + y + 2 ≠ 0 := by linarith
  have e2 : 2 - y + 2 ≠ 0 := by linarith
  push_cast
  field_simp
  have : y ^ 2 = 16 / 5 := by linarith
  have h4 : y ^ 4 = (16 / 5) ^ 2 := by rw [← this]; ring
  ring_nf
  rw [h4, this]
  norm_num

lemma barrier_exact_two : barrier exactNetwork 2 = 57 / 16 := by
  obtain ⟨z, hz, h⟩ := exists_edge_two
  have h1 : IsLeast (edgeGain exactNetwork 2 '' Icc 0 1) (7 / 16) := by
    refine ⟨⟨z, hz, h⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨b, x, hx, hxb, hs, he⟩ := edgeGain_exact le_rfl hy
    rw [he]
    have := edge_two_bound hx hxb (by push_cast at hs; linarith)
    push_cast
    linarith
  rw [barrier, h1.csInf_eq]
  change ((4 : ℕ) : ℝ) - 7 / 16 = _
  norm_num

lemma barrier_exact_three : barrier exactNetwork 3 ≤ 57 / 16 := by
  have h1 : 7 / 16 ≤ sInf (edgeGain exactNetwork 3 '' Icc 0 1) := by
    refine le_csInf ⟨_, mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨b, x, hx, hxb, hs, he⟩ := edgeGain_exact (by norm_num : 2 ≤ 3) hy
    rw [he]
    have := edge_three_bound hx hxb (by push_cast at hs; linarith)
    push_cast
    linarith
  change ((4 : ℕ) : ℝ) - _ ≤ _
  push_cast
  linarith

lemma barrier_exact_four : barrier exactNetwork 4 ≤ 57 / 16 := by
  have h1 := ((barrier_heights exactNetwork 4 (by norm_num) maxRank_exact.ge).2.2.2
    (by rw [strictness_exactNetwork]; norm_num)).2.1
  rw [h1, rankLoss_exact]
  norm_num

lemma barrier_exact_le {k : ℕ} (hk : 2 ≤ k) (hk4 : k ≤ 4) : barrier exactNetwork k ≤ 57 / 16 := by
  interval_cases k
  · exact barrier_exact_two.le
  · exact barrier_exact_three
  · exact barrier_exact_four

/-- **The exact instance.** See `Challenge.lean`. -/
theorem exact_instance {Ω : Type u} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ξ : ∀ j : Fin exactNetwork.L, Ω → Fin (exactNetwork.n j) → ℝ)
    (hξ : IsMaskFamily exactNetwork μ ξ) (V V' : Weights exactNetwork)
    (hV : V ∈ uniformFamily exactNetwork 4) (hV' : V' ∈ uniformFamily exactNetwork 1) :
    loss exactNetwork μ ξ (V.1, (9 / 10 : ℝ) • V.2) = 89 / 25 ∧
    loss exactNetwork μ ξ (V'.1, (9 / 10 : ℝ) • V'.2) = 89 / 25 ∧
    mergeHeight exactNetwork μ ξ (V.1, (9 / 10 : ℝ) • V.2) (V'.1, (9 / 10 : ℝ) • V'.2) = 57 / 16 ∧
    IsLeast {x : ℝ | ∃ W ∈ uniformFamily exactNetwork 4, ∃ W' ∈ uniformFamily exactNetwork 1,
      ∃ γ : Path W W', IsPathPeak exactNetwork μ ξ γ x} (57 / 16) := by
  have hd : (exactNetwork.d : ℝ) = 4 := by change ((4 : ℕ) : ℝ) = 4; norm_num
  have h1 : loss exactNetwork μ ξ (V.1, (9 / 10 : ℝ) • V.2) = 89 / 25 := by
    rw [loss_smul_output hξ (by norm_num) hV, rankLoss_exact, hd]; norm_num
  have h2 : loss exactNetwork μ ξ (V'.1, (9 / 10 : ℝ) • V'.2) = 89 / 25 := by
    rw [loss_smul_output hξ le_rfl hV', rankLoss_exact, hd]; norm_num
  have hB : strictness exactNetwork 2 < 1 := by rw [strictness_exactNetwork]; norm_num
  have h2D : 2 ≤ maxRank exactNetwork := by rw [maxRank_exact]; norm_num
  refine ⟨h1, h2, ?_, ?_⟩
  · have l1 : IsLive exactNetwork (V.1, (9 / 10 : ℝ) • V.2) :=
      (spectralVector_of_mem (k := 1) (by norm_num) le_rfl hV).1
    have l2 : IsLive exactNetwork (V'.1, (9 / 10 : ℝ) • V'.2) :=
      (spectralVector_of_mem (k := 1) le_rfl le_rfl hV').1
    obtain ⟨X, hX⟩ := exists_isRepair (V.1, (9 / 10 : ℝ) • V.2)
    obtain ⟨Y, hY⟩ := exists_isRepair (V'.1, (9 / 10 : ℝ) • V'.2)
    have hX' := hX
    have hY' := hY
    rw [hX.eq_of_isLive l1] at hX'
    rw [hY.eq_of_isLive l2] at hY'
    rw [(endpoint_barrier_formula exactNetwork μ ξ hξ _ _ _ _ hX' hY').2.1, h1, h2]
    refine IsGreatest.csSup_eq ⟨Or.inr ⟨2, le_rfl, h2D, hB, ?_, barrier_exact_two.symm⟩, ?_⟩
    · rw [testBit_smul_output, testBit_smul_output]
      intro h
      refine not_testBit_of_lt le_rfl le_rfl hB (by norm_num) hV' (h.1 ?_)
      refine testBit_of_le le_rfl h2D hB (by norm_num) ?_ hV
      rw [rankLoss_exact, barrier_exact_two]; norm_num
    · rintro x ((rfl | rfl) | ⟨k, hk, hkD, -, -, rfl⟩)
      · norm_num
      · norm_num
      · exact barrier_exact_le hk (hkD.trans maxRank_exact.le)
  · have h3 := free_endpoint_law exactNetwork μ ξ hξ 1 4 le_rfl (by norm_num) maxRank_exact.ge
    have h4 : sSup (barrier exactNetwork '' Set.Ioc 1 4) = 57 / 16 := by
      refine IsGreatest.csSup_eq ⟨⟨2, ⟨by norm_num, by norm_num⟩, barrier_exact_two⟩, ?_⟩
      rintro _ ⟨k, hk, rfl⟩
      exact barrier_exact_le hk.1 hk.2
    rwa [h4] at h3

end ExactDropoutLossBarriersBetweenArbitraryDeep
