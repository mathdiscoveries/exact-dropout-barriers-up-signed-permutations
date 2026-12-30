/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Scalar

/-!
# The barrier between two neighbouring ranks

The analysis of the allocations `b(z)`, `t(z)` and of the gain `G_k(z)` in Section 4 of the written proof.
It ends with the theorem `barrier_heights`.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set Filter Topology

/-! ### One layer -/

/-- The nonnegative root `t` of `(m² - z) t² + (m² a + z (2 n + m a)) t = z n (n + m a)`, in a form without
a quotient by `m² - z`. -/
noncomputable def smallPart (m n a z : ℝ) : ℝ :=
  2 * (z * (n * (n + m * a))) / (m ^ 2 * a + z * (2 * n + m * a) +
    √((m ^ 2 * a + z * (2 * n + m * a)) ^ 2 + 4 * ((m ^ 2 - z) * (z * (n * (n + m * a))))))

section layer

variable {m n a z : ℝ}

lemma smallPart_aux (hm : 1 ≤ m) (hn : 0 < n) (ha : 0 < a) (hz : z ∈ Icc (0 : ℝ) 1) :
    0 < m ^ 2 * a + z * (2 * n + m * a) ∧ 0 ≤ (m ^ 2 - z) * (z * (n * (n + m * a))) := by
  have h1 : z ≤ m ^ 2 := hz.2.trans (by nlinarith)
  have h2 := hz.1
  have h3 : 0 < m := by linarith
  exact ⟨by positivity, mul_nonneg (by linarith) (by positivity)⟩

lemma smallPart_eq (hm : 1 ≤ m) (hn : 0 < n) (ha : 0 < a) (hz : z ∈ Icc (0 : ℝ) 1) :
    (m ^ 2 - z) * smallPart m n a z ^ 2 + (m ^ 2 * a + z * (2 * n + m * a)) * smallPart m n a z =
      z * (n * (n + m * a)) ∧ 0 ≤ smallPart m n a z := by
  obtain ⟨hB, hAC⟩ := smallPart_aux hm hn ha hz
  set B := m ^ 2 * a + z * (2 * n + m * a) with hBdef
  set C := z * (n * (n + m * a)) with hC
  have hr := Real.sq_sqrt (show 0 ≤ B ^ 2 + 4 * ((m ^ 2 - z) * C) by positivity)
  have hr0 := Real.sqrt_nonneg (B ^ 2 + 4 * ((m ^ 2 - z) * C))
  set r := √(B ^ 2 + 4 * ((m ^ 2 - z) * C))
  have hC0 : 0 ≤ C := by have := hz.1; have : 0 < m := by linarith
                         positivity
  have hs : smallPart m n a z = 2 * C / (B + r) := rfl
  have hBr : 0 < B + r := by linarith
  constructor
  · rw [hs]
    field_simp
    linear_combination (-C) * hr
  · rw [hs]; positivity

lemma differentiableAt_smallPart (hm : 1 ≤ m) (hn : 0 < n) (ha : 0 < a) (hz : z ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (smallPart m n a) z := by
  obtain ⟨hB, hAC⟩ := smallPart_aux hm hn ha hz
  have h1 : (m ^ 2 * a + z * (2 * n + m * a)) ^ 2 + 4 * ((m ^ 2 - z) * (z * (n * (n + m * a)))) ≠ 0 := by
    positivity
  have h2 : m ^ 2 * a + z * (2 * n + m * a) + √((m ^ 2 * a + z * (2 * n + m * a)) ^ 2 +
      4 * ((m ^ 2 - z) * (z * (n * (n + m * a))))) ≠ 0 := by positivity
  have d1 : DifferentiableAt ℝ (fun z : ℝ => (m ^ 2 * a + z * (2 * n + m * a)) ^ 2 +
      4 * ((m ^ 2 - z) * (z * (n * (n + m * a))))) z := by fun_prop
  have d2 : DifferentiableAt ℝ (fun z : ℝ => m ^ 2 * a + z * (2 * n + m * a)) z := by fun_prop
  have d3 : DifferentiableAt ℝ (fun z : ℝ => 2 * (z * (n * (n + m * a)))) z := by fun_prop
  exact d3.fun_div (d2.fun_add (d1.sqrt h1)) h2

lemma eq_smallPart (hm : 1 ≤ m) (hn : 0 < n) (ha : 0 < a) (hz : z ∈ Icc (0 : ℝ) 1) {b t : ℝ}
    (ht : 0 ≤ t) (hs : m * b + t = n) (he : t * (t + a) = z * (b * (b + a))) :
    t = smallPart m n a z := by
  obtain ⟨h1, h2⟩ := smallPart_eq hm hn ha hz
  obtain ⟨hB, -⟩ := smallPart_aux hm hn ha hz
  have hzm : z ≤ m ^ 2 := hz.2.trans (by nlinarith)
  have h3 : (m ^ 2 - z) * t ^ 2 + (m ^ 2 * a + z * (2 * n + m * a)) * t = z * (n * (n + m * a)) := by
    rw [← hs]
    linear_combination m ^ 2 * he
  have h4 : (t - smallPart m n a z) * ((m ^ 2 - z) * (t + smallPart m n a z) +
      (m ^ 2 * a + z * (2 * n + m * a))) = 0 := by linear_combination h3 - h1
  refine sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right ?_)
  have : 0 ≤ (m ^ 2 - z) * (t + smallPart m n a z) := mul_nonneg (by linarith) (by linarith)
  linarith

lemma hasDerivAt_smallPart (hm : 1 ≤ m) (hn : 0 < n) (ha : 0 < a) (hz : z ∈ Ioo (0 : ℝ) 1) {b t : ℝ}
    (ht : 0 ≤ t) (htb : t ≤ b) (hs : m * b + t = n) (he : t * (t + a) = z * (b * (b + a))) :
    HasDerivAt (smallPart m n a) (b * (b + a) / (2 * t + a + z / m * (2 * b + a))) z := by
  have hzI := Ioo_subset_Icc_self hz
  have hd := (differentiableAt_smallPart hm hn ha hzI).hasDerivAt
  have hT := eq_smallPart hm hn ha hzI ht hs he
  have hm0 : 0 < m := by linarith
  have hz0 := hz.1
  set d := deriv (smallPart m n a) z
  have h1 : HasDerivAt (fun z => (m ^ 2 - z) * smallPart m n a z ^ 2 +
      (m ^ 2 * a + z * (2 * n + m * a)) * smallPart m n a z - z * (n * (n + m * a)))
      (-1 * t ^ 2 + (m ^ 2 - z) * (2 * t * d) + ((2 * n + m * a) * t +
        (m ^ 2 * a + z * (2 * n + m * a)) * d) - n * (n + m * a)) z := by
    have a1 : HasDerivAt (fun z : ℝ => m ^ 2 - z) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (m ^ 2)
    have a2 : HasDerivAt (fun z : ℝ => m ^ 2 * a + z * (2 * n + m * a)) (2 * n + m * a) z := by
      simpa using ((hasDerivAt_id z).mul_const (2 * n + m * a)).const_add (m ^ 2 * a)
    have a3 : HasDerivAt (fun z : ℝ => z * (n * (n + m * a))) (n * (n + m * a)) z := by
      simpa using (hasDerivAt_id z).mul_const (n * (n + m * a))
    refine (((a1.mul (hd.pow 2)).add (a2.mul hd)).sub a3).congr_deriv ?_
    simp [← hT]
  have h2 : (fun z => (m ^ 2 - z) * smallPart m n a z ^ 2 +
      (m ^ 2 * a + z * (2 * n + m * a)) * smallPart m n a z - z * (n * (n + m * a))) =ᶠ[𝓝 z]
      fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
    rw [(smallPart_eq hm hn ha (Ioo_subset_Icc_self hy)).1, sub_self]
  have h3 := h1.unique ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq h2)
  have h4 : 0 < 2 * t + a + z / m * (2 * b + a) := by have := ht.trans htb; positivity
  refine hd.congr_deriv ?_
  rw [eq_div_iff h4.ne']
  have h5 : d * (m ^ 2 * (2 * t + a + z / m * (2 * b + a))) = m ^ 2 * (b * (b + a)) := by
    have : m ^ 2 * (2 * t + a + z / m * (2 * b + a)) = m ^ 2 * (2 * t + a) + z * m * (2 * b + a) := by
      field_simp
    rw [this]
    rw [← hs] at h3
    linear_combination h3
  have h6 : m ^ 2 * (d * (2 * t + a + z / m * (2 * b + a))) = m ^ 2 * (b * (b + a)) := by
    rw [← h5]; ring
  exact mul_left_cancel₀ (by positivity) h6

end layer

/-! ### The allocations -/

variable {N : Network} {k : ℕ}

lemma one_le_sub_one (hk : 2 ≤ k) : (1 : ℝ) ≤ (k : ℝ) - 1 := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

lemma width_pos (N : Network) (j : Fin N.L) : (0 : ℝ) < N.n j := by
  have := N.two_le_n j
  exact_mod_cast (by omega : 0 < N.n j)

lemma allocation_snd (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (j : Fin N.L) :
    (allocation N k z).2 j = smallPart ((k : ℝ) - 1) (N.n j) (N.a j) z := by
  obtain ⟨h1, -, h3, h4⟩ := isAllocation_allocation N hk hz j
  exact eq_smallPart (one_le_sub_one hk) (width_pos N j) (N.a_pos j) hz h1 h3 h4

lemma allocation_fst (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (j : Fin N.L) :
    (allocation N k z).1 j = (N.n j - (allocation N k z).2 j) / ((k : ℝ) - 1) := by
  obtain ⟨-, -, h3, -⟩ := isAllocation_allocation N hk hz j
  have := one_le_sub_one hk
  field_simp
  linarith

lemma continuousOn_allocation_snd (hk : 2 ≤ k) (j : Fin N.L) :
    ContinuousOn (fun z => (allocation N k z).2 j) (Icc 0 1) := by
  have : ContinuousOn (smallPart ((k : ℝ) - 1) (N.n j) (N.a j)) (Icc 0 1) := fun z hz =>
    (differentiableAt_smallPart (one_le_sub_one hk) (width_pos N j)
      (N.a_pos j) hz).continuousAt.continuousWithinAt
  exact this.congr fun z hz => allocation_snd hk hz j

lemma continuousOn_allocation_fst (hk : 2 ≤ k) (j : Fin N.L) :
    ContinuousOn (fun z => (allocation N k z).1 j) (Icc 0 1) :=
  ((continuousOn_const.sub (continuousOn_allocation_snd hk j)).div_const _).congr fun z hz =>
    allocation_fst hk hz j

/-- The derivative of `t_j` in the written proof. -/
noncomputable def smallSlope (N : Network) (k : ℕ) (z : ℝ) (j : Fin N.L) : ℝ :=
  (allocation N k z).1 j * ((allocation N k z).1 j + N.a j) /
    (2 * (allocation N k z).2 j + N.a j + z / ((k : ℝ) - 1) * (2 * (allocation N k z).1 j + N.a j))

lemma hasDerivAt_allocation_snd (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (j : Fin N.L) :
    HasDerivAt (fun z => (allocation N k z).2 j) (smallSlope N k z j) z := by
  obtain ⟨h1, h2, h3, h4⟩ := isAllocation_allocation N hk (Ioo_subset_Icc_self hz) j
  refine (hasDerivAt_smallPart (one_le_sub_one hk) (width_pos N j) (N.a_pos j) hz h1 h2 h3
    h4).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
  exact allocation_snd hk (Ioo_subset_Icc_self hy) j

lemma hasDerivAt_allocation_fst (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (j : Fin N.L) :
    HasDerivAt (fun z => (allocation N k z).1 j) (-smallSlope N k z j / ((k : ℝ) - 1)) z := by
  refine (((hasDerivAt_allocation_snd hk hz j).const_sub (N.n j : ℝ)).div_const
    ((k : ℝ) - 1)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
  exact allocation_fst hk (Ioo_subset_Icc_self hy) j

lemma allocation_fst_pos (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (j : Fin N.L) :
    0 < (allocation N k z).1 j := by
  obtain ⟨h1, h2, h3, h4⟩ := isAllocation_allocation N hk hz j
  have := width_pos N j
  have := one_le_sub_one hk
  by_contra! h
  have : ((k : ℝ) - 1) * (allocation N k z).1 j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
  linarith

lemma allocation_snd_pos (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) (j : Fin N.L) :
    0 < (allocation N k z).2 j := by
  obtain ⟨h1, h2, h3, h4⟩ := isAllocation_allocation N hk (Ioc_subset_Icc_self hz) j
  have hb := allocation_fst_pos (N := N) hk (Ioc_subset_Icc_self hz) j
  refine lt_of_le_of_ne h1 fun h => ?_
  rw [← h, zero_mul] at h4
  have := N.a_pos j
  have := hz.1
  exact absurd h4 (by positivity)

lemma allocation_snd_lt_fst (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) (j : Fin N.L) :
    (allocation N k z).2 j < (allocation N k z).1 j := by
  obtain ⟨h1, h2, h3, h4⟩ := isAllocation_allocation N hk (Ico_subset_Icc_self hz) j
  have hb := allocation_fst_pos (N := N) hk (Ico_subset_Icc_self hz) j
  refine lt_of_le_of_ne h2 fun h => ?_
  rw [h] at h4
  have := N.a_pos j
  have h5 : 0 < (allocation N k z).1 j * ((allocation N k z).1 j + N.a j) := by positivity
  nlinarith [hz.2]

lemma smallSlope_pos (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (j : Fin N.L) :
    0 < smallSlope N k z j := by
  obtain ⟨h1, h2, h3, h4⟩ := isAllocation_allocation N hk hz j
  have hb := allocation_fst_pos (N := N) hk hz j
  have := N.a_pos j
  have := one_le_sub_one hk
  have := hz.1
  exact div_pos (by positivity) (by positivity)

lemma strictMonoOn_allocation_snd (hk : 2 ≤ k) (j : Fin N.L) :
    StrictMonoOn (fun z => (allocation N k z).2 j) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_allocation_snd hk j) fun z hz => by
    rw [interior_Icc] at hz
    rw [(hasDerivAt_allocation_snd hk hz j).deriv]
    exact smallSlope_pos hk (Ioo_subset_Icc_self hz) j

lemma allocation_zero (hk : 2 ≤ k) :
    allocation N k 0 = (fun j => N.n j / ((k : ℝ) - 1), fun _ => 0) := by
  have := one_le_sub_one hk
  refine (isAllocation_iff N hk ⟨le_refl _, zero_le_one⟩ _ _).1 fun j => ⟨le_refl _, ?_, ?_, by ring⟩
  · exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · field_simp; ring

lemma allocation_one (hk : 2 ≤ k) :
    allocation N k 1 = (fun j => N.n j / (k : ℝ), fun j => N.n j / (k : ℝ)) := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine (isAllocation_iff N hk ⟨zero_le_one, le_refl _⟩ _ _).1 fun j => ⟨?_, le_refl _, ?_, by ring⟩
  · positivity
  · field_simp; ring

/-! ### The logarithmic slope along the edge -/

/-- The denominator `δ_j` of the written proof. -/
noncomputable def edgeDenominator (N : Network) (k : ℕ) (z : ℝ) (j : Fin N.L) : ℝ :=
  N.a j + 2 * (((k : ℝ) - 1) * (allocation N k z).2 j + z * (allocation N k z).1 j) / ((k : ℝ) - 1 + z)

/-- The sum `∑ a_j / δ_j`. -/
noncomputable def edgeSlope (N : Network) (k : ℕ) (z : ℝ) : ℝ := ∑ j, N.a j / edgeDenominator N k z j

lemma edgeDenominator_pos (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (j : Fin N.L) :
    0 < edgeDenominator N k z j := by
  obtain ⟨h1, h2, h3, h4⟩ := isAllocation_allocation N hk hz j
  have := N.a_pos j
  have := one_le_sub_one hk
  have := hz.1
  have := h1.trans h2
  unfold edgeDenominator
  positivity

lemma edgeDenominator_lt (hk : 2 ≤ k) {z z' : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hz' : z' ∈ Icc (0 : ℝ) 1)
    (h : z < z') (j : Fin N.L) : edgeDenominator N k z j < edgeDenominator N k z' j := by
  obtain ⟨h1, h2, h3, h4⟩ := isAllocation_allocation N hk hz j
  obtain ⟨h1', h2', h3', h4'⟩ := isAllocation_allocation N hk hz' j
  have hlt := allocation_snd_lt_fst (N := N) hk ⟨hz.1, h.trans_le hz'.2⟩ j
  have hmono := strictMonoOn_allocation_snd (N := N) hk j hz hz' h
  simp only at hmono
  have hm := one_le_sub_one hk
  unfold edgeDenominator
  set m := (k : ℝ) - 1
  set b := (allocation N k z).1 j
  set t := (allocation N k z).2 j
  set b' := (allocation N k z').1 j
  set t' := (allocation N k z').2 j
  have h0 := hz.1
  have h0' := hz'.1
  have hz1 := hz'.2
  have key : (m * t + z * b) / (m + z) < (m * t' + z' * b') / (m + z') := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have e1 : m * (b' - b) = -(t' - t) := by linarith
    -- first the parameter, then the point
    have p1 : 0 < m * (z' - z) * (b - t) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have p2 : 0 ≤ (m + z) * (m ^ 2 - z') * (t' - t) :=
      mul_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by linarith)
    have p3 : m * ((m * t' + z' * b') * (m + z) - (m * t + z * b) * (m + z')) =
        m * (m * (z' - z) * (b - t)) + (m + z) * (m ^ 2 - z') * (t' - t) := by
      linear_combination (z' * (m + z)) * e1
    have p4 : 0 < m * ((m * t' + z' * b') * (m + z) - (m * t + z * b) * (m + z')) := by
      rw [p3]; have : 0 < m * (m * (z' - z) * (b - t)) := mul_pos (by linarith) p1
      linarith
    linarith [(mul_pos_iff_of_pos_left (by linarith : 0 < m)).1 p4]
  rw [mul_div_assoc, mul_div_assoc]
  linarith

lemma edgeSlope_one (hk : 2 ≤ k) : edgeSlope N k 1 = strictness N k := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold edgeDenominator
  rw [allocation_one hk, sub_add_cancel]
  congr 1
  field_simp
  ring

lemma continuousOn_edgeSlope (hk : 2 ≤ k) : ContinuousOn (edgeSlope N k) (Icc 0 1) := by
  refine continuousOn_finsetSum _ fun j _ => continuousOn_const.div ?_ fun z hz =>
    (edgeDenominator_pos hk hz j).ne'
  have := one_le_sub_one hk
  exact continuousOn_const.add ((continuousOn_const.mul ((continuousOn_const.mul
    (continuousOn_allocation_snd hk j)).add (continuousOn_id.mul
    (continuousOn_allocation_fst hk j)))).div (continuousOn_const.add continuousOn_id)
    fun z hz => (by have := hz.1; linarith : (0 : ℝ) < (k : ℝ) - 1 + z).ne')

/-- The logarithm of the quotient `Q(z) = f(t) / (z f(b))` of the written proof. -/
noncomputable def edgeLog (N : Network) (k : ℕ) (z : ℝ) : ℝ :=
  Real.log (gain N (allocation N k z).2) - Real.log (gain N (allocation N k z).1) - Real.log z

lemma continuousOn_gain_snd (hk : 2 ≤ k) :
    ContinuousOn (fun z => gain N (allocation N k z).2) (Icc 0 1) :=
  continuousOn_gain (continuousOn_allocation_snd hk) fun _ hz j =>
    (isAllocation_allocation N hk hz j).1

lemma continuousOn_gain_fst (hk : 2 ≤ k) :
    ContinuousOn (fun z => gain N (allocation N k z).1) (Icc 0 1) :=
  continuousOn_gain (continuousOn_allocation_fst hk) fun _ hz j => (allocation_fst_pos hk hz j).le

lemma unimodal_edgeLog (hk : 2 ≤ k) : Unimodal (Ioc 0 1) (edgeLog N k) (edgeSlope N k) := by
  have hm := one_le_sub_one hk
  refine ⟨convex_Ioc 0 1, fun z hz => hz.1, ?_, ?_, ?_⟩
  · refine ((((continuousOn_gain_snd hk).mono Ioc_subset_Icc_self).log fun z hz => ?_).sub
      (((continuousOn_gain_fst hk).mono Ioc_subset_Icc_self).log fun z hz => ?_)).sub
      (continuousOn_id.log fun z hz => hz.1.ne')
    · exact (gain_pos N (allocation_snd_pos hk hz)).ne'
    · exact (gain_pos N (allocation_fst_pos hk (Ioc_subset_Icc_self hz))).ne'
  · intro z hz
    rw [interior_Ioc] at hz
    have hzI := Ioo_subset_Icc_self hz
    have h1 := hasDerivAt_log_gain (hasDerivAt_allocation_snd (N := N) hk hz)
      (allocation_snd_pos hk (Ioo_subset_Ioc_self hz))
    have h2 := hasDerivAt_log_gain (hasDerivAt_allocation_fst (N := N) hk hz) (allocation_fst_pos hk hzI)
    refine ((h1.sub h2).sub (Real.hasDerivAt_log hz.1.ne')).congr_deriv ?_
    rw [← Finset.sum_sub_distrib, sub_div, one_div, edgeSlope, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨g1, g2, g3, g4⟩ := isAllocation_allocation N hk hzI j
    have hb := allocation_fst_pos (N := N) hk hzI j
    have ht := allocation_snd_pos (N := N) hk (Ioo_subset_Ioc_self hz) j
    have ha := N.a_pos j
    have hz0 := hz.1
    rw [g4]
    unfold smallSlope edgeDenominator
    set m := (k : ℝ) - 1
    set b := (allocation N k z).1 j
    set t := (allocation N k z).2 j
    have hm0 : 0 < m := by linarith
    field_simp
    ring
  · intro x hx y hy hxy
    refine Finset.sum_lt_sum_of_nonempty nonempty_layers fun j _ => ?_
    exact div_lt_div_of_pos_left (N.a_pos j) (edgeDenominator_pos hk (Ioc_subset_Icc_self hx) j)
      (edgeDenominator_lt hk (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy) hxy j)

lemma edgeLog_one (hk : 2 ≤ k) : edgeLog N k 1 = 0 := by
  rw [edgeLog, allocation_one hk]
  simp

lemma edgeLog_pos_iff (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    0 < edgeLog N k z ↔ z * gain N (allocation N k z).1 < gain N (allocation N k z).2 := by
  have h1 := gain_pos N (allocation_fst_pos (N := N) hk (Ioc_subset_Icc_self hz))
  have h2 := gain_pos N (allocation_snd_pos (N := N) hk hz)
  rw [← Real.log_lt_log_iff (mul_pos hz.1 h1) h2, Real.log_mul hz.1.ne' h1.ne', edgeLog]
  constructor <;> intro h <;> linarith

lemma edgeLog_neg_iff (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    edgeLog N k z < 0 ↔ gain N (allocation N k z).2 < z * gain N (allocation N k z).1 := by
  have h1 := gain_pos N (allocation_fst_pos (N := N) hk (Ioc_subset_Icc_self hz))
  have h2 := gain_pos N (allocation_snd_pos (N := N) hk hz)
  rw [← Real.log_lt_log_iff h2 (mul_pos hz.1 h1), Real.log_mul hz.1.ne' h1.ne', edgeLog]
  constructor <;> intro h <;> linarith

lemma edgeLog_eq_iff (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    edgeLog N k z = 0 ↔ gain N (allocation N k z).2 = z * gain N (allocation N k z).1 := by
  have h1 := edgeLog_pos_iff (N := N) hk hz
  have h2 := edgeLog_neg_iff (N := N) hk hz
  constructor
  · intro h
    rw [h] at h1 h2
    exact le_antisymm (not_lt.1 fun h' => lt_irrefl _ (h1.2 h')) (not_lt.1 fun h' => lt_irrefl _ (h2.2 h'))
  · intro h
    rw [h] at h1 h2
    exact le_antisymm (not_lt.1 fun h' => lt_irrefl _ (h1.1 h')) (not_lt.1 fun h' => lt_irrefl _ (h2.1 h'))

/-- Some `z` in `(0, 1)` has a quotient `Q(z)` below one, because there are two layers at least. -/
lemma exists_edgeLog_neg (hk : 2 ≤ k) : ∃ z ∈ Ioo (0 : ℝ) 1, edgeLog N k z < 0 := by
  let M : ℝ := ∏ j, ((N.n j + N.a j) / N.a j) ^ 2
  have hM1 : ∀ j, 1 ≤ ((N.n j + N.a j) / N.a j) ^ 2 := fun j => by
    have := N.a_pos j
    have := width_pos N j
    refine one_le_pow₀ ((one_le_div (N.a_pos j)).2 (by linarith))
  have hM : 1 ≤ M := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin N.L => (1 : ℝ))
      (fun _ _ => zero_le_one) (fun j _ => hM1 j)
  refine ⟨1 / (2 * M), ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩, ?_⟩
  set z := 1 / (2 * M) with hzdef
  have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by rw [hzdef, div_lt_one (by positivity)]; linarith⟩
  have hzI := Ioo_subset_Icc_self hz
  rw [edgeLog_neg_iff hk (Ioo_subset_Ioc_self hz)]
  have h1 : gain N (allocation N k z).2 ≤
      ∏ j, (z * ((N.n j + N.a j) / N.a j) ^ 2 * ((allocation N k z).1 j / ((allocation N k z).1 j + N.a j))) := by
    refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
    · obtain ⟨g1, g2, g3, g4⟩ := isAllocation_allocation N hk hzI j
      exact div_nonneg g1 (add_nonneg g1 (N.a_pos j).le)
    · obtain ⟨g1, g2, g3, g4⟩ := isAllocation_allocation N hk hzI j
      have hb := allocation_fst_pos (N := N) hk hzI j
      have ha := N.a_pos j
      have hm := one_le_sub_one hk
      have hbn : (allocation N k z).1 j ≤ N.n j := by nlinarith
      set b := (allocation N k z).1 j
      set t := (allocation N k z).2 j
      have hz0 := hz.1
      have e : t / (t + N.a j) = z * ((b + N.a j) / (t + N.a j)) ^ 2 * (b / (b + N.a j)) := by
        field_simp
        linear_combination g4
      rw [e]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        ?_ 2) hz0.le) (by positivity)
      exact div_le_div₀ (by positivity) (by linarith) ha (by linarith)
  have h2 : ∏ j, (z * ((N.n j + N.a j) / N.a j) ^ 2 *
      ((allocation N k z).1 j / ((allocation N k z).1 j + N.a j))) =
      z ^ N.L * M * gain N (allocation N k z).1 := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rfl
  have h3 : z ^ N.L ≤ z ^ 2 := pow_le_pow_of_le_one hz.1.le hz.2.le N.two_le_L
  have h4 : z ^ N.L * M ≤ z / 2 := by
    calc z ^ N.L * M ≤ z ^ 2 * M := mul_le_mul_of_nonneg_right h3 (by linarith)
      _ = z / 2 := by rw [hzdef]; field_simp
  have h5 := gain_pos N (allocation_fst_pos (N := N) hk hzI)
  rw [h2] at h1
  have := mul_le_mul_of_nonneg_right h4 h5.le
  nlinarith [mul_pos hz.1 h5]

/-! ### The gain along the edge -/

lemma continuousOn_edgeGain (hk : 2 ≤ k) : ContinuousOn (edgeGain N k) (Icc 0 1) :=
  (continuousOn_const.mul (continuousOn_gain_fst hk)).add (continuousOn_gain_snd hk)

/-- The formula for `G_k'` in the written proof. -/
lemma hasDerivAt_edgeGain (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    ∃ c > 0, HasDerivAt (edgeGain N k)
      (c * (gain N (allocation N k z).2 - z * gain N (allocation N k z).1)) z := by
  have hzI := Ioo_subset_Icc_self hz
  have hm := one_le_sub_one hk
  have hz0 := hz.1
  refine ⟨(∑ j, N.a j * smallSlope N k z j /
    ((allocation N k z).1 j * ((allocation N k z).1 j + N.a j))) / z, div_pos ?_ hz.1, ?_⟩
  · refine Finset.sum_pos (fun j _ => ?_) nonempty_layers
    have := N.a_pos j
    have := smallSlope_pos (N := N) hk hzI j
    have := allocation_fst_pos (N := N) hk hzI j
    positivity
  · have h1 := hasDerivAt_gain (hasDerivAt_allocation_snd (N := N) hk hz)
      (allocation_snd_pos hk (Ioo_subset_Ioc_self hz))
    have h2 := hasDerivAt_gain (hasDerivAt_allocation_fst (N := N) hk hz) (allocation_fst_pos hk hzI)
    refine ((h2.const_mul ((k : ℝ) - 1)).add h1).congr_deriv ?_
    have e1 : ∑ j, N.a j * smallSlope N k z j / ((allocation N k z).2 j * ((allocation N k z).2 j + N.a j)) =
        (∑ j, N.a j * smallSlope N k z j /
          ((allocation N k z).1 j * ((allocation N k z).1 j + N.a j))) / z := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(isAllocation_allocation N hk hzI j).2.2.2]
      have := N.a_pos j
      have := allocation_fst_pos (N := N) hk hzI j
      field_simp
    have e2 : ∑ j, N.a j * (-smallSlope N k z j / ((k : ℝ) - 1)) /
        ((allocation N k z).1 j * ((allocation N k z).1 j + N.a j)) =
        -(∑ j, N.a j * smallSlope N k z j /
          ((allocation N k z).1 j * ((allocation N k z).1 j + N.a j))) / ((k : ℝ) - 1) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e1, e2]
    have : (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring

lemma edgeGain_zero (hk : 2 ≤ k) : edgeGain N k 0 = N.d - rankLoss N (k - 1) := by
  rw [edgeGain, allocation_zero hk, rankLoss]
  have h : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  have h0 : gain N (fun _ => (0 : ℝ)) = 0 := by
    obtain ⟨j, hj⟩ := nonempty_layers (N := N)
    exact Finset.prod_eq_zero hj (zero_div _)
  rw [h, h0]
  ring

lemma edgeGain_one (hk : 2 ≤ k) : edgeGain N k 1 = N.d - rankLoss N k := by
  rw [edgeGain, allocation_one hk, rankLoss]
  ring

/-- Below an interior zero the gain decreases, and above it the gain increases. -/
lemma edgeGain_lt_of_stationary (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (h : gain N (allocation N k z).2 = z * gain N (allocation N k z).1) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hyz : y ≠ z) : edgeGain N k z < edgeGain N k y := by
  have u := unimodal_edgeLog (N := N) hk
  have hz' := Ioo_subset_Ioc_self hz
  have h0 : edgeLog N k z = 0 := (edgeLog_eq_iff hk hz').2 h
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_refl _⟩
  rcases lt_or_gt_of_ne hyz with hlt | hlt
  · refine strictAntiOn_of_deriv_neg (convex_Icc 0 z)
      ((continuousOn_edgeGain hk).mono (Icc_subset_Icc_right hz.2.le)) (fun x hx => ?_)
      ⟨hy.1, hlt.le⟩ ⟨hz.1.le, le_refl _⟩ hlt
    rw [interior_Icc] at hx
    have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hz.2⟩
    obtain ⟨c, hc, hd⟩ := hasDerivAt_edgeGain (N := N) hk hxI
    rw [hd.deriv]
    refine mul_neg_of_pos_of_neg hc (sub_neg.2 ((edgeLog_neg_iff hk (Ioo_subset_Ioc_self hxI)).1 ?_))
    by_contra! hx0
    have := u.lt_of_between (Ioo_subset_Ioc_self hxI) h1 hx.2 hz.2 hx0 (edgeLog_one hk).ge
    exact this.ne' h0
  · refine strictMonoOn_of_deriv_pos (convex_Icc z 1)
      ((continuousOn_edgeGain hk).mono (Icc_subset_Icc_left hz.1.le)) (fun x hx => ?_)
      ⟨le_refl _, hz.2.le⟩ ⟨hlt.le, hy.2⟩ hlt
    rw [interior_Icc] at hx
    have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨hz.1.trans hx.1, hx.2⟩
    obtain ⟨c, hc, hd⟩ := hasDerivAt_edgeGain (N := N) hk hxI
    rw [hd.deriv]
    refine mul_pos hc (sub_pos.2 ((edgeLog_pos_iff hk (Ioo_subset_Ioc_self hxI)).1 ?_))
    exact u.lt_of_between hz' h1 hx.1 hx.2 h0.ge (edgeLog_one hk).ge

/-- The interior zero for a strict barrier. -/
lemma exists_stationary (hk : 2 ≤ k) (hB : strictness N k < 1) :
    ∃ z ∈ Ioo (0 : ℝ) 1, gain N (allocation N k z).2 = z * gain N (allocation N k z).1 := by
  have u := unimodal_edgeLog (N := N) hk
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_refl _⟩
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Ioo (0 : ℝ) 1, 0 < edgeLog N k x := by
    by_contra! h
    have hS : ∀ x ∈ Ioo (0 : ℝ) 1, 1 ≤ edgeSlope N k x := fun x hx =>
      (u.one_lt (Ioo_subset_Ioc_self hx) h1 hx.2 ((h x hx).trans (edgeLog_one hk).ge)).le
    have hc : ContinuousOn (edgeSlope N k) (closure (Ioo 0 1)) := by
      rw [closure_Ioo zero_ne_one]; exact continuousOn_edgeSlope hk
    have := closure_minimal (s := Ioo (0 : ℝ) 1) (t := Icc 0 1 ∩ edgeSlope N k ⁻¹' Ici 1)
      (fun x hx => ⟨Ioo_subset_Icc_self hx, hS x hx⟩)
      ((continuousOn_edgeSlope hk).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    rw [closure_Ioo zero_ne_one] at this
    have h2 : 1 ≤ edgeSlope N k 1 := (this ⟨zero_le_one, le_refl _⟩).2
    rw [edgeSlope_one hk] at h2
    linarith
  obtain ⟨y, hy, hy0⟩ := exists_edgeLog_neg (N := N) hk
  have hsub : uIcc y x ⊆ Ioo 0 1 := ordConnected_Ioo.uIcc_subset hy hx
  obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc
    (u.cont.mono (hsub.trans Ioo_subset_Ioc_self)) (show (0 : ℝ) ∈ uIcc (edgeLog N k y) (edgeLog N k x) by
      rw [uIcc_of_le (hy0.trans hx0).le]; exact ⟨hy0.le, hx0.le⟩)
  exact ⟨z, hsub hz, (edgeLog_eq_iff hk (Ioo_subset_Ioc_self (hsub hz))).1 hz0⟩

lemma strictness_lt_one_of_stationary (hk : 2 ≤ k) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (h : gain N (allocation N k z).2 = z * gain N (allocation N k z).1) : strictness N k < 1 := by
  have u := unimodal_edgeLog (N := N) hk
  rw [← edgeSlope_one hk]
  refine u.lt_one (Ioo_subset_Ioc_self hz) ⟨zero_lt_one, le_refl _⟩ hz.2 ?_
  rw [edgeLog_one hk, (edgeLog_eq_iff hk (Ioo_subset_Ioc_self hz)).2 h]

lemma stationary_unique (hk : 2 ≤ k) {z y : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (h : gain N (allocation N k z).2 = z * gain N (allocation N k z).1)
    (h' : gain N (allocation N k y).2 = y * gain N (allocation N k y).1) : z = y := by
  by_contra hne
  have h1 := edgeGain_lt_of_stationary hk hz h (Ioo_subset_Icc_self hy) (Ne.symm hne)
  have h2 := edgeGain_lt_of_stationary hk hy h' (Ioo_subset_Icc_self hz) hne
  linarith

lemma criticalParameter_spec (hk : 2 ≤ k) (hB : strictness N k < 1) :
    criticalParameter N k ∈ Ioo (0 : ℝ) 1 ∧
      gain N (allocation N k (criticalParameter N k)).2 =
        criticalParameter N k * gain N (allocation N k (criticalParameter N k)).1 := by
  obtain ⟨z, hz, h⟩ := exists_stationary (N := N) hk hB
  exact Classical.epsilon_spec (p := fun z : ℝ => z ∈ Set.Ioo (0 : ℝ) 1 ∧
    gain N (allocation N k z).2 = z * gain N (allocation N k z).1) ⟨z, hz, h⟩

/-- For `B_k ≥ 1` the gain decreases along the whole edge. -/
lemma strictAntiOn_edgeGain (hk : 2 ≤ k) (hB : 1 ≤ strictness N k) :
    StrictAntiOn (edgeGain N k) (Icc 0 1) := by
  have u := unimodal_edgeLog (N := N) hk
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (continuousOn_edgeGain hk) fun x hx => ?_
  rw [interior_Icc] at hx
  obtain ⟨c, hc, hd⟩ := hasDerivAt_edgeGain (N := N) hk hx
  rw [hd.deriv]
  refine mul_neg_of_pos_of_neg hc (sub_neg.2 ((edgeLog_neg_iff hk (Ioo_subset_Ioc_self hx)).1 ?_))
  rw [← edgeLog_one (N := N) hk]
  exact u.lt_of_one_le (Ioo_subset_Ioc_self hx) ⟨zero_lt_one, le_refl _⟩ hx.2 (by rwa [edgeSlope_one hk])

lemma sInf_image_of_isMinOn {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} (hx : x ∈ s) (h : IsMinOn f s x) :
    sInf (f '' s) = f x := by
  refine IsLeast.csInf_eq ⟨mem_image_of_mem f hx, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact h hy

/-- **The barrier heights.** See `Challenge.lean`. -/
theorem barrier_heights (N : Network) (k : ℕ) (hk : 2 ≤ k) (hkD : k ≤ maxRank N) :
    (∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ b t : Fin N.L → ℝ,
      IsAllocation N k z b t ↔ allocation N k z = (b, t)) ∧
    (∃! z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 ∧ IsMinOn (edgeGain N k) (Set.Icc 0 1) z) ∧
    (strictness N k < 1 →
      (∀ z ∈ Set.Ioo (0 : ℝ) 1, gain N (allocation N k z).2 = z * gain N (allocation N k z).1 ↔
        z = criticalParameter N k) ∧
      criticalParameter N k ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsMinOn (edgeGain N k) (Set.Icc 0 1) (criticalParameter N k) ∧
      max (rankLoss N (k - 1)) (rankLoss N k) < barrier N k) ∧
    (1 ≤ strictness N k →
      IsMinOn (edgeGain N k) (Set.Icc 0 1) 1 ∧
      barrier N k = rankLoss N k ∧ rankLoss N (k - 1) < rankLoss N k) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have min_of_lt : ∀ {z : ℝ}, (∀ y ∈ Icc (0 : ℝ) 1, y ≠ z → edgeGain N k z < edgeGain N k y) →
      IsMinOn (edgeGain N k) (Icc 0 1) z := fun {z} h y hy => by
    by_cases hyz : y = z
    · rw [hyz]; exact le_refl (edgeGain N k z)
    · exact (h y hy hyz).le
  have uniq : ∀ {z : ℝ}, z ∈ Icc (0 : ℝ) 1 →
      (∀ y ∈ Icc (0 : ℝ) 1, y ≠ z → edgeGain N k z < edgeGain N k y) →
      ∃! z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 ∧ IsMinOn (edgeGain N k) (Set.Icc 0 1) z := fun {z} hz h =>
    ⟨z, ⟨hz, min_of_lt h⟩, fun y hy => by
      by_contra hne
      exact absurd (hy.2 hz) (not_le.2 (h y hy.1 hne))⟩
  have anti : 1 ≤ strictness N k → ∀ y ∈ Icc (0 : ℝ) 1, y ≠ 1 → edgeGain N k 1 < edgeGain N k y :=
    fun hB y hy hne => strictAntiOn_edgeGain hk hB hy h1 (lt_of_le_of_ne hy.2 hne)
  refine ⟨fun z hz b t => isAllocation_iff N hk hz b t, ?_, fun hB => ?_, fun hB => ?_⟩
  · rcases lt_or_ge (strictness N k) 1 with hB | hB
    · obtain ⟨hz, he⟩ := criticalParameter_spec hk hB
      exact uniq (Ioo_subset_Icc_self hz) fun y hy hne => edgeGain_lt_of_stationary hk hz he hy hne
    · exact uniq h1 (anti hB)
  · obtain ⟨hz, he⟩ := criticalParameter_spec hk hB
    have hmin := min_of_lt fun y hy hne => edgeGain_lt_of_stationary hk hz he hy hne
    refine ⟨fun z hz' => ⟨fun h => stationary_unique hk hz' hz h he, fun h => h ▸ he⟩, hz, hmin, ?_⟩
    rw [barrier, sInf_image_of_isMinOn (Ioo_subset_Icc_self hz) hmin]
    have e0 := edgeGain_lt_of_stationary hk hz he h0 hz.1.ne
    have e1 := edgeGain_lt_of_stationary hk hz he h1 hz.2.ne'
    rw [edgeGain_zero hk] at e0
    rw [edgeGain_one hk] at e1
    exact max_lt (by linarith) (by linarith)
  · have hmin := min_of_lt (anti hB)
    have e := anti hB 0 h0 zero_ne_one
    rw [edgeGain_zero hk, edgeGain_one hk] at e
    refine ⟨hmin, ?_, by linarith⟩
    rw [barrier, sInf_image_of_isMinOn h1 hmin, edgeGain_one hk]
    ring

end ExactDropoutLossBarriersBetweenArbitraryDeep
