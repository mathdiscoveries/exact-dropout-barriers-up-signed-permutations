/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Scalar

/-!
# Bounds on the gain by the prices

Let `t` and `b` be positive points with a common gradient `p` of the gain and `f(t) < f(b)`. This file
proves the two bounds on `f(x)` by the cost `p · x` that Section 6 of the written proof uses, one on each
side of the cost `p · t`.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set

variable {N : Network}

/-- Among the points of equal cost the point on the curve has the largest gain. -/
lemma gain_le_curve {β p x : Fin N.L → ℝ} (hβ : ∀ j, 0 < β j) (hp : ∀ j, p j * β j = N.a j) {l : ℝ}
    (hl : 0 < l) (hx : ∀ j, 0 ≤ x j) (h : ∑ j, p j * x j = ∑ j, p j * curve N β l j) :
    gain N x ≤ gain N (curve N β l) := by
  set u := curve N β l
  have hu : ∀ j, 0 < u j := curve_pos hβ hl
  have hr : ∀ j, x j / (x j + N.a j) ≤
      u j / (u j + N.a j) * Real.exp (p j / l * (x j - u j)) := by
    intro j
    have ha := N.a_pos j
    have h1 := hx j
    have h2 := hu j
    have h3 := curve_mul hβ hl.le j
    have h4 : p j / l = N.a j / (u j * (u j + N.a j)) := by
      rw [h3, ← hp j]
      have := hβ j
      field_simp
    have h5 : p j / l * (x j - u j) + 1 ≤ Real.exp (p j / l * (x j - u j)) := Real.add_one_le_exp _
    have h6 : x j / (x j + N.a j) ≤ u j / (u j + N.a j) * (p j / l * (x j - u j) + 1) := by
      rw [h4]
      have e : u j / (u j + N.a j) * (N.a j / (u j * (u j + N.a j)) * (x j - u j) + 1) -
          x j / (x j + N.a j) = N.a j * (x j - u j) ^ 2 / ((u j + N.a j) ^ 2 * (x j + N.a j)) := by
        field_simp
        ring
      have : 0 ≤ N.a j * (x j - u j) ^ 2 / ((u j + N.a j) ^ 2 * (x j + N.a j)) := by positivity
      linarith
    exact h6.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  calc gain N x ≤ ∏ j, (u j / (u j + N.a j) * Real.exp (p j / l * (x j - u j))) :=
        Finset.prod_le_prod₀ (fun j _ => div_nonneg (hx j) (add_nonneg (hx j) (N.a_pos j).le))
          fun j _ => hr j
    _ = gain N u * Real.exp (∑ j, p j / l * (x j - u j)) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]; rfl
    _ = gain N u := by
        have : ∑ j, p j / l * (x j - u j) = (∑ j, p j * x j - ∑ j, p j * u j) / l := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [this, h, sub_self, zero_div, Real.exp_zero, mul_one]

/-- Every positive cost occurs on the curve. -/
lemma exists_curve_cost {β p : Fin N.L → ℝ} (hβ : ∀ j, 0 < β j) (hp0 : ∀ j, 0 < p j) {y : ℝ}
    (hy : 0 < y) : ∃ l, 0 < l ∧ ∑ j, p j * curve N β l j = y := by
  obtain ⟨j0, -⟩ := nonempty_layers (N := N)
  let X := y / p j0
  have hX : 0 < X := div_pos hy (hp0 j0)
  let M := X * (X + N.a j0) / β j0
  have hM : 0 ≤ M := div_nonneg (mul_nonneg hX.le (add_pos hX (N.a_pos j0)).le) (hβ j0).le
  have hc : ContinuousOn (fun l => ∑ j, p j * curve N β l j) (Icc 0 M) := fun l hl =>
    (ContinuousAt.continuousWithinAt (tendsto_finsetSum _ fun j _ =>
      (hasDerivAt_curve hβ hl.1 j).continuousAt.tendsto.const_mul (p j)))
  have h0 : ∑ j, p j * curve N β 0 j = 0 := Finset.sum_eq_zero fun j _ => by
    simp [curve, root_zero (N.a_pos j)]
  have h1 : y ≤ ∑ j, p j * curve N β M j := by
    have e : curve N β M j0 = X := by
      refine (eq_root (N.a_pos j0) hX.le ?_).symm
      have := hβ j0
      simp only [M]
      field_simp
    calc y = p j0 * curve N β M j0 := by
          rw [e]; have := hp0 j0; simp only [X]; field_simp
      _ ≤ _ := Finset.single_le_sum (f := fun j => p j * curve N β M j)
          (fun j _ => mul_nonneg (hp0 j).le (root_nonneg (N.a_pos j) (mul_nonneg hM (hβ j).le)))
          (Finset.mem_univ j0)
  obtain ⟨l, hl, hly⟩ := intermediate_value_Icc hM hc ⟨by simp only [h0]; exact hy.le, h1⟩
  refine ⟨l, lt_of_le_of_ne hl.1 ?_, hly⟩
  rintro rfl
  simp only [h0] at hly
  exact hy.ne hly

/-- Two positive points `t` and `b` with the common gradient `p` of the gain and `f(t) < f(b)`. -/
structure PricePair (N : Network) (p t b : Fin N.L → ℝ) : Prop where
  p_pos : ∀ j, 0 < p j
  t_pos : ∀ j, 0 < t j
  b_pos : ∀ j, 0 < b j
  grad_t : ∀ j, p j * (t j * (t j + N.a j)) = gain N t * N.a j
  grad_b : ∀ j, p j * (b j * (b j + N.a j)) = gain N b * N.a j
  lt : gain N t < gain N b

namespace PricePair

variable {p t b : Fin N.L → ℝ}

lemma stationary {p x : Fin N.L → ℝ} (hp : ∀ j, 0 < p j)
    (h : ∀ j, p j * (x j * (x j + N.a j)) = gain N x * N.a j) (j : Fin N.L) :
    x j * (x j + N.a j) = gain N x * (N.a j / p j) := by
  have := hp j
  field_simp
  linarith [h j]

lemma curve_t (h : PricePair N p t b) : curve N (fun j => N.a j / p j) (gain N t) = t :=
  curve_eq_of_stationary h.t_pos (stationary h.p_pos h.grad_t)

lemma curve_b (h : PricePair N p t b) : curve N (fun j => N.a j / p j) (gain N b) = b :=
  curve_eq_of_stationary h.b_pos (stationary h.p_pos h.grad_b)

lemma beta_pos (h : PricePair N p t b) (j : Fin N.L) : 0 < N.a j / p j := div_pos (N.a_pos j) (h.p_pos j)

lemma beta_mul (h : PricePair N p t b) (j : Fin N.L) : p j * (N.a j / p j) = N.a j :=
  mul_div_cancel₀ _ (h.p_pos j).ne'

lemma lt_coord (h : PricePair N p t b) (j : Fin N.L) : t j < b j := by
  rw [← congrFun h.curve_t j, ← congrFun h.curve_b j]
  exact curve_lt h.beta_pos (gain_pos N h.t_pos).le h.lt j

lemma cost_pos (h : PricePair N p t b) : 0 < ∑ j, p j * t j :=
  Finset.sum_pos (fun j _ => mul_pos (h.p_pos j) (h.t_pos j)) nonempty_layers

lemma cost_lt (h : PricePair N p t b) : ∑ j, p j * t j < ∑ j, p j * b j :=
  Finset.sum_lt_sum_of_nonempty nonempty_layers fun j _ =>
    mul_lt_mul_of_pos_left (h.lt_coord j) (h.p_pos j)

lemma cost_strictMono (h : PricePair N p t b) {l l' : ℝ} (hl : 0 ≤ l) (hll : l < l') :
    ∑ j, p j * curve N (fun j => N.a j / p j) l j < ∑ j, p j * curve N (fun j => N.a j / p j) l' j :=
  Finset.sum_lt_sum_of_nonempty nonempty_layers fun j _ =>
    mul_lt_mul_of_pos_left (curve_lt h.beta_pos hl hll j) (h.p_pos j)

lemma log_t (h : PricePair N p t b) : Real.log (gain N (curve N (fun j => N.a j / p j) (gain N t))) -
    Real.log (gain N t) = 0 := by rw [h.curve_t, sub_self]

lemma log_b (h : PricePair N p t b) : Real.log (gain N (curve N (fun j => N.a j / p j) (gain N b))) -
    Real.log (gain N b) = 0 := by rw [h.curve_b, sub_self]

lemma gain_curve_pos (h : PricePair N p t b) {l : ℝ} (hl : 0 < l) :
    0 < gain N (curve N (fun j => N.a j / p j) l) := gain_pos N (curve_pos h.beta_pos hl)

/-- On the curve the gain is at most `λ` up to the smaller point. -/
lemma gain_curve_le (h : PricePair N p t b) {l : ℝ} (hl : 0 < l) (hlt : l ≤ gain N t) :
    gain N (curve N (fun j => N.a j / p j) l) ≤ l := by
  have u := unimodal_curve (N := N) h.beta_pos
  have hs := u.one_lt (gain_pos N h.t_pos) (gain_pos N h.b_pos) h.lt (h.log_t.trans h.log_b.symm).le
  rw [← Real.log_le_log_iff (h.gain_curve_pos hl) hl, ← sub_nonpos, ← h.log_t]
  rcases hlt.eq_or_lt with e | e
  · rw [e]
  · exact (u.lt_of_one_le hl (gain_pos N h.t_pos) e hs.le).le

lemma le_gain_curve (h : PricePair N p t b) {l : ℝ} (h1 : gain N t ≤ l) (h2 : l ≤ gain N b) :
    l ≤ gain N (curve N (fun j => N.a j / p j) l) := by
  have u := unimodal_curve (N := N) h.beta_pos
  have hl := (gain_pos N h.t_pos).trans_le h1
  rw [← Real.log_le_log_iff hl (h.gain_curve_pos hl), ← sub_nonneg]
  rcases h1.eq_or_lt with e | e
  · rw [← e, h.log_t]
  rcases h2.eq_or_lt with e' | e'
  · rw [e', h.log_b]
  · exact (u.lt_of_between (gain_pos N h.t_pos) (gain_pos N h.b_pos) e e' h.log_t.ge h.log_b.ge).le

lemma gain_curve_le' (h : PricePair N p t b) {l : ℝ} (h1 : gain N b ≤ l) :
    gain N (curve N (fun j => N.a j / p j) l) ≤ l := by
  have u := unimodal_curve (N := N) h.beta_pos
  have hl := (gain_pos N h.b_pos).trans_le h1
  have hs := u.lt_one (gain_pos N h.t_pos) (gain_pos N h.b_pos) h.lt (h.log_t.trans h.log_b.symm).ge
  rw [← Real.log_le_log_iff (h.gain_curve_pos hl) hl, ← sub_nonpos, ← h.log_b]
  rcases h1.eq_or_lt with e | e
  · rw [e]
  · exact (u.lt_of_le_one (gain_pos N h.b_pos) hl e hs.le).le

/-- The bound below the cost of the smaller point: the chord of the convex part. The written proof
uses it in the form `V_p(y) ≤ y f(t) / T`. -/
theorem gain_le_chord (h : PricePair N p t b) {x : Fin N.L → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hc : ∑ j, p j * x j ≤ ∑ j, p j * t j) :
    gain N x * ∑ j, p j * t j ≤ (∑ j, p j * x j) * gain N t := by
  have hy0 : 0 ≤ ∑ j, p j * x j := Finset.sum_nonneg fun j _ => mul_nonneg (h.p_pos j).le (hx j)
  rcases hy0.eq_or_lt with hy | hy
  · have hx0 : ∀ j, x j = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (h.p_pos j).le (hx j)).1 hy.symm j (Finset.mem_univ j)
      exact (mul_eq_zero.1 this).resolve_left (h.p_pos j).ne'
    have hg : gain N x = 0 := by
      obtain ⟨j, hj⟩ := nonempty_layers (N := N)
      exact Finset.prod_eq_zero hj (by rw [hx0 j, zero_div])
    rw [hg, ← hy, zero_mul, zero_mul]
  · obtain ⟨l, hl, hly⟩ := exists_curve_cost (N := N) h.beta_pos h.p_pos hy
    have hg := gain_le_curve h.beta_pos h.beta_mul hl hx hly.symm
    have hlt : l ≤ gain N t := by
      by_contra! hc'
      have := h.cost_strictMono (gain_pos N h.t_pos).le hc'
      rw [hly, h.curve_t] at this
      linarith
    have hg2 := h.gain_curve_le hl hlt
    -- the cost over `λ` decreases
    have hE : l * ∑ j, p j * t j ≤ (∑ j, p j * x j) * gain N t := by
      rw [← hly, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      have e1 := curve_mul h.beta_pos hl.le j
      have e2 := stationary h.p_pos h.grad_t j
      set u := curve N (fun j => N.a j / p j) l j
      have hu : 0 < u := curve_pos h.beta_pos hl j
      have ht := h.t_pos j
      have hut : u ≤ t j := by
        rcases hlt.eq_or_lt with e | e
        · simp only [u, e]; exact (congrFun h.curve_t j).le
        · rw [← congrFun h.curve_t j]; exact (curve_lt h.beta_pos hl.le e j).le
      have ha := N.a_pos j
      have hb := h.beta_pos j
      have k1 : l * (t j * (N.a j / p j)) ≤ u * gain N t * (N.a j / p j) := by
        have : u * (gain N t * (N.a j / p j)) - t j * (l * (N.a j / p j)) = u * t j * (t j - u) := by
          rw [← e1, ← e2]; ring
        have : 0 ≤ u * t j * (t j - u) := mul_nonneg (by positivity) (by linarith)
        linarith
      have k2 : l * t j ≤ u * gain N t := by
        rw [← mul_assoc] at k1
        exact le_of_mul_le_mul_right k1 hb
      calc l * (p j * t j) = p j * (l * t j) := by ring
        _ ≤ p j * (u * gain N t) := mul_le_mul_of_nonneg_left k2 (h.p_pos j).le
        _ = p j * u * gain N t := by ring
    exact (mul_le_mul_of_nonneg_right (hg.trans hg2) h.cost_pos.le).trans hE

/-- The bound above the cost of the smaller point: the tangent at the larger point. -/
theorem gain_le_tangent (h : PricePair N p t b) {x : Fin N.L → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hc : ∑ j, p j * t j ≤ ∑ j, p j * x j) :
    gain N x ≤ gain N b + ∑ j, p j * x j - ∑ j, p j * b j := by
  obtain ⟨l, hl, hly⟩ := exists_curve_cost (N := N) h.beta_pos h.p_pos (h.cost_pos.trans_le hc)
  have hg := gain_le_curve h.beta_pos h.beta_mul hl hx hly.symm
  have hlt : gain N t ≤ l := by
    by_contra! hc'
    have := h.cost_strictMono hl.le hc'
    rw [hly, h.curve_t] at this
    linarith
  -- the difference of gain and cost along the curve
  let D : ℝ → ℝ := fun l => gain N (curve N (fun j => N.a j / p j) l) -
    ∑ j, p j * curve N (fun j => N.a j / p j) l j
  have hD : ∀ l, 0 < l → HasDerivAt D (slope N (curve N (fun j => N.a j / p j) l) *
      (gain N (curve N (fun j => N.a j / p j) l) / l - 1)) l := by
    intro l hl
    have h1 := hasDerivAt_gain (hasDerivAt_curve h.beta_pos hl.le) (curve_pos h.beta_pos hl)
    have h2 : HasDerivAt (fun l => ∑ j, p j * curve N (fun j => N.a j / p j) l j)
        (∑ j, p j * (N.a j / p j / (2 * curve N (fun j => N.a j / p j) l j + N.a j))) l :=
      HasDerivAt.fun_sum fun j _ => (hasDerivAt_curve h.beta_pos hl.le j).const_mul (p j)
    refine (h1.sub h2).congr_deriv ?_
    have e1 : ∑ j, p j * (N.a j / p j / (2 * curve N (fun j => N.a j / p j) l j + N.a j)) =
        slope N (curve N (fun j => N.a j / p j) l) :=
      Finset.sum_congr rfl fun j _ => by rw [← mul_div_assoc, h.beta_mul]
    have e2 : ∑ j, N.a j * (N.a j / p j / (2 * curve N (fun j => N.a j / p j) l j + N.a j)) /
        (curve N (fun j => N.a j / p j) l j * (curve N (fun j => N.a j / p j) l j + N.a j)) =
        slope N (curve N (fun j => N.a j / p j) l) / l := by
      rw [slope, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [curve_mul h.beta_pos hl.le]
      have := h.p_pos j
      have := N.a_pos j
      have := curve_pos h.beta_pos hl j
      field_simp
    rw [e1, e2]
    ring
  have hslope : ∀ l, 0 < l → 0 ≤ slope N (curve N (fun j => N.a j / p j) l) := fun l hl =>
    Finset.sum_nonneg fun j _ => div_nonneg (N.a_pos j).le
      (by have := curve_pos h.beta_pos hl j; have := N.a_pos j; linarith)
  have hmax : D l ≤ D (gain N b) := by
    rcases le_total l (gain N b) with hb | hb
    · refine monotoneOn_of_deriv_nonneg (convex_Icc (gain N t) (gain N b))
        (fun r hr => (hD r ((gain_pos N h.t_pos).trans_le hr.1)).continuousAt.continuousWithinAt)
        (fun r hr => ?_) (fun r hr => ?_) ⟨hlt, hb⟩ ⟨h.lt.le, le_refl _⟩ hb
      · rw [interior_Icc] at hr
        exact (hD r ((gain_pos N h.t_pos).trans hr.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hr
        have hr0 := (gain_pos N h.t_pos).trans hr.1
        rw [(hD r hr0).deriv]
        refine mul_nonneg (hslope r hr0) (sub_nonneg.2 ?_)
        rw [le_div_iff₀ hr0, one_mul]
        exact h.le_gain_curve hr.1.le hr.2.le
    · refine antitoneOn_of_deriv_nonpos (convex_Icc (gain N b) l)
        (fun r hr => (hD r ((gain_pos N h.b_pos).trans_le hr.1)).continuousAt.continuousWithinAt)
        (fun r hr => ?_) (fun r hr => ?_) ⟨le_refl _, hb⟩ ⟨hb, le_refl _⟩ hb
      · rw [interior_Icc] at hr
        exact (hD r ((gain_pos N h.b_pos).trans hr.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hr
        have hr0 := (gain_pos N h.b_pos).trans hr.1
        rw [(hD r hr0).deriv]
        refine mul_nonpos_of_nonneg_of_nonpos (hslope r hr0) (sub_nonpos.2 ?_)
        rw [div_le_iff₀ hr0, one_mul]
        exact h.gain_curve_le' hr.1.le
  simp only [D, h.curve_b, hly] at hmax
  linarith

/-- The strict comparison of the slopes of the two chords, used for the tests at the families `E_q`. -/
lemma chord_lt (h : PricePair N p t b) :
    gain N t * ∑ j, p j * b j < gain N b * ∑ j, p j * t j := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_lt_sum_of_nonempty nonempty_layers fun j _ => ?_
  have e1 := h.grad_t j
  have e2 := h.grad_b j
  have h1 := h.lt_coord j
  have h2 := h.t_pos j
  have h3 := h.b_pos j
  have h4 := h.p_pos j
  have h5 := N.a_pos j
  have : (gain N b * (p j * t j) - gain N t * (p j * b j)) * N.a j =
      p j ^ 2 * (t j * b j * (b j - t j)) := by
    linear_combination (-(p j * t j)) * e2 + (p j * b j) * e1
  have h6 : 0 < p j ^ 2 * (t j * b j * (b j - t j)) := by
    have := sub_pos.2 h1; positivity
  rw [← this] at h6
  linarith [(mul_pos_iff_of_pos_right h5).1 h6]

end PricePair

end ExactDropoutLossBarriersBetweenArbitraryDeep
