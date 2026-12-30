/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Allocation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The gain along the curves of equal gradient direction

For positive numbers `β j` the curve `λ ↦ u(λ)` is given by `u_j (u_j + a_j) = λ β_j`. The logarithm of
`f(u(λ)) / λ` first increases and then decreases. This is the scalar optimization of Section 5 of the
written proof, and it gives the bounds of Section 6 on the gain by the prices.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set Filter Topology

/-! ### A function whose logarithmic slope decreases -/

/-- The slope of `ψ` in `log z` is `S z - 1` with `S` strictly decreasing. -/
structure Unimodal (I : Set ℝ) (ψ S : ℝ → ℝ) : Prop where
  convex : Convex ℝ I
  pos : ∀ z ∈ I, 0 < z
  cont : ContinuousOn ψ I
  deriv : ∀ z ∈ interior I, HasDerivAt ψ ((S z - 1) / z) z
  anti : StrictAntiOn S I

namespace Unimodal

variable {I : Set ℝ} {ψ S : ℝ → ℝ}

lemma lt_of_one_le (h : Unimodal I ψ S) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y)
    (hS : 1 ≤ S y) : ψ x < ψ y := by
  have hsub : Icc x y ⊆ I := h.convex.ordConnected.out hx hy
  refine strictMonoOn_of_deriv_pos (convex_Icc x y) (h.cont.mono hsub) (fun z hz => ?_)
    (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy
  have hz' := interior_mono hsub hz
  rw [interior_Icc] at hz
  have hzI := hsub (Ioo_subset_Icc_self hz)
  rw [(h.deriv z hz').deriv]
  exact div_pos (by linarith [h.anti hzI hy hz.2]) (h.pos z hzI)

lemma lt_of_le_one (h : Unimodal I ψ S) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y)
    (hS : S x ≤ 1) : ψ y < ψ x := by
  have hsub : Icc x y ⊆ I := h.convex.ordConnected.out hx hy
  refine strictAntiOn_of_deriv_neg (convex_Icc x y) (h.cont.mono hsub) (fun z hz => ?_)
    (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy
  have hz' := interior_mono hsub hz
  rw [interior_Icc] at hz
  have hzI := hsub (Ioo_subset_Icc_self hz)
  rw [(h.deriv z hz').deriv]
  exact div_neg_of_neg_of_pos (by linarith [h.anti hx hzI hz.1]) (h.pos z hzI)

lemma lt_of_between (h : Unimodal I ψ S) {x y z : ℝ} (hx : x ∈ I) (hz : z ∈ I) (hxy : x < y)
    (hyz : y < z) {c : ℝ} (h1 : c ≤ ψ x) (h2 : c ≤ ψ z) : c < ψ y := by
  have hy : y ∈ I := h.convex.ordConnected.out hx hz ⟨hxy.le, hyz.le⟩
  rcases le_total 1 (S y) with hS | hS
  · exact h1.trans_lt (h.lt_of_one_le hx hy hxy hS)
  · exact h2.trans_lt (h.lt_of_le_one hy hz hyz hS)

lemma one_lt (h : Unimodal I ψ S) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y)
    (hψ : ψ x ≤ ψ y) : 1 < S x := by
  by_contra! hS
  exact absurd (h.lt_of_le_one hx hy hxy hS) (not_lt.2 hψ)

lemma lt_one (h : Unimodal I ψ S) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y)
    (hψ : ψ y ≤ ψ x) : S y < 1 := by
  by_contra! hS
  exact absurd (h.lt_of_one_le hx hy hxy hS) (not_lt.2 hψ)

end Unimodal

/-! ### The gain along curves -/

variable (N : Network)

lemma gain_nonneg {x : Fin N.L → ℝ} (hx : ∀ j, 0 ≤ x j) : 0 ≤ gain N x :=
  Finset.prod_nonneg fun j _ => div_nonneg (hx j) (add_nonneg (hx j) (N.a_pos j).le)

lemma gain_pos {x : Fin N.L → ℝ} (hx : ∀ j, 0 < x j) : 0 < gain N x :=
  Finset.prod_pos fun j _ => div_pos (hx j) (add_pos (hx j) (N.a_pos j))

lemma log_gain {x : Fin N.L → ℝ} (hx : ∀ j, 0 < x j) :
    Real.log (gain N x) = ∑ j, (Real.log (x j) - Real.log (x j + N.a j)) := by
  rw [gain, Real.log_prod fun j _ => (div_pos (hx j) (add_pos (hx j) (N.a_pos j))).ne']
  exact Finset.sum_congr rfl fun j _ => Real.log_div (hx j).ne' (add_pos (hx j) (N.a_pos j)).ne'

variable {N}

lemma hasDerivAt_log_gain {x : ℝ → Fin N.L → ℝ} {x' : Fin N.L → ℝ} {s : ℝ}
    (hx : ∀ j, HasDerivAt (fun s => x s j) (x' j) s) (hp : ∀ j, 0 < x s j) :
    HasDerivAt (fun s => Real.log (gain N (x s)))
      (∑ j, N.a j * x' j / (x s j * (x s j + N.a j))) s := by
  have h1 : ∀ᶠ r in 𝓝 s, ∀ j, 0 < x r j :=
    eventually_all.2 fun j => (hx j).continuousAt.eventually_const_lt (hp j)
  have h2 : HasDerivAt (fun s => ∑ j, (Real.log (x s j) - Real.log (x s j + N.a j)))
      (∑ j, N.a j * x' j / (x s j * (x s j + N.a j))) s := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hj := hp j
    have ha := N.a_pos j
    convert ((hx j).log hj.ne').sub (((hx j).add_const (N.a j)).log (add_pos hj ha).ne') using 1
    field_simp
    ring
  exact h2.congr_of_eventuallyEq (h1.mono fun r hr => log_gain N hr)

lemma hasDerivAt_gain {x : ℝ → Fin N.L → ℝ} {x' : Fin N.L → ℝ} {s : ℝ}
    (hx : ∀ j, HasDerivAt (fun s => x s j) (x' j) s) (hp : ∀ j, 0 < x s j) :
    HasDerivAt (fun s => gain N (x s))
      (gain N (x s) * ∑ j, N.a j * x' j / (x s j * (x s j + N.a j))) s := by
  have h1 : ∀ᶠ r in 𝓝 s, ∀ j, 0 < x r j :=
    eventually_all.2 fun j => (hx j).continuousAt.eventually_const_lt (hp j)
  have h2 := (hasDerivAt_log_gain hx hp).exp
  rw [Real.exp_log (gain_pos N hp)] at h2
  exact h2.congr_of_eventuallyEq (h1.mono fun r hr => (Real.exp_log (gain_pos N hr)).symm)

lemma continuousOn_gain {X : Type*} [TopologicalSpace X] {T : Set X} {x : X → Fin N.L → ℝ}
    (hx : ∀ j, ContinuousOn (fun s => x s j) T) (hp : ∀ s ∈ T, ∀ j, 0 ≤ x s j) :
    ContinuousOn (fun s => gain N (x s)) T :=
  continuousOn_finsetProd _ fun j _ => (hx j).div ((hx j).add continuousOn_const)
    fun s hs => (add_pos_of_nonneg_of_pos (hp s hs j) (N.a_pos j)).ne'

/-! ### The curves `u(λ)` -/

/-- The nonnegative solution of `x (x + a) = c`. -/
noncomputable def root (a c : ℝ) : ℝ := (-a + √(a ^ 2 + 4 * c)) / 2

lemma root_mul {a c : ℝ} (hc : 0 ≤ c) : root a c * (root a c + a) = c := by
  have := Real.sq_sqrt (show 0 ≤ a ^ 2 + 4 * c by positivity)
  unfold root
  linear_combination this / 4

lemma root_lt {a c c' : ℝ} (hc : 0 ≤ c) (h : c < c') : root a c < root a c' := by
  have := Real.sqrt_lt_sqrt (show 0 ≤ a ^ 2 + 4 * c by positivity)
    (show a ^ 2 + 4 * c < a ^ 2 + 4 * c' by linarith)
  unfold root
  linarith

lemma root_zero {a : ℝ} (ha : 0 < a) : root a 0 = 0 := by
  unfold root
  rw [mul_zero, add_zero, Real.sqrt_sq ha.le]
  ring

lemma root_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : 0 < root a c :=
  root_zero ha ▸ root_lt le_rfl hc

lemma root_nonneg {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) : 0 ≤ root a c := by
  rcases hc.eq_or_lt with h | h
  · rw [← h, root_zero ha]
  · exact (root_pos ha h).le

lemma eq_root {a c x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (h : x * (x + a) = c) : x = root a c := by
  have hc : 0 ≤ c := h ▸ by positivity
  have h1 := root_mul (a := a) hc
  have h2 := root_nonneg ha hc
  have h3 : (x - root a c) * (x + root a c + a) = 0 := by linear_combination h - h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (by positivity))

lemma hasDerivAt_root {a β l : ℝ} (ha : 0 < a) (h : 0 ≤ l * β) :
    HasDerivAt (fun l => root a (l * β)) (β / (2 * root a (l * β) + a)) l := by
  have h1 : 0 < a ^ 2 + 4 * (l * β) := by positivity
  have h2 : HasDerivAt (fun l => a ^ 2 + 4 * (l * β)) (4 * β) l := by
    have := (((hasDerivAt_id l).mul_const β).const_mul 4).const_add (a ^ 2)
    simpa using this
  have h3 := ((h2.sqrt h1.ne').const_add (-a)).div_const 2
  refine h3.congr_deriv ?_
  have h4 : 2 * root a (l * β) + a = √(a ^ 2 + 4 * (l * β)) := by unfold root; ring
  rw [h4]
  have := Real.sqrt_pos.2 h1
  field_simp
  ring

variable (N)

/-- The point `u(λ)` of the curve with the parameters `β`. -/
noncomputable def curve (β : Fin N.L → ℝ) (l : ℝ) (j : Fin N.L) : ℝ := root (N.a j) (l * β j)

/-- The sum `∑ a_j / (2 x_j + a_j)`. -/
noncomputable def slope (x : Fin N.L → ℝ) : ℝ := ∑ j, N.a j / (2 * x j + N.a j)

variable {N}

lemma nonempty_layers : (Finset.univ : Finset (Fin N.L)).Nonempty :=
  ⟨⟨0, by have := N.two_le_L; omega⟩, Finset.mem_univ _⟩

variable {β : Fin N.L → ℝ}

lemma curve_pos (hβ : ∀ j, 0 < β j) {l : ℝ} (hl : 0 < l) (j : Fin N.L) : 0 < curve N β l j :=
  root_pos (N.a_pos j) (mul_pos hl (hβ j))

lemma curve_mul (hβ : ∀ j, 0 < β j) {l : ℝ} (hl : 0 ≤ l) (j : Fin N.L) :
    curve N β l j * (curve N β l j + N.a j) = l * β j := root_mul (mul_nonneg hl (hβ j).le)

lemma curve_lt (hβ : ∀ j, 0 < β j) {l l' : ℝ} (hl : 0 ≤ l) (h : l < l') (j : Fin N.L) :
    curve N β l j < curve N β l' j :=
  root_lt (mul_nonneg hl (hβ j).le) (mul_lt_mul_of_pos_right h (hβ j))

lemma hasDerivAt_curve (hβ : ∀ j, 0 < β j) {l : ℝ} (hl : 0 ≤ l) (j : Fin N.L) :
    HasDerivAt (fun l => curve N β l j) (β j / (2 * curve N β l j + N.a j)) l :=
  hasDerivAt_root (N.a_pos j) (mul_nonneg hl (hβ j).le)

lemma hasDerivAt_log_gain_curve (hβ : ∀ j, 0 < β j) {l : ℝ} (hl : 0 < l) :
    HasDerivAt (fun l => Real.log (gain N (curve N β l))) (slope N (curve N β l) / l) l := by
  convert hasDerivAt_log_gain (hasDerivAt_curve hβ hl.le) (curve_pos hβ hl) using 1
  rw [slope, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [curve_mul hβ hl.le]
  have := hβ j
  have := curve_pos hβ hl j
  have := N.a_pos j
  field_simp

/-- The analysis of the function `V_p` of Section 5 of the written proof, in terms of `λ`. -/
lemma unimodal_curve (hβ : ∀ j, 0 < β j) :
    Unimodal (Ioi 0) (fun l => Real.log (gain N (curve N β l)) - Real.log l)
      (fun l => slope N (curve N β l)) := by
  have hd : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt (fun l => Real.log (gain N (curve N β l)) - Real.log l)
      ((slope N (curve N β z) - 1) / z) z := fun z hz => by
    have := (hasDerivAt_log_gain_curve hβ hz).sub (Real.hasDerivAt_log (ne_of_gt hz))
    convert this using 1
    rw [sub_div, one_div]
  refine ⟨convex_Ioi 0, fun z hz => hz, fun z hz => (hd z hz).continuousAt.continuousWithinAt,
    fun z hz => hd z (interior_subset hz), fun x hx y hy hxy => ?_⟩
  refine Finset.sum_lt_sum_of_nonempty nonempty_layers fun j _ => ?_
  have := curve_lt hβ (le_of_lt hx) hxy j
  have := curve_pos hβ hx j
  exact div_lt_div_of_pos_left (N.a_pos j) (by linarith [N.a_pos j]) (by linarith)

/-! ### Two or three columns with equal gradients -/

/-- The points with `∇f = p` on the curve of `β j = a j / p j`: they are the zeros of `log (f / λ)`. -/
lemma curve_eq_of_stationary {x : Fin N.L → ℝ} (hx : ∀ j, 0 < x j)
    (h : ∀ j, x j * (x j + N.a j) = gain N x * β j) : curve N β (gain N x) = x := by
  funext j
  exact (eq_root (N.a_pos j) (hx j).le (h j)).symm

lemma slope_of_two {x y : Fin N.L → ℝ} (hβ : ∀ j, 0 < β j) (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j)
    (h1 : ∀ j, x j * (x j + N.a j) = gain N x * β j) (h2 : ∀ j, y j * (y j + N.a j) = gain N y * β j)
    (h : gain N x < gain N y) : 1 < slope N x ∧ slope N y < 1 := by
  have u := unimodal_curve (N := N) hβ
  have hz : ∀ {x : Fin N.L → ℝ}, (∀ j, 0 < x j) → (∀ j, x j * (x j + N.a j) = gain N x * β j) →
      Real.log (gain N (curve N β (gain N x))) - Real.log (gain N x) = 0 := by
    intro x hx h
    rw [curve_eq_of_stationary hx h, sub_self]
  have e := (hz hx h1).trans (hz hy h2).symm
  have k1 := u.one_lt (gain_pos N hx) (gain_pos N hy) h e.le
  have k2 := u.lt_one (gain_pos N hx) (gain_pos N hy) h e.ge
  simp only [curve_eq_of_stationary hx h1] at k1
  simp only [curve_eq_of_stationary hy h2] at k2
  exact ⟨k1, k2⟩

/-- The second derivative test for two equal columns, in the direction of the optimizer. -/
lemma exists_split_increase {t : Fin N.L → ℝ} (ht : ∀ j, 0 < t j) (h : 1 < slope N t) :
    ∃ v : Fin N.L → ℝ, ∃ δ > 0, ∀ s ∈ Ioc (0 : ℝ) δ, (∀ j, 0 < t j + s * v j ∧ 0 < t j - s * v j) ∧
      2 * gain N t < gain N (fun j => t j + s * v j) + gain N (fun j => t j - s * v j) := by
  let v : Fin N.L → ℝ := fun j => t j * (t j + N.a j) / (2 * t j + N.a j)
  have hv : ∀ j, 0 < v j := fun j => by have := ht j; have := N.a_pos j; positivity
  -- positivity on a small interval
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ s ∈ Metric.ball (0 : ℝ) ε, ∀ j, 0 < t j + s * v j ∧ 0 < t j - s * v j := by
    refine Metric.eventually_nhds_iff_ball.1 (eventually_all.2 fun j => ?_)
    have c1 : Continuous fun s : ℝ => t j + s * v j := by fun_prop
    have c2 : Continuous fun s : ℝ => t j - s * v j := by fun_prop
    exact (c1.continuousAt.eventually_const_lt (by simpa using ht j)).and
      (c2.continuousAt.eventually_const_lt (by simpa using ht j))
  let g : ℝ → ℝ := fun s => gain N (fun j => t j + s * v j)
  let g' : ℝ → ℝ := fun s => g s * ∑ j, N.a j * v j / ((t j + s * v j) * (t j + s * v j + N.a j))
  have hg : ∀ s ∈ Metric.ball (0 : ℝ) ε, HasDerivAt g (g' s) s := by
    intro s hs
    refine hasDerivAt_gain (x := fun s j => t j + s * v j) (x' := v) (fun j => ?_) fun j => (hball s hs j).1
    simpa using ((hasDerivAt_id s).mul_const (v j)).const_add (t j)
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball_self hε
  -- the derivative of the derivative at zero
  have hS : ∑ j, N.a j * v j / (t j * (t j + N.a j)) = slope N t := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have := ht j; have := N.a_pos j
    simp only [v]
    field_simp
  have hS' : ∑ j, -(N.a j * v j * (v j * (2 * t j + N.a j))) / (t j * (t j + N.a j)) ^ 2 = -slope N t := by
    rw [slope, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := ht j; have := N.a_pos j
    simp only [v]
    field_simp
  have hg2 : HasDerivAt g' (gain N t * (slope N t * (slope N t - 1))) 0 := by
    have e1 : HasDerivAt (fun s => ∑ j, N.a j * v j / ((t j + s * v j) * (t j + s * v j + N.a j)))
        (∑ j, -(N.a j * v j * (v j * (2 * t j + N.a j))) / (t j * (t j + N.a j)) ^ 2) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have l1 : HasDerivAt (fun s : ℝ => t j + s * v j) (v j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (t j)
      have l2 := (hasDerivAt_const (0 : ℝ) (N.a j * v j)).div (l1.mul (l1.add_const (N.a j)))
        (by have := ht j; have := N.a_pos j; simp; constructor <;> positivity)
      convert l2 using 1
      simp
      ring
    have := (hg 0 h0).mul e1
    rw [hS'] at this
    convert this using 1
    simp only [g', g, zero_mul, add_zero, hS]
    ring
  have hpos : 0 < gain N t * (slope N t * (slope N t - 1)) :=
    mul_pos (gain_pos N ht) (mul_pos (by linarith) (by linarith))
  -- the derivative is strictly larger on the right of zero than on the left
  have key : ∀ᶠ s in 𝓝[>] (0 : ℝ), g' (-s) < g' s := by
    have l1 := hg2.tendsto_slope_zero_right
    have l2 := hg2.tendsto_slope_zero_left
    have m1 := l1.eventually (lt_mem_nhds hpos)
    have m2 := l2.eventually (lt_mem_nhds hpos)
    have m3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (-s)⁻¹ • (g' (0 + -s) - g' 0) := by
      have : Tendsto (fun s : ℝ => -s) (𝓝[>] 0) (𝓝[<] 0) := by
        have := tendsto_neg_nhdsGT (a := (0 : ℝ))
        simpa using this
      exact this.eventually m2
    filter_upwards [m1, m3, self_mem_nhdsWithin] with s h1 h2 hs
    have hs : 0 < s := hs
    rw [zero_add, smul_eq_mul] at h1 h2
    have h3 : 0 < g' s - g' 0 := (mul_pos_iff_of_pos_left (inv_pos.2 hs)).1 h1
    have h4 : g' (-s) - g' 0 < 0 := by
      by_contra! hc
      have : (-s)⁻¹ ≤ 0 := inv_nonpos.2 (by linarith)
      linarith [mul_nonpos_of_nonpos_of_nonneg this hc]
    linarith
  obtain ⟨η, hη, hη'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 key
  have hη : 0 < η := hη
  refine ⟨v, min η (ε / 2), lt_min hη (by linarith), fun s hs => ?_⟩
  have hs' : ∀ r ∈ Icc 0 s, r ∈ Metric.ball (0 : ℝ) ε ∧ -r ∈ Metric.ball (0 : ℝ) ε := by
    intro r hr
    have : r < ε := by linarith [hr.2, hs.2, min_le_right η (ε / 2)]
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hr.1]
    exact ⟨this, this⟩
  refine ⟨hball s (hs' s ⟨hs.1.le, le_refl _⟩).1, ?_⟩
  have hd : ∀ r ∈ Icc 0 s, HasDerivAt (fun r => g r + g (-r)) (g' r - g' (-r)) r := by
    intro r hr
    have := (hg r (hs' r hr).1).add ((hg (-r) (hs' r hr).2).comp r (hasDerivAt_neg r))
    exact this.congr_deriv (by ring)
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 s)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt) (fun r hr => by
      rw [interior_Icc] at hr
      rw [(hd r (Ioo_subset_Icc_self hr)).deriv, sub_pos]
      exact hη' ⟨hr.1, hr.2.le.trans (hs.2.trans (min_le_left _ _))⟩)
    (left_mem_Icc.2 hs.1.le) (right_mem_Icc.2 hs.1.le) hs.1
  have e1 : g 0 = gain N t := by simp [g]
  have e2 : g (-s) = gain N (fun j => t j - s * v j) := by simp only [g]; congr 1; funext j; ring
  simp only [neg_zero, e1, e2] at hmono
  linarith

end ExactDropoutLossBarriersBetweenArbitraryDeep
