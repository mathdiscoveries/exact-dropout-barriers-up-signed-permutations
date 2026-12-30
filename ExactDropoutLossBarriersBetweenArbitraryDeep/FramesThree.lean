/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.FramesLarge
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Topology.Connected.Clopen

/-!
# Isotropic frames in dimension three, and in every dimension

In dimension three the isotropic lines of a form with two positive eigenvalues and a negative one are
a closed curve. Each frame extends to a continuous family of frames over the lines near its first
line, so all frames over the curve are linked. This proves the base case, and with it the first
connectivity lemma of Section 2 of the written proof in every dimension.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Module Filter Topology
open scoped InnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

/-- An orthonormal basis that diagonalizes a symmetric form. -/
lemma exists_diagonalizing_basis {n : ℕ} (hs : ∀ x y, B x y = B y x) (hn : finrank ℝ E = n) :
    ∃ (e : OrthonormalBasis (Fin n) ℝ E) (m : Fin n → ℝ), ∀ i j, B (e i) (e j) = if i = j then m i else 0 := by
  let f := stdOrthonormalBasis ℝ E
  let T : E →ₗ[ℝ] E := ∑ i, (B.flip (f i)).smulRight (f i)
  have hT : ∀ x y, ⟪T x, y⟫_ℝ = B x y := by
    intro x y
    conv_rhs => rw [← f.sum_repr y]
    simp [T, LinearMap.sum_apply, sum_inner, inner_smul_left, f.repr_apply_apply, mul_comm]
  have hS : T.IsSymmetric := by
    intro x y
    rw [hT, real_inner_comm, hT, hs]
  refine ⟨hS.eigenvectorBasis hn, hS.eigenvalues hn, fun i j => ?_⟩
  rw [← hT, hS.apply_eigenvectorBasis]
  simp only [RCLike.ofReal_real_eq_id, id, inner_smul_left, conj_trivial,
    orthonormal_iff_ite.1 (hS.eigenvectorBasis hn).orthonormal]
  split_ifs <;> simp

/-! ### The local continuation of a frame -/

/-- The projection of `c` to the complement of the unit vector `v`. -/
noncomputable def projOff (c v : E) : E := c - ⟪v, c⟫_ℝ • v

variable (B) in
/-- The small root of the quadratic equation for the coefficient of the second vector. -/
noncomputable def smallRoot (w w' : E) : ℝ :=
  -B w w / (B w w' + √(B w w' ^ 2 - B w w * B w' w'))

variable (B) in
/-- The unnormalized second vector of the continued frame. -/
noncomputable def contSecond (c1 c2 v : E) : E :=
  projOff c1 v + smallRoot B (projOff c1 v) (projOff c2 v) • projOff c2 v

variable (B) in
/-- The unnormalized third vector of the continued frame. -/
noncomputable def contThird (c1 c2 v : E) : E :=
  projOff c2 v - (‖contSecond B c1 c2 v‖⁻¹ * ‖contSecond B c1 c2 v‖⁻¹ *
    ⟪contSecond B c1 c2 v, projOff c2 v⟫_ℝ) • contSecond B c1 c2 v

variable (B) in
/-- The continued frame over the vector `v`. -/
noncomputable def contFrame (c1 c2 v : E) : Fin 3 → E :=
  Fin.cons v (Fin.cons (‖contSecond B c1 c2 v‖⁻¹ • contSecond B c1 c2 v)
    fun _ => ‖contThird B c1 c2 v‖⁻¹ • contThird B c1 c2 v)

variable (B) in
/-- The open conditions under which the continued frame is a frame. -/
def ContGood (c1 c2 v : E) : Prop :=
  0 < B (projOff c1 v) (projOff c2 v) ^ 2 -
      B (projOff c1 v) (projOff c1 v) * B (projOff c2 v) (projOff c2 v) ∧
    B (projOff c1 v) (projOff c2 v) + √(B (projOff c1 v) (projOff c2 v) ^ 2 -
      B (projOff c1 v) (projOff c1 v) * B (projOff c2 v) (projOff c2 v)) ≠ 0 ∧
    contSecond B c1 c2 v ≠ 0 ∧ contThird B c1 c2 v ≠ 0

omit [FiniteDimensional ℝ E] in
lemma continuous_projOff (c : E) : Continuous (projOff c) := by
  unfold projOff
  fun_prop

lemma continuousAt_contSecond (c1 c2 : E) {v : E}
    (h : B (projOff c1 v) (projOff c2 v) + √(B (projOff c1 v) (projOff c2 v) ^ 2 -
      B (projOff c1 v) (projOff c1 v) * B (projOff c2 v) (projOff c2 v)) ≠ 0) :
    ContinuousAt (contSecond B c1 c2) v := by
  have g1 := continuous_projOff c1
  have g2 := continuous_projOff c2
  have a := continuous_form (B := B) g1 g1
  have b := continuous_form (B := B) g1 g2
  have d := continuous_form (B := B) g2 g2
  have r : ContinuousAt (fun v => smallRoot B (projOff c1 v) (projOff c2 v)) v :=
    a.neg.continuousAt.div
      (b.add (Real.continuous_sqrt.comp ((b.pow 2).sub (a.mul d)))).continuousAt h
  exact g1.continuousAt.add (r.smul g2.continuousAt)

omit [FiniteDimensional ℝ E] in
lemma continuousAt_contThird (c1 c2 : E) {v : E} (h : ContinuousAt (contSecond B c1 c2) v)
    (h0 : contSecond B c1 c2 v ≠ 0) : ContinuousAt (contThird B c1 c2) v := by
  have g2 := (continuous_projOff c2).continuousAt (x := v)
  have i := h.norm.inv₀ (norm_ne_zero_iff.2 h0)
  exact g2.sub (((i.mul i).mul (h.inner g2)).smul h)

lemma ContGood.continuousAt {c1 c2 v : E} (h : ContGood B c1 c2 v) :
    ContinuousAt (contFrame B c1 c2) v := by
  obtain ⟨-, h2, h3, h4⟩ := h
  have k2 := continuousAt_contSecond c1 c2 h2
  have k3 := continuousAt_contThird c1 c2 k2 h3
  refine continuousAt_pi.2 fun i => ?_
  fin_cases i
  · exact continuousAt_id
  · exact (k2.norm.inv₀ (norm_ne_zero_iff.2 h3)).smul k2
  · exact (k3.norm.inv₀ (norm_ne_zero_iff.2 h4)).smul k3

omit [FiniteDimensional ℝ E] in
/-- The three vectors form an isotropic frame over an isotropic unit vector. -/
lemma ContGood.isoFrame (hs : ∀ x y, B x y = B y x) (ht : TraceZero 3 B) {c1 c2 v : E}
    (h : ContGood B c1 c2 v) (hv : ‖v‖ = 1) (hBv : B v v = 0) : IsoFrame B (contFrame B c1 c2 v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have p1 : ∀ c, ⟪v, projOff c v⟫_ℝ = 0 := fun c => by
    simp [projOff, inner_sub_right, inner_smul_right, hv]
  set w := projOff c1 v
  set w' := projOff c2 v with hw'
  set s := contSecond B c1 c2 v with hsdef
  have hse : s = w + smallRoot B w w' • w' := rfl
  have q1 : ⟪v, s⟫_ℝ = 0 := by rw [hse, inner_add_right, inner_smul_right, p1, p1]; simp
  have hn3 : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 h3
  have hn4 : ‖contThird B c1 c2 v‖ ≠ 0 := norm_ne_zero_iff.2 h4
  have q2 : ⟪v, contThird B c1 c2 v⟫_ℝ = 0 := by
    rw [contThird, inner_sub_right, inner_smul_right, p1, ← hsdef, q1]; simp
  have q3 : ⟪s, contThird B c1 c2 v⟫_ℝ = 0 := by
    rw [contThird, inner_sub_right, inner_smul_right, ← hsdef, ← hw', real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hB : B s s = 0 := by
    have r2 := Real.sq_sqrt h1.le
    set r := √(B w w' ^ 2 - B w w * B w' w')
    have hx : smallRoot B w w' * (B w w' + r) = -B w w := by
      unfold smallRoot; exact div_mul_cancel₀ _ h2
    rw [hse]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hs w' w]
    set x := smallRoot B w w'
    have : (B w w + x * B w w' + (x * (B w w' + x * B w' w'))) * (B w w' + r) ^ 2 = 0 := by
      have e1 : B w w = -(x * (B w w' + r)) := by linarith
      have e2 : (r - B w w') * (r + B w w') = -(B w w * B w' w') := by linear_combination r2
      have e3 : (B w w' + r) * (r - B w w' - x * B w' w') = 0 := by
        linear_combination e2 - B w' w' * hx
      have e4 : r - B w w' - x * B w' w' = 0 := (mul_eq_zero.1 e3).resolve_left h2
      have e5 : B w w + x * B w w' + (x * (B w w' + x * B w' w')) = 0 := by
        linear_combination hx - x * e4
      rw [e5, zero_mul]
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 h2)
  have ho : Orthonormal ℝ (contFrame B c1 c2 v) := by
    constructor
    · intro i
      fin_cases i
      · exact hv
      · show ‖‖s‖⁻¹ • s‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn3]
      · show ‖‖contThird B c1 c2 v‖⁻¹ • contThird B c1 c2 v‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn4]
    · have k1 : ⟪v, ‖s‖⁻¹ • s⟫_ℝ = 0 := by rw [inner_smul_right, q1, mul_zero]
      have k2 : ⟪v, ‖contThird B c1 c2 v‖⁻¹ • contThird B c1 c2 v⟫_ℝ = 0 := by
        rw [inner_smul_right, q2, mul_zero]
      have k3 : ⟪‖s‖⁻¹ • s, ‖contThird B c1 c2 v‖⁻¹ • contThird B c1 c2 v⟫_ℝ = 0 := by
        rw [inner_smul_right, inner_smul_left, q3]; simp
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact k1
      · exact k2
      · exact (real_inner_comm _ _).trans k1
      · exact absurd rfl hij
      · exact k3
      · exact (real_inner_comm _ _).trans k2
      · exact (real_inner_comm _ _).trans k3
      · exact absurd rfl hij
  have b1 : B (‖s‖⁻¹ • s) (‖s‖⁻¹ • s) = 0 := by
    rw [map_smul, map_smul, LinearMap.smul_apply, hB, smul_zero, smul_zero]
  have hsum := ht _ ho
  rw [Fin.sum_univ_three] at hsum
  have f0 : contFrame B c1 c2 v 0 = v := rfl
  have f1 : contFrame B c1 c2 v 1 = ‖s‖⁻¹ • s := rfl
  rw [f0, f1, hBv, b1, zero_add, zero_add] at hsum
  refine ⟨ho, fun i => ?_⟩
  fin_cases i
  · exact hBv
  · exact b1
  · exact hsum

/-- Near the first vector of a frame, the continued frames exist, and they start at the given one. -/
lemma eventually_contGood {c : Fin 3 → E} (hc : IsoFrame B c) (hg : 0 < B (c 1) (c 2)) :
    contFrame B (c 1) (c 2) (c 0) = c ∧ ∀ᶠ v in 𝓝 (c 0), ContGood B (c 1) (c 2) v := by
  have o01 : ⟪c 0, c 1⟫_ℝ = 0 := hc.orthonormal.2 (by decide)
  have o02 : ⟪c 0, c 2⟫_ℝ = 0 := hc.orthonormal.2 (by decide)
  have o12 : ⟪c 1, c 2⟫_ℝ = 0 := hc.orthonormal.2 (by decide)
  have p1 : projOff (c 1) (c 0) = c 1 := by simp [projOff, o01]
  have p2 : projOff (c 2) (c 0) = c 2 := by simp [projOff, o02]
  have x0 : smallRoot B (c 1) (c 2) = 0 := by simp [smallRoot, hc.iso 1]
  have s1 : contSecond B (c 1) (c 2) (c 0) = c 1 := by simp [contSecond, p1, p2, x0]
  have s2 : contThird B (c 1) (c 2) (c 0) = c 2 := by simp [contThird, s1, p2, o12]
  have n1 : c 1 ≠ 0 := hc.orthonormal.ne_zero 1
  have n2 : c 2 ≠ 0 := hc.orthonormal.ne_zero 2
  have hd : B (c 1) (c 2) + √(B (c 1) (c 2) ^ 2 - B (c 1) (c 1) * B (c 2) (c 2)) ≠ 0 := by
    have := Real.sqrt_nonneg (B (c 1) (c 2) ^ 2 - B (c 1) (c 1) * B (c 2) (c 2))
    exact (by linarith : (0 : ℝ) < _).ne'
  constructor
  · funext i
    fin_cases i
    · rfl
    · show ‖contSecond B (c 1) (c 2) (c 0)‖⁻¹ • contSecond B (c 1) (c 2) (c 0) = c 1
      rw [s1, hc.orthonormal.1 1, inv_one, one_smul]
    · show ‖contThird B (c 1) (c 2) (c 0)‖⁻¹ • contThird B (c 1) (c 2) (c 0) = c 2
      rw [s2, hc.orthonormal.1 2, inv_one, one_smul]
  · have g1 := continuous_projOff (c 1)
    have g2 := continuous_projOff (c 2)
    have a := continuous_form (B := B) g1 g1
    have b := continuous_form (B := B) g1 g2
    have d := continuous_form (B := B) g2 g2
    have k2 : ContinuousAt (contSecond B (c 1) (c 2)) (c 0) :=
      continuousAt_contSecond (c 1) (c 2) (by rw [p1, p2]; exact hd)
    have k3 := continuousAt_contThird (c 1) (c 2) k2 (by rw [s1]; exact n1)
    have c1 : ContinuousAt (fun v => B (projOff (c 1) v) (projOff (c 2) v) ^ 2 -
        B (projOff (c 1) v) (projOff (c 1) v) * B (projOff (c 2) v) (projOff (c 2) v)) (c 0) :=
      ((b.pow 2).sub (a.mul d)).continuousAt
    have c2 : ContinuousAt (fun v => B (projOff (c 1) v) (projOff (c 2) v) +
        √(B (projOff (c 1) v) (projOff (c 2) v) ^ 2 -
        B (projOff (c 1) v) (projOff (c 1) v) * B (projOff (c 2) v) (projOff (c 2) v))) (c 0) :=
      (b.add (Real.continuous_sqrt.comp ((b.pow 2).sub (a.mul d)))).continuousAt
    have e1 := c1.eventually_const_lt (u := 0)
      (by simp only [p1, p2, hc.iso 1, zero_mul, sub_zero]; positivity)
    have e2 := c2.eventually_ne (y := 0) (by simpa only [p1, p2] using hd)
    filter_upwards [e1, e2, k2.eventually_ne (by rw [s1]; exact n1),
      k3.eventually_ne (by rw [s2]; exact n2)] with v h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩

/-! ### The curve of isotropic lines -/

/-- For a nondegenerate form, the value of the form at two vectors of a frame is not zero. -/
lemma form_ne_zero_of_nondegenerate (hs : ∀ x y, B x y = B y x) (hn : finrank ℝ E = 3)
    (hnd : ∀ z, (∀ y, B z y = 0) → z = 0) {c : Fin 3 → E} (hc : IsoFrame B c) : B (c 1) (c 2) ≠ 0 := by
  intro h
  obtain ⟨e, he⟩ := exists_orthonormalBasis_eq hn hc.orthonormal
  have hz : ∀ z, B z (c 0) = 0 → B z (c 1) = 0 → B z (c 2) = 0 → z = 0 := by
    intro z h0 h1 h2
    refine hnd z fun y => ?_
    rw [← e.sum_repr y, he, Fin.sum_univ_three]
    simp [h0, h1, h2]
  have h21 : B (c 2) (c 1) = 0 := by rw [hs, h]
  have h1 := hz (B (c 0) (c 2) • c 1 - B (c 0) (c 1) • c 2)
    (by simp [hs (c 1) (c 0), hs (c 2) (c 0), mul_comm]) (by simp [hc.iso 1, h21])
    (by simp [hc.iso 2, h])
  have h2 := congrArg (fun x => ⟪c 1, x⟫_ℝ) h1
  have h3 := congrArg (fun x => ⟪c 2, x⟫_ℝ) h1
  have o := orthonormal_iff_ite.1 hc.orthonormal
  simp only [inner_sub_right, inner_smul_right, o, inner_zero_right] at h2 h3
  norm_num at h2 h3
  exact hc.orthonormal.ne_zero 1 (hz (c 1) (by rw [hs, h3]) (hc.iso 1) h)

/-- Linked frames over a continuous curve of isotropic unit vectors that carries every isotropic
line. -/
lemma linked_of_curve (hs : ∀ x y, B x y = B y x) (hn : finrank ℝ E = 3)
    (hnd : ∀ z, (∀ y, B z y = 0) → z = 0) (γ : ℝ → E) (hγ : Continuous γ) (h1 : ∀ θ, ‖γ θ‖ = 1)
    (h0 : ∀ θ, B (γ θ) (γ θ) = 0) (hcov : ∀ x, ‖x‖ = 1 → B x x = 0 → ∃ θ, x = γ θ ∨ x = -γ θ)
    {b b' : Fin 3 → E} (hb : IsoFrame B b) (hb' : IsoFrame B b') : FrameLinked B b b' := by
  have ht : TraceZero 3 B := hb.traceZero hn
  let R : ℝ → ℝ → Prop := fun θ θ' => ∀ b b' : Fin 3 → E, IsoFrame B b → IsoFrame B b' →
    Meets b (γ θ) → Meets b' (γ θ') → FrameLinked B b b'
  have hsymm : Std.Symm R := ⟨fun θ θ' h b b' hb hb' hm hm' => (h b' b hb' hb hm' hm).symm⟩
  have htrans : IsTrans ℝ R := ⟨fun θ θ' θ'' h h' b b' hb hb' hm hm' => by
    obtain ⟨c, hc, hc0⟩ := exists_isoFrame_head hn ht (h1 θ') (h0 θ')
    exact (h b c hb hc hm ⟨0, Or.inl hc0⟩).trans (h' c b' hc hb' ⟨0, Or.inl hc0⟩ hm')⟩
  have hloc : ∀ θ, ∀ᶠ θ' in 𝓝 θ, R θ θ' := by
    intro θ
    obtain ⟨c, hc, hc0, hg⟩ : ∃ c : Fin 3 → E, IsoFrame B c ∧ c 0 = γ θ ∧ 0 < B (c 1) (c 2) := by
      obtain ⟨c, hc, hc0⟩ := exists_isoFrame_head hn ht (h1 θ) (h0 θ)
      rcases lt_or_gt_of_ne (form_ne_zero_of_nondegenerate hs hn hnd hc) with h | h
      · refine ⟨signFrame (Fin.cons 1 (Fin.cons 1 fun _ => -1)) (c ∘ (1 : Equiv.Perm (Fin 3))),
          hc.signFrame _ _, by simp [signFrame, hc0], ?_⟩
        have e3 : signFrame (Fin.cons 1 (Fin.cons 1 fun _ => -1)) (c ∘ (1 : Equiv.Perm (Fin 3))) 1 = c 1 := by
          show (((1 : ℤˣ) : ℤ) : ℝ) • c 1 = c 1
          simp
        have e4 : signFrame (Fin.cons 1 (Fin.cons 1 fun _ => -1)) (c ∘ (1 : Equiv.Perm (Fin 3))) 2 = -c 2 := by
          show (((-1 : ℤˣ) : ℤ) : ℝ) • c 2 = -c 2
          simp
        rw [e3, e4, map_neg]
        linarith
      · exact ⟨c, hc, hc0, h⟩
    obtain ⟨he, hev⟩ := eventually_contGood hc hg
    rw [hc0] at hev
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hγ.continuousAt.eventually hev)
    refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun θ' hθ' b b' hb hb' hm hm' => ?_⟩
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContGood B (c 1) (c 2) (γ (θ + t * (θ' - θ))) := by
      intro t ht
      refine hball _ ?_
      rw [Metric.mem_ball, Real.dist_eq] at hθ' ⊢
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht.2) hθ'
    have hF : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsoFrame B (contFrame B (c 1) (c 2) (γ (θ + t * (θ' - θ)))) := fun t h =>
      (hseg t h).isoFrame hs ht (h1 _) (h0 _)
    have hpath : FrameLinked B c (contFrame B (c 1) (c 2) (γ θ')) := by
      refine .ofJoined (JoinedIn.ofLine
        (f := fun t => contFrame B (c 1) (c 2) (γ (θ + t * (θ' - θ)))) ?_ ?_ ?_ ?_)
      · intro t h
        refine ContinuousAt.continuousWithinAt ?_
        have k : ContinuousAt (fun t : ℝ => γ (θ + t * (θ' - θ))) t := by
          have : Continuous fun t : ℝ => γ (θ + t * (θ' - θ)) := hγ.comp (by fun_prop)
          exact this.continuousAt
        exact ContinuousAt.comp (f := fun t : ℝ => γ (θ + t * (θ' - θ)))
          (g := contFrame B (c 1) (c 2)) (hseg t h).continuousAt k
      · simp only [zero_mul, add_zero, ← hc0]
        exact he
      · simp
      · rintro _ ⟨t, h, rfl⟩
        exact hF t h
    have hlast : IsoFrame B (contFrame B (c 1) (c 2) (γ θ')) := by
      have := hF 1 ⟨zero_le_one, le_refl _⟩
      simpa using this
    exact (linked_of_meets allLinked_two hs hn hb hc hm ⟨0, Or.inl hc0⟩).trans
      (hpath.trans (linked_of_meets allLinked_two hs hn hlast hb' ⟨0, Or.inl rfl⟩ hm'))
  obtain ⟨θ, hθ⟩ := hcov _ (hb.orthonormal.1 0) (hb.iso 0)
  obtain ⟨θ', hθ'⟩ := hcov _ (hb'.orthonormal.1 0) (hb'.iso 0)
  exact PreconnectedSpace.induction₂ R hloc htrans θ θ' b b' hb hb' ⟨0, hθ⟩ ⟨0, hθ'⟩

lemma exists_cos_sin_eq {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ∃ θ, Real.cos θ = a ∧ Real.sin θ = b := by
  have h1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have h2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have h3 : √(1 - a ^ 2) = |b| := by rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
  rcases le_total 0 b with hb | hb
  · exact ⟨Real.arccos a, Real.cos_arccos h1 h2, by rw [Real.sin_arccos, h3, abs_of_nonneg hb]⟩
  · exact ⟨-Real.arccos a, by rw [Real.cos_neg, Real.cos_arccos h1 h2],
      by rw [Real.sin_neg, Real.sin_arccos, h3, abs_of_nonpos hb, neg_neg]⟩

omit [FiniteDimensional ℝ E] in
lemma form_three (e : OrthonormalBasis (Fin 3) ℝ E) (m : Fin 3 → ℝ)
    (he : ∀ i j, B (e i) (e j) = if i = j then m i else 0) (x y : E) :
    B x y = e.repr x 0 * e.repr y 0 * m 0 + e.repr x 1 * e.repr y 1 * m 1 +
      e.repr x 2 * e.repr y 2 * m 2 := by
  conv_lhs => rw [← e.sum_repr x, ← e.sum_repr y]
  simp only [Fin.sum_univ_three, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, he]
  simp
  ring

/-- The case of two positive eigenvalues and a negative one. -/
lemma linked_three_generic (hs : ∀ x y, B x y = B y x) (hn : finrank ℝ E = 3)
    (e : OrthonormalBasis (Fin 3) ℝ E) (m : Fin 3 → ℝ)
    (he : ∀ i j, B (e i) (e j) = if i = j then m i else 0) (h0 : 0 < m 0) (h1 : 0 < m 1)
    (h2 : m 2 = -(m 0 + m 1)) {b b' : Fin 3 → E} (hb : IsoFrame B b) (hb' : IsoFrame B b') :
    FrameLinked B b b' := by
  have hσ : 0 < m 0 + m 1 := by linarith
  have q0 := Real.sq_sqrt h0.le
  have q1 := Real.sq_sqrt h1.le
  have q2 := Real.sq_sqrt hσ.le
  have r0 := Real.sqrt_pos.2 h0
  have r1 := Real.sqrt_pos.2 h1
  have r2 := Real.sqrt_pos.2 hσ
  have hform := form_three e m he
  let z : ℝ → E := fun θ => (Real.cos θ / √(m 0)) • e 0 + (Real.sin θ / √(m 1)) • e 1 +
    (1 / √(m 0 + m 1)) • e 2
  have z0 : ∀ θ, e.repr (z θ) 0 = Real.cos θ / √(m 0) := fun θ => by simp [z]
  have z1 : ∀ θ, e.repr (z θ) 1 = Real.sin θ / √(m 1) := fun θ => by simp [z]
  have z2 : ∀ θ, e.repr (z θ) 2 = 1 / √(m 0 + m 1) := fun θ => by simp [z]
  have hz : ∀ θ, z θ ≠ 0 := by
    intro θ h
    have := z2 θ
    rw [h, map_zero] at this
    exact (div_pos one_pos r2).ne this
  have hzB : ∀ θ, B (z θ) (z θ) = 0 := by
    intro θ
    rw [hform, z0, z1, z2, h2]
    have := Real.sin_sq_add_cos_sq θ
    have k0 : m 0 / √(m 0) ^ 2 = 1 := by rw [q0]; exact div_self h0.ne'
    have k1 : m 1 / √(m 1) ^ 2 = 1 := by rw [q1]; exact div_self h1.ne'
    have k2 : (m 0 + m 1) / √(m 0 + m 1) ^ 2 = 1 := by rw [q2]; exact div_self hσ.ne'
    linear_combination Real.cos θ ^ 2 * k0 + Real.sin θ ^ 2 * k1 - k2 + this
  have hzc : Continuous z := by
    simp only [z]
    fun_prop
  refine linked_of_curve hs hn ?_ (fun θ => ‖z θ‖⁻¹ • z θ)
    ((hzc.norm.inv₀ fun θ => norm_ne_zero_iff.2 (hz θ)).smul hzc) ?_ ?_ ?_ hb hb'
  · intro x hx
    have k0 := hx (e 0)
    have k1 := hx (e 1)
    have k2 := hx (e 2)
    rw [hform] at k0 k1 k2
    simp only [e.repr_self, PiLp.single_apply] at k0 k1 k2
    simp [h0.ne', h1.ne'] at k0 k1 k2
    rw [← e.sum_repr x, Fin.sum_univ_three, k0, k1, k2.resolve_right (by rw [h2]; linarith)]
    simp
  · intro θ
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hz θ))]
  · intro θ
    rw [map_smul, map_smul, LinearMap.smul_apply, hzB, smul_zero, smul_zero]
  · intro x hx hBx
    rw [hform, h2] at hBx
    set x0 := e.repr x 0
    set x1 := e.repr x 1
    set x2 := e.repr x 2
    have hxe : x = x0 • e 0 + x1 • e 1 + x2 • e 2 := by
      conv_lhs => rw [← e.sum_repr x, Fin.sum_univ_three]
    have hx2 : x2 ≠ 0 := by
      intro h
      rw [h] at hBx
      have k0 : x0 = 0 := by
        by_contra hne
        have := mul_self_pos.2 hne
        nlinarith [mul_pos this h0, mul_nonneg (mul_self_nonneg x1) h1.le]
      have k1 : x1 = 0 := by
        by_contra hne
        have := mul_self_pos.2 hne
        nlinarith [mul_pos this h1, mul_nonneg (mul_self_nonneg x0) h0.le]
      rw [hxe, h, k0, k1] at hx
      simp at hx
    obtain ⟨θ, hc, hsn⟩ := exists_cos_sin_eq (a := √(m 0) * x0 / (√(m 0 + m 1) * x2))
      (b := √(m 1) * x1 / (√(m 0 + m 1) * x2)) (by
        rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
        simp only [mul_pow, q0, q1, q2]
        linarith)
    have hzx : z θ = (√(m 0 + m 1) * x2)⁻¹ • x := by
      rw [hxe]
      simp only [z, hc, hsn, smul_add, smul_smul]
      congr 2
      · congr 1; field_simp
      · field_simp
      · field_simp
    refine ⟨θ, ?_⟩
    have hne : (√(m 0 + m 1) * x2)⁻¹ ≠ 0 := by positivity
    have : ‖z θ‖⁻¹ • z θ = (|(√(m 0 + m 1) * x2)⁻¹|⁻¹ * (√(m 0 + m 1) * x2)⁻¹) • x := by
      rw [hzx, norm_smul, hx, mul_one, smul_smul, Real.norm_eq_abs]
    simp only [this]
    rcases abs_choice (√(m 0 + m 1) * x2)⁻¹ with h | h
    · left; rw [h, inv_mul_cancel₀ hne, one_smul]
    · right; rw [h, inv_neg, neg_mul, inv_mul_cancel₀ hne, neg_one_smul, neg_neg]

/-- The case of the eigenvalues `a`, `0`, `-a`, where two orthogonal isotropic lines meet every
frame up to orthogonality. -/
lemma linked_three_degenerate (hs : ∀ x y, B x y = B y x) (hn : finrank ℝ E = 3)
    (e : OrthonormalBasis (Fin 3) ℝ E) (m : Fin 3 → ℝ)
    (he : ∀ i j, B (e i) (e j) = if i = j then m i else 0) (h0 : 0 < m 0) (h1 : m 1 = 0)
    (h2 : m 2 = -m 0) {b b' : Fin 3 → E} (hb : IsoFrame B b) (hb' : IsoFrame B b') :
    FrameLinked B b b' := by
  have hform := form_three e m he
  have o := orthonormal_iff_ite.1 e.orthonormal
  have q := Real.sq_sqrt (zero_le_two (α := ℝ))
  have q0 : (√2 : ℝ) ≠ 0 := by positivity
  let ξ : E := (√2)⁻¹ • (e 0 + e 2)
  let η : E := (√2)⁻¹ • (e 0 - e 2)
  have nξ : ‖ξ‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← real_inner_self_eq_norm_sq]
    simp only [ξ, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, o, conj_trivial]
    norm_num
    field_simp
    linarith
  have nη : ‖η‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← real_inner_self_eq_norm_sq]
    simp only [η, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, o, conj_trivial]
    norm_num
    field_simp
    linarith
  have hξη : ⟪ξ, η⟫_ℝ = 0 := by
    simp only [ξ, η, inner_smul_left, inner_smul_right, inner_sub_right, inner_add_left, o, conj_trivial]
    norm_num
  have bξ : B ξ ξ = 0 := by
    simp only [ξ, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, he, h2]
    norm_num
  have bη : B η η = 0 := by
    simp only [η, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, he, h2]
    norm_num
  obtain ⟨c, hc, hc0, hc1⟩ := exists_isoFrame_pair hn (hb.traceZero hn) nξ bξ nη bη hξη
  have key : ∀ d : Fin 3 → E, IsoFrame B d → FrameLinked B d c := by
    intro d hd
    have h := hd.iso 0
    rw [hform, h1, h2] at h
    have h' : (e.repr (d 0) 0 - e.repr (d 0) 2) * (e.repr (d 0) 0 + e.repr (d 0) 2) = 0 := by
      have : m 0 * ((e.repr (d 0) 0 - e.repr (d 0) 2) * (e.repr (d 0) 0 + e.repr (d 0) 2)) = 0 := by
        linarith
      exact (mul_eq_zero.1 this).resolve_left h0.ne'
    rw [e.repr_apply_apply, e.repr_apply_apply] at h'
    rcases mul_eq_zero.1 h' with h' | h'
    · refine linked_of_orthogonal allLinked_two hs hn hd hc ⟨0, Or.inl rfl⟩ ⟨1, Or.inl hc1⟩ ?_
      rw [real_inner_comm]
      simp only [η, inner_smul_left, inner_sub_left, h', mul_zero]
    · refine linked_of_orthogonal allLinked_two hs hn hd hc ⟨0, Or.inl rfl⟩ ⟨0, Or.inl hc0⟩ ?_
      rw [real_inner_comm]
      simp only [ξ, inner_smul_left, inner_add_left, h', mul_zero]
  exact (key b hb).trans (key b' hb').symm

lemma allLinked_three : AllLinked.{u} 3 := by
  intro F _ _ _ B hs hn b b' hb hb'
  obtain ⟨e, m, he⟩ := exists_diagonalizing_basis hs hn
  have hsum := hb.traceZero hn e e.orthonormal
  rw [Fin.sum_univ_three] at hsum
  simp only [he, ite_true] at hsum
  -- the case of one positive, one nonnegative and one negative eigenvalue, in this order; a form that is
  -- not zero is brought to it below by a permutation and, if necessary, a change of its sign
  have key : ∀ (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (e : OrthonormalBasis (Fin 3) ℝ F) (m : Fin 3 → ℝ),
      (∀ x y, B x y = B y x) → (∀ i j, B (e i) (e j) = if i = j then m i else 0) → 0 < m 0 →
      0 ≤ m 1 → m 0 + m 1 + m 2 = 0 → IsoFrame B b → IsoFrame B b' → FrameLinked B b b' := by
    intro B e m hs he h0 h1 h hb hb'
    rcases h1.eq_or_lt with h1 | h1
    · exact linked_three_degenerate hs hn e m he h0 h1.symm (by linarith) hb hb'
    · exact linked_three_generic hs hn e m he h0 h1 (by linarith) hb hb'
  by_cases h0 : ∀ i, m i = 0
  · exact linked_of_form_zero hn (form_eq_zero_of_basis e fun i j => by rw [he, h0]; simp) hb hb'
  obtain ⟨i, k, hi, hk⟩ : ∃ i k, 0 < m i ∧ m k < 0 := by
    by_contra! h
    refine h0 fun i => ?_
    by_cases hp : ∃ i, 0 < m i
    · obtain ⟨i, hi⟩ := hp
      have h1 := h i 0 hi
      have h2 := h i 1 hi
      have h3 := h i 2 hi
      fin_cases i <;> simp at hi <;> linarith
    · push Not at hp
      have h1 := hp 0
      have h2 := hp 1
      have h3 := hp 2
      fin_cases i <;> simp <;> linarith
  have hik : i ≠ k := by rintro rfl; linarith
  obtain ⟨σ, hσ0, hσ2⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 2 = k := by
    clear hi hk
    revert i k
    decide
  have hsσ : m (σ 0) + m (σ 1) + m (σ 2) = 0 := by
    rw [← Fin.sum_univ_three (fun i => m (σ i)), Equiv.sum_comp σ m, Fin.sum_univ_three, hsum]
  rcases le_total 0 (m (σ 1)) with h | h
  · refine key B (e.reindex σ.symm) (m ∘ σ) hs (fun i j => ?_) (by simpa [hσ0] using hi) h hsσ hb hb'
    simp [he, σ.injective.eq_iff]
  · let τ : Equiv.Perm (Fin 3) := σ * Equiv.swap 0 2
    have t0 : τ 0 = σ 2 := by simp [τ]
    have t1 : τ 1 = σ 1 := by
      simp only [τ, Equiv.Perm.mul_apply]
      congr 1
    have t2 : τ 2 = σ 0 := by simp [τ]
    refine neg_neg B ▸ FrameLinked.neg (key (-B) (e.reindex τ.symm) (fun i => -m (τ i))
      (fun x y => by simp [hs x y]) (fun i j => ?_) ?_ ?_ ?_ hb.neg hb'.neg)
    · simp only [LinearMap.neg_apply, OrthonormalBasis.reindex_apply, Equiv.symm_symm, he,
        τ.injective.eq_iff]
      split_ifs <;> simp
    · rw [t0, hσ2]; linarith
    · rw [t1]; linarith
    · rw [t0, t1, t2]; linarith

/-- The first connectivity lemma of Section 2 of the written proof. The written proof uses connected
semialgebraic sets, and here the paths are built. -/
theorem allLinked (n : ℕ) : AllLinked.{u} n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => exact allLinked_zero
    | 1, _ => exact allLinked_one
    | 2, _ => exact allLinked_two
    | 3, _ => exact allLinked_three
    | n + 4, ih => exact allLinked_add_four (ih (n + 3) (by omega))

end ExactDropoutLossBarriersBetweenArbitraryDeep
