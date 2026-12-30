/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Frames
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Isotropic frames in dimension at least four

For a symmetric form of trace zero in dimension at least four, any two isotropic lines are the ends of a
chain of at most four isotropic lines in which neighbours are orthogonal. With induction on
the dimension this proves the first connectivity lemma of Section 2 of the written proof from its case of
dimension three. No path of isotropic lines is needed here.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Module
open scoped InnerProductSpace

universe u

/-- The positive root `ρ` of `ν ρ² + 2 m ρ - s`. -/
noncomputable def posRoot (s m ν : ℝ) : ℝ := (-m + √(m ^ 2 + ν * s)) / ν

lemma posRoot_spec {s m ν : ℝ} (hν : 0 < ν) (hs : ν ≤ s) :
    ν * posRoot s m ν ^ 2 + 2 * m * posRoot s m ν = s := by
  have h : 0 ≤ m ^ 2 + ν * s := by have := hν.trans_le hs; positivity
  have h1 := Real.sq_sqrt h
  unfold posRoot
  field_simp
  linear_combination h1

lemma posRoot_pos {s m ν : ℝ} (hν : 0 < ν) (hs : ν ≤ s) : 0 < posRoot s m ν := by
  have h0 : 0 < ν * s := mul_pos hν (hν.trans_le hs)
  refine div_pos ?_ hν
  have : |m| < √(m ^ 2 + ν * s) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [le_abs_self m]

lemma posRoot_mul {s m ν : ℝ} (hν : 0 < ν) (hs : ν ≤ s) :
    1 ≤ posRoot s m ν * posRoot s (-m) ν := by
  have h : 0 ≤ m ^ 2 + ν * s := by have := hν.trans_le hs; positivity
  have h1 := Real.sq_sqrt h
  have : posRoot s m ν * posRoot s (-m) ν = s / ν := by
    unfold posRoot
    rw [neg_sq]
    field_simp
    linear_combination h1
  rw [this, le_div_iff₀ hν]
  linarith

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

/-- The trace bounds the form at one vector of a complement on which the form is positive. -/
lemma form_le_of_pos (hn : finrank ℝ E = n + 3) (ht : TraceZero (n + 3) B) {u p w : E}
    (hu : ‖u‖ = 1) (hp : ‖p‖ = 1) (hw : ‖w‖ = 1) (hup : ⟪u, p⟫_ℝ = 0) (huw : ⟪u, w⟫_ℝ = 0)
    (hpw : ⟪p, w⟫_ℝ = 0) (hB : B u u = 0)
    (hpos : ∀ x, ‖x‖ = 1 → ⟪u, x⟫_ℝ = 0 → ⟪p, x⟫_ℝ = 0 → 0 < B x x) : B w w ≤ -B p p := by
  let v : Fin (n + 3) → E := Fin.cons u (Fin.cons p fun _ => w)
  have hv : Orthonormal ℝ (Set.domRestrict ({0, 1, 2} : Set (Fin (n + 3))) v) := by
    have e2 : (2 : Fin (n + 3)) = Fin.succ (Fin.succ 0) := rfl
    have v0 : v 0 = u := rfl
    have v1 : v 1 = p := rfl
    have v2 : v 2 = w := by rw [e2]; rfl
    constructor
    · rintro ⟨i, rfl | rfl | rfl⟩
      · exact hu
      · exact hp
      · exact (congrArg norm v2).trans hw
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hij' : i ≠ j := fun h => hij (Subtype.ext h)
      show ⟪v i, v j⟫_ℝ = 0
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hij'
        | (simp only [v0, v1, v2]; first | assumption | rwa [real_inner_comm])
  obtain ⟨e, he⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simpa using hn)
  have h0 : e 0 = u := he 0 (by simp)
  have h1 : e 1 = p := he 1 (by simp)
  have h2 : e 2 = w := he 2 (by simp)
  have hs := ht e e.orthonormal
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
  have hr : 0 ≤ ∑ i : Fin n, B (e i.succ.succ.succ) (e i.succ.succ.succ) := by
    refine Finset.sum_nonneg fun i _ => (hpos _ (e.orthonormal.1 _) ?_ ?_).le
    · rw [← h0]; exact e.orthonormal.2 (Fin.succ_ne_zero _).symm
    · rw [← h1]
      refine e.orthonormal.2 fun h => ?_
      exact (Fin.succ_ne_zero _).symm (Fin.succ_injective _ h)
  have e1 : (Fin.succ 0 : Fin (n + 3)) = 1 := rfl
  have e2 : (Fin.succ (Fin.succ 0) : Fin (n + 3)) = 2 := rfl
  rw [e1, e2, h0, h1, h2, hB] at hs
  linarith

omit [FiniteDimensional ℝ E] in
/-- A normalized combination of a vector `p` and a vector `w` on which the form vanishes. -/
lemma isotropic_combination (hs : ∀ x y, B x y = B y x) {p w : E} (hp : ‖p‖ = 1)
    (hpw : ⟪p, w⟫_ℝ = 0) (hpos : 0 < B w w) (hle : B w w ≤ -B p p) :
    ∃ r : ℝ, r ≠ 0 ∧ ‖r • (p + posRoot (-B p p) (B p w) (B w w) • w)‖ = 1 ∧
      B (r • (p + posRoot (-B p p) (B p w) (B w w) • w))
        (r • (p + posRoot (-B p p) (B p w) (B w w) • w)) = 0 := by
  set ρ := posRoot (-B p p) (B p w) (B w w) with hρ
  have hv : p + ρ • w ≠ 0 := by
    intro h
    have : ⟪p, p + ρ • w⟫_ℝ = 0 := by rw [h, inner_zero_right]
    rw [inner_add_right, inner_smul_right, hpw, real_inner_self_eq_norm_sq, hp] at this
    norm_num at this
  have hn : 0 < ‖p + ρ • w‖ := norm_pos_iff.2 hv
  refine ⟨‖p + ρ • w‖⁻¹, (inv_pos.2 hn).ne', ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · have h1 := posRoot_spec (m := B p w) hpos hle
    rw [← hρ] at h1
    have h2 : B (p + ρ • w) (p + ρ • w) = 0 := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hs w p]
      linarith
    rw [map_smul, map_smul, LinearMap.smul_apply, h2, smul_zero, smul_zero]

/-- The chain of orthogonal isotropic lines when the form is positive on the complement of the plane of
the two given lines. -/
lemma linked_of_pos_complement (ih : AllLinked.{u} (n + 3)) (hs : ∀ x y, B x y = B y x)
    (hn : finrank ℝ E = n + 4) {b b' : Fin (n + 4) → E} (hb : IsoFrame B b) (hb' : IsoFrame B b')
    (hne : ∀ c : ℝ, b' 0 ≠ c • b 0)
    (hpos : ∀ x, ‖x‖ = 1 → ⟪b 0, x⟫_ℝ = 0 → ⟪b' 0, x⟫_ℝ = 0 → 0 < B x x) :
    FrameLinked B b b' := by
  have ht : TraceZero (n + 4) B := hb.traceZero hn
  have hu : ‖b 0‖ = 1 := hb.orthonormal.1 0
  have hu' : ‖b' 0‖ = 1 := hb'.orthonormal.1 0
  have hne' : ∀ c : ℝ, b 0 ≠ c • b' 0 := by
    intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      rw [hc, norm_zero] at hu
      exact zero_ne_one hu
    exact hne c⁻¹ (by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul])
  obtain ⟨p, θ, hp, hup, hθ, -, hpm⟩ := exists_rotation_angle hu hu' hne
  obtain ⟨p', θ', hp', hup', hθ', -, hpm'⟩ := exists_rotation_angle hu' hu hne'
  set u := b 0 with hudef
  set u' := b' 0 with hudef'
  -- the complement of the plane
  let W : Submodule ℝ E := (Submodule.span ℝ {u, u'})ᗮ
  have hW : ∀ x : W, ∀ y ∈ Submodule.span ℝ {u, u'}, ⟪y, (x : E)⟫_ℝ = 0 := fun x y hy =>
    (Submodule.mem_orthogonal _ _).1 x.2 y hy
  have hWu : ∀ x : W, ⟪u, (x : E)⟫_ℝ = 0 := fun x => hW x _ (Submodule.subset_span (by simp))
  have hWu' : ∀ x : W, ⟪u', (x : E)⟫_ℝ = 0 := fun x => hW x _ (Submodule.subset_span (by simp))
  have hWp : ∀ x : W, ⟪p, (x : E)⟫_ℝ = 0 := fun x => hW x _ hpm
  have hWp' : ∀ x : W, ⟪p', (x : E)⟫_ℝ = 0 := fun x => hW x _ (by rwa [Set.pair_comm] at hpm')
  have hdim : 1 < finrank ℝ W := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u, u'})
    have h2 : finrank ℝ (Submodule.span ℝ {u, u'}) ≤ 2 := by
      classical
      have := finrank_span_finset_le_card (R := ℝ) ({u, u'} : Finset E)
      rw [Finset.coe_insert, Finset.coe_singleton] at this
      exact this.trans Finset.card_le_two
    have h3 : finrank ℝ W = finrank ℝ (Submodule.span ℝ {u, u'})ᗮ := rfl
    omega
  have hrank : 1 < Module.rank ℝ W := by
    rw [← finrank_eq_rank]
    exact_mod_cast hdim
  have : PreconnectedSpace (Metric.sphere (0 : W) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
  -- the bounds from the trace
  have hle : ∀ x : W, ‖(x : E)‖ = 1 → B x x ≤ -B p p := fun x hx =>
    form_le_of_pos (n := n + 1) hn ht hu hp hx hup (hWu x) (hWp x) (hb.iso 0) fun y hy h1 h2 =>
      hpos y hy h1 (by rw [hθ, inner_add_left, inner_smul_left, inner_smul_left, h1, h2]; simp)
  have hle' : ∀ x : W, ‖(x : E)‖ = 1 → B x x ≤ -B p' p' := fun x hx =>
    form_le_of_pos (n := n + 1) hn ht hu' hp' hx hup' (hWu' x) (hWp' x) (hb'.iso 0) fun y hy h1 h2 =>
      hpos y hy (by rw [hθ', inner_add_left, inner_smul_left, inner_smul_left, h1, h2]; simp) h1
  have hp0 : ∀ x : W, ‖(x : E)‖ = 1 → 0 < B x x := fun x hx => hpos x hx (hWu x) (hWu' x)
  let ρ : W → ℝ := fun x => posRoot (-B p p) (B p x) (B x x)
  let ρ' : W → ℝ := fun x => posRoot (-B p' p') (B p' x) (B x x)
  have hns : ∀ x : Metric.sphere (0 : W) 1, ‖((x : W) : E)‖ = 1 := fun x => by
    have := x.2
    rwa [mem_sphere_zero_iff_norm] at this
  have hc1 : Continuous fun x : Metric.sphere (0 : W) 1 => ((x : W) : E) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hcρ : ∀ q : E, Continuous fun x : Metric.sphere (0 : W) 1 =>
      posRoot (-B q q) (B q (x : W)) (B (x : W) (x : W)) := by
    intro q
    have h1 : Continuous fun x : Metric.sphere (0 : W) 1 => B q (x : W) :=
      continuous_form continuous_const hc1
    have h2 : Continuous fun x : Metric.sphere (0 : W) 1 => B (x : W) (x : W) := continuous_form hc1 hc1
    exact (h1.neg.add (Real.continuous_sqrt.comp ((h1.pow 2).add (h2.mul continuous_const)))).div h2
      fun x => (hp0 _ (hns x)).ne'
  let Φ : Metric.sphere (0 : W) 1 × Metric.sphere (0 : W) 1 → ℝ := fun z =>
    ρ z.1 * ρ' z.2 * ⟪((z.1 : W) : E), ((z.2 : W) : E)⟫_ℝ
  have hΦ : Continuous Φ :=
    (((hcρ p).comp continuous_fst).mul ((hcρ p').comp continuous_snd)).mul
      ((hc1.comp continuous_fst).inner (hc1.comp continuous_snd))
  obtain ⟨w0, hw0⟩ : (Metric.sphere (0 : W) 1).Nonempty := (isConnected_sphere hrank 0 zero_le_one).1
  let w : Metric.sphere (0 : W) 1 := ⟨w0, hw0⟩
  have hinner : ⟪(w0 : E), (w0 : E)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hns w, one_pow]
  have hρn : ρ (-w0) = posRoot (-B p p) (-(B p w0)) (B w0 w0) := by simp [ρ]
  have hρn' : ρ' (-w0) = posRoot (-B p' p') (-(B p' w0)) (B w0 w0) := by simp [ρ']
  have h1 : 1 ≤ ρ w0 * ρ (-w0) := by
    rw [hρn]; exact posRoot_mul (hp0 _ (hns w)) (hle _ (hns w))
  have h1' : 1 ≤ ρ' w0 * ρ' (-w0) := by
    rw [hρn']; exact posRoot_mul (hp0 _ (hns w)) (hle' _ (hns w))
  have g1 : 0 < ρ w0 := posRoot_pos (hp0 _ (hns w)) (hle _ (hns w))
  have g2 : 0 < ρ (-w0) := by rw [hρn]; exact posRoot_pos (hp0 _ (hns w)) (hle _ (hns w))
  have g3 : 0 < ρ' w0 := posRoot_pos (hp0 _ (hns w)) (hle' _ (hns w))
  have g4 : 0 < ρ' (-w0) := by rw [hρn']; exact posRoot_pos (hp0 _ (hns w)) (hle' _ (hns w))
  have hpp := abs_real_inner_le_norm p p'
  rw [hp, hp', one_mul, abs_le] at hpp
  have hval : ∀ x y : Metric.sphere (0 : W) 1, Φ (x, y) = ρ x * ρ' y * ⟪((x : W) : E), ((y : W) : E)⟫_ℝ :=
    fun _ _ => rfl
  have hnegc : ((-w : Metric.sphere (0 : W) 1) : W) = -w0 := rfl
  have hwc : (w : W) = w0 := rfl
  obtain ⟨⟨x, y⟩, hxy⟩ := mem_range_of_exists_le_of_exists_ge hΦ (c := -⟪p, p'⟫_ℝ)
    (by
      rcases le_or_gt 1 (ρ w0 * ρ' (-w0)) with h | h
      · refine ⟨(w, -w), ?_⟩
        rw [hval, hnegc, hwc]
        simp only [Submodule.coe_neg, inner_neg_right, hinner]
        linarith
      · refine ⟨(-w, w), ?_⟩
        rw [hval, hnegc, hwc]
        simp only [Submodule.coe_neg, inner_neg_left, hinner]
        nlinarith [mul_pos g2 g3, mul_pos g1 g4])
    (by
      rcases le_or_gt 1 (ρ w0 * ρ' w0) with h | h
      · refine ⟨(w, w), ?_⟩
        rw [hval, hwc]
        simp only [hinner]
        linarith
      · refine ⟨(-w, -w), ?_⟩
        rw [hval, hnegc]
        simp only [Submodule.coe_neg, inner_neg_left, inner_neg_right, hinner]
        nlinarith [mul_pos g2 g4, mul_pos g1 g3])
  -- the two intermediate lines
  obtain ⟨r, hr0, hr1, hr2⟩ := isotropic_combination hs hp (hWp x) (hp0 _ (hns x)) (hle _ (hns x))
  obtain ⟨r', hr0', hr1', hr2'⟩ :=
    isotropic_combination hs hp' (hWp' y) (hp0 _ (hns y)) (hle' _ (hns y))
  obtain ⟨c, hc, hc0⟩ := exists_isoFrame_head hn ht hr1 hr2
  obtain ⟨c', hc', hc0'⟩ := exists_isoFrame_head hn ht hr1' hr2'
  refine (linked_of_orthogonal ih hs hn hb hc ⟨0, Or.inl rfl⟩ ⟨0, Or.inl hc0⟩ ?_).trans
    ((linked_of_orthogonal ih hs hn hc hc' ⟨0, Or.inl hc0⟩ ⟨0, Or.inl hc0'⟩ ?_).trans
    (linked_of_orthogonal ih hs hn hc' hb' ⟨0, Or.inl hc0'⟩ ⟨0, Or.inl rfl⟩ ?_))
  · rw [inner_smul_right, inner_add_right, inner_smul_right, hup, hWu x]; simp
  · rw [hval] at hxy
    have h2 : ⟪((x : W) : E), p'⟫_ℝ = 0 := by rw [real_inner_comm, hWp']
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hWp y, h2,
      conj_trivial]
    simp only [ρ, ρ'] at hxy
    linear_combination r * r' * hxy
  · rw [real_inner_comm, inner_smul_right, inner_add_right, inner_smul_right, hup', hWu' y]; simp

lemma allLinked_add_four (ih : AllLinked.{u} (n + 3)) : AllLinked.{u} (n + 4) := by
  intro F _ _ _ B hs hn b b' hb hb'
  have ht : TraceZero (n + 4) B := hb.traceZero hn
  by_cases hne : ∃ c : ℝ, b' 0 = c • b 0
  · obtain ⟨c, hc⟩ := hne
    have h1 : |c| = 1 := by
      have := hb'.orthonormal.1 0
      rwa [hc, norm_smul, hb.orthonormal.1 0, mul_one] at this
    refine linked_of_meets ih hs hn hb hb' ⟨0, Or.inl rfl⟩ ⟨0, ?_⟩
    rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h1 | h1
    · left; rw [hc, h1, one_smul]
    · right; rw [hc, h1, neg_one_smul]
  push Not at hne
  by_cases hiso : ∃ x, ‖x‖ = 1 ∧ ⟪b 0, x⟫_ℝ = 0 ∧ ⟪b' 0, x⟫_ℝ = 0 ∧ B x x = 0
  · obtain ⟨x, hx, h1, h2, h3⟩ := hiso
    obtain ⟨c, hc, hc0⟩ := exists_isoFrame_head hn ht hx h3
    exact (linked_of_orthogonal ih hs hn hb hc ⟨0, Or.inl rfl⟩ ⟨0, Or.inl hc0⟩ h1).trans
      (linked_of_orthogonal ih hs hn hc hb' ⟨0, Or.inl hc0⟩ ⟨0, Or.inl rfl⟩
        (by rw [real_inner_comm]; exact h2))
  push Not at hiso
  let W : Submodule ℝ F := (Submodule.span ℝ {b 0, b' 0})ᗮ
  have hdim : 1 < finrank ℝ W := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {b 0, b' 0})
    have h2 : finrank ℝ (Submodule.span ℝ {b 0, b' 0}) ≤ 2 := by
      classical
      have := finrank_span_finset_le_card (R := ℝ) ({b 0, b' 0} : Finset F)
      rw [Finset.coe_insert, Finset.coe_singleton] at this
      exact this.trans Finset.card_le_two
    have h3 : finrank ℝ W = finrank ℝ (Submodule.span ℝ {b 0, b' 0})ᗮ := rfl
    omega
  have hrank : 1 < Module.rank ℝ W := by
    rw [← finrank_eq_rank]
    exact_mod_cast hdim
  have : PreconnectedSpace (Metric.sphere (0 : W) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
  have hmem : ∀ x : F, ⟪b 0, x⟫_ℝ = 0 → ⟪b' 0, x⟫_ℝ = 0 → x ∈ W := by
    intro x h1 h2
    refine (Submodule.mem_orthogonal _ _).2 fun y hy => ?_
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hy
    rw [inner_add_left, inner_smul_left, inner_smul_left, h1, h2]; simp
  have hc1 : Continuous fun x : Metric.sphere (0 : W) 1 => ((x : W) : F) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hf : Continuous fun x : Metric.sphere (0 : W) 1 => B (x : W) (x : W) := continuous_form hc1 hc1
  have hnz : ¬ (0 : ℝ) ∈ Set.range fun x : Metric.sphere (0 : W) 1 => B (x : W) (x : W) := by
    rintro ⟨x, hx⟩
    have hn1 : ‖((x : W) : F)‖ = 1 := by
      have := x.2
      rwa [mem_sphere_zero_iff_norm] at this
    exact hiso x hn1 ((Submodule.mem_orthogonal _ _).1 (x : W).2 _ (Submodule.subset_span (by simp)))
      ((Submodule.mem_orthogonal _ _).1 (x : W).2 _ (Submodule.subset_span (by simp))) hx
  by_cases hpos : ∃ x : Metric.sphere (0 : W) 1, B (x : W) (x : W) ≤ 0
  · have hneg : ∀ x : Metric.sphere (0 : W) 1, B (x : W) (x : W) < 0 := by
      by_contra! h
      exact hnz (mem_range_of_exists_le_of_exists_ge hf hpos h)
    refine neg_neg B ▸ FrameLinked.neg (linked_of_pos_complement ih (B := -B)
      (fun x y => by simp [hs x y]) hn hb.neg hb'.neg hne fun x hx h1 h2 => ?_)
    have := hneg ⟨⟨x, hmem x h1 h2⟩, by rw [mem_sphere_zero_iff_norm]; exact hx⟩
    simpa using this
  · push Not at hpos
    exact linked_of_pos_complement ih hs hn hb hb' hne fun x hx h1 h2 =>
      hpos ⟨⟨x, hmem x h1 h2⟩, by rw [mem_sphere_zero_iff_norm]; exact hx⟩

end ExactDropoutLossBarriersBetweenArbitraryDeep
