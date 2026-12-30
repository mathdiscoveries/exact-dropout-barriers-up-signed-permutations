/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Connected.PathConnected

/-!
# Plane rotations and paths of orthonormal families

Rotations in the plane of two orthonormal vectors, and the fact that any two orthonormal bases of a
real inner product space of finite dimension are joined by a path of orthonormal bases after a change
of signs of the second.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rotation by the angle `φ` in the plane of two orthonormal vectors `u` and `e`, which fixes the
orthogonal complement of that plane. -/
noncomputable def planeRot (u e : E) (φ : ℝ) (x : E) : E :=
  x + ((Real.cos φ - 1) * ⟪u, x⟫_ℝ - Real.sin φ * ⟪e, x⟫_ℝ) • u +
    (Real.sin φ * ⟪u, x⟫_ℝ + (Real.cos φ - 1) * ⟪e, x⟫_ℝ) • e

lemma inner_planeRot {u e : E} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hue : ⟪u, e⟫_ℝ = 0) (φ : ℝ) (x y : E) :
    ⟪planeRot u e φ x, planeRot u e φ y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have h1 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h2 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have h3 : ⟪e, u⟫_ℝ = 0 := by rw [real_inner_comm, hue]
  have h4 := Real.sin_sq_add_cos_sq φ
  simp only [planeRot, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h1, h2, h3,
    hue, real_inner_comm u x, real_inner_comm e x, conj_trivial]
  linear_combination (⟪u, x⟫_ℝ * ⟪u, y⟫_ℝ + ⟪e, x⟫_ℝ * ⟪e, y⟫_ℝ) * h4

@[fun_prop]
lemma continuous_planeRot (u e x : E) : Continuous fun φ => planeRot u e φ x := by
  unfold planeRot
  fun_prop

lemma planeRot_zero (u e x : E) : planeRot u e 0 x = x := by simp [planeRot]

lemma planeRot_self {u e : E} (hu : ‖u‖ = 1) (hue : ⟪u, e⟫_ℝ = 0) (φ : ℝ) :
    planeRot u e φ u = Real.cos φ • u + Real.sin φ • e := by
  have h1 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h3 : ⟪e, u⟫_ℝ = 0 := by rw [real_inner_comm, hue]
  simp only [planeRot, h1, h3]
  module

lemma orthonormal_planeRot {ι : Type*} {u e : E} (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hue : ⟪u, e⟫_ℝ = 0) (φ : ℝ) {b : ι → E} (hb : Orthonormal ℝ b) :
    Orthonormal ℝ fun i => planeRot u e φ (b i) := by
  classical
  rw [orthonormal_iff_ite] at hb ⊢
  intro i j
  rw [inner_planeRot hu he hue, hb]

/-- Two unit vectors that are not collinear span a plane in which one is a rotation of the other. -/
lemma exists_rotation_angle {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ∀ c : ℝ, v ≠ c • u) :
    ∃ (e : E) (θ : ℝ), ‖e‖ = 1 ∧ ⟪u, e⟫_ℝ = 0 ∧ v = Real.cos θ • u + Real.sin θ • e ∧
      Real.sin θ ≠ 0 ∧ e ∈ Submodule.span ℝ {u, v} := by
  have h1 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h2 : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  set c := ⟪u, v⟫_ℝ with hc
  set w := v - c • u with hw
  have hw0 : w ≠ 0 := fun h0 => h c (sub_eq_zero.1 h0)
  have huw : ⟪u, w⟫_ℝ = 0 := by simp [hw, inner_sub_right, inner_smul_right, hu, hc]
  have hww : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hw]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h1, h2,
      real_inner_comm u v, ← hc, conj_trivial]
    ring
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hc1 := abs_real_inner_le_norm u v
  rw [hu, hv, one_mul, ← hc, abs_le] at hc1
  have hs : Real.sin (Real.arccos c) = ‖w‖ := by
    rw [Real.sin_arccos, ← hww, Real.sqrt_sq hnw.le]
  refine ⟨‖w‖⁻¹ • w, Real.arccos c, ?_, ?_, ?_, by rw [hs]; exact hnw.ne', ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw.ne']
  · rw [inner_smul_right, huw, mul_zero]
  · rw [hs, Real.cos_arccos hc1.1 hc1.2, smul_smul, mul_inv_cancel₀ hnw.ne', one_smul, hw]
    abel
  · refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

/-- The family with `u` in front of a family of the orthogonal complement of `u`. -/
def consFrame {n : ℕ} (u : E) (c : Fin n → (ℝ ∙ u)ᗮ) : Fin (n + 1) → E :=
  Fin.cons u fun i => (c i : E)

@[simp] lemma consFrame_zero {n : ℕ} (u : E) (c : Fin n → (ℝ ∙ u)ᗮ) : consFrame u c 0 = u := rfl

@[simp] lemma consFrame_succ {n : ℕ} (u : E) (c : Fin n → (ℝ ∙ u)ᗮ) (i : Fin n) :
    consFrame u c i.succ = c i := rfl

lemma continuous_consFrame {n : ℕ} (u : E) :
    Continuous fun c : Fin n → (ℝ ∙ u)ᗮ => consFrame u c := by
  refine continuous_pi fun i => ?_
  induction i using Fin.cases with
  | zero => exact continuous_const
  | succ i => exact continuous_subtype_val.comp (continuous_apply i)

lemma inner_coe_orthogonal (u : E) (x : (ℝ ∙ u)ᗮ) : ⟪u, (x : E)⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.1 x.2

lemma orthonormal_consFrame {n : ℕ} {u : E} (hu : ‖u‖ = 1) {c : Fin n → (ℝ ∙ u)ᗮ} :
    Orthonormal ℝ (consFrame u c) ↔ Orthonormal ℝ c := by
  have h1 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [orthonormal_iff_ite, orthonormal_iff_ite]
  constructor
  · intro h i j
    have := h i.succ j.succ
    simpa using this
  · intro h i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp [hu]
      | succ j => simpa [inner_coe_orthogonal] using (Fin.succ_ne_zero j).symm
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [real_inner_comm u, inner_coe_orthogonal]
      | succ j => simpa using h i j

/-- Every orthonormal family is `consFrame` of its first vector. -/
lemma exists_consFrame {n : ℕ} {b : Fin (n + 1) → E} (hb : Orthonormal ℝ b) {u : E} (hu : b 0 = u) :
    ∃ c : Fin n → (ℝ ∙ u)ᗮ, consFrame u c = b := by
  subst hu
  have h : ∀ i : Fin n, b i.succ ∈ (ℝ ∙ b 0)ᗮ := fun i =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hb.2 (Fin.succ_ne_zero i).symm)
  refine ⟨fun i => ⟨b i.succ, h i⟩, ?_⟩
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => rfl

lemma finrank_orthogonal_unit {n : ℕ} (hn : finrank ℝ E = n + 1) {u : E} (hu : ‖u‖ = 1) :
    finrank ℝ (ℝ ∙ u)ᗮ = n := by
  have : Fact (finrank ℝ E = n + 1) := ⟨hn⟩
  exact Submodule.finrank_orthogonal_span_singleton (by rintro rfl; simp at hu)

/-- The multiplication of the vectors of a family by signs. -/
def signFrame {n : ℕ} (s : Fin n → ℤˣ) (b : Fin n → E) : Fin n → E := fun i => ((s i : ℤ) : ℝ) • b i

lemma unit_sq (s : ℤˣ) : ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

/-- The rotation step in the two connectivity lemmas of Section 2 of the written proof, for a spectrum
that is constant. No permutation is needed. -/
theorem joinedIn_orthonormal {n : ℕ} : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    finrank ℝ E = n → ∀ {b b' : Fin n → E}, Orthonormal ℝ b → Orthonormal ℝ b' →
    ∃ s : Fin n → ℤˣ, JoinedIn {c : Fin n → E | Orthonormal ℝ c} b (signFrame s b') := by
  induction n with
  | zero =>
    intro E _ _ _ b b' hb _
    refine ⟨fun _ => 1, ?_⟩
    rw [Subsingleton.elim (signFrame (fun _ => 1) b') b]
    exact JoinedIn.refl hb
  | succ n ih =>
    intro E _ _ hn b b' hb hb'
    -- rotate the first vector of `b` onto the line of the first vector of `b'`
    obtain ⟨s0, d, hd0, hd, hj⟩ : ∃ (s0 : ℤˣ) (d : Fin (n + 1) → E), d 0 = ((s0 : ℤ) : ℝ) • b' 0 ∧
        Orthonormal ℝ d ∧ JoinedIn {c : Fin (n + 1) → E | Orthonormal ℝ c} b d := by
      by_cases h : ∃ c : ℝ, b' 0 = c • b 0
      · obtain ⟨c, hc⟩ := h
        have h1 : |c| = 1 := by
          have := hb'.1 0
          rwa [hc, norm_smul, hb.1 0, mul_one] at this
        rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h1 | h1
        · exact ⟨1, b, by simp [hc, h1], hb, JoinedIn.refl hb⟩
        · exact ⟨-1, b, by simp [hc, h1], hb, JoinedIn.refl hb⟩
      · push Not at h
        obtain ⟨e, θ, he, hue, hv, -, -⟩ := exists_rotation_angle (hb.1 0) (hb'.1 0) h
        refine ⟨1, fun i => planeRot (b 0) e θ (b i), ?_, orthonormal_planeRot (hb.1 0) he hue θ hb, ?_⟩
        · simp [planeRot_self (hb.1 0) hue, hv]
        · refine JoinedIn.ofLine (f := fun t i => planeRot (b 0) e (t * θ) (b i)) ?_ ?_ ?_ ?_
          · exact (continuous_pi fun i => (continuous_planeRot _ _ _).comp
              (continuous_id.mul continuous_const)).continuousOn
          · funext i; simp [planeRot_zero]
          · funext i; simp
          · rintro _ ⟨t, -, rfl⟩
            exact orthonormal_planeRot (hb.1 0) he hue _ hb
    -- join the remaining vectors in the orthogonal complement
    have hu : ‖d 0‖ = 1 := hd.1 0
    obtain ⟨c, hc⟩ := exists_consFrame hd rfl
    have hb'' : Orthonormal ℝ (signFrame (Fin.cons s0 fun _ => 1) b') := by
      rw [orthonormal_iff_ite] at hb' ⊢
      intro i j
      simp only [signFrame, inner_smul_left, inner_smul_right, hb', conj_trivial]
      split_ifs with hij
      · subst hij
        rw [mul_one, unit_sq]
      · simp
    obtain ⟨c', hc'⟩ := exists_consFrame hb'' (u := d 0) (by simp [signFrame, hd0])
    have ho : Orthonormal ℝ c := (orthonormal_consFrame hu).1 (by rw [hc]; exact hd)
    have ho' : Orthonormal ℝ c' := (orthonormal_consFrame hu).1 (by rw [hc']; exact hb'')
    obtain ⟨s, hs⟩ := ih (finrank_orthogonal_unit hn hu) ho ho'
    refine ⟨Fin.cons s0 s, hj.trans ?_⟩
    have := (hs.map (continuous_consFrame (d 0)).continuousOn).mono
      (V := {c : Fin (n + 1) → E | Orthonormal ℝ c}) (by
        rintro _ ⟨x, hx, rfl⟩
        exact (orthonormal_consFrame hu).2 hx)
    rw [hc] at this
    convert this using 1
    funext i
    induction i using Fin.cases with
    | zero => simp [signFrame, hd0]
    | succ i =>
      have := congrFun hc' i.succ
      simp only [consFrame_succ, signFrame, Fin.cons_succ, Units.val_one, Int.cast_one, one_smul] at this
      simp [signFrame, ← this]

end ExactDropoutLossBarriersBetweenArbitraryDeep
