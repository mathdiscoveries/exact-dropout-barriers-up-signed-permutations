/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Rotations
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Orthonormal bases on which a quadratic form of trace zero vanishes

For a symmetric bilinear form `B` on a real inner product space of dimension `n`, an *isotropic frame*
is an orthonormal family `b` of `n` vectors with `B (b i) (b i) = 0` for all `i`. This file sets up the
relation that two isotropic frames are joined by a path of isotropic frames after a permutation and a
change of signs of the second, and it proves the steps that reduce the dimension.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Module
open scoped InnerProductSpace

universe u

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An orthonormal family on which the quadratic form of `B` vanishes. -/
structure IsoFrame {n : ℕ} (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (b : Fin n → E) : Prop where
  orthonormal : Orthonormal ℝ b
  iso : ∀ i, B (b i) (b i) = 0

/-- Two families are joined by a path of isotropic frames, up to a permutation and signs. -/
def FrameLinked {n : ℕ} (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (b b' : Fin n → E) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ),
    JoinedIn {c : Fin n → E | IsoFrame B c} b (signFrame s (b' ∘ σ))

/-- The trace of `B` is zero, stated by orthonormal families of `n` vectors. -/
def TraceZero (n : ℕ) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop :=
  ∀ b : Fin n → E, Orthonormal ℝ b → ∑ i, B (b i) (b i) = 0

variable {n : ℕ} {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

lemma orthonormal_signFrame {b : Fin n → E} (hb : Orthonormal ℝ b) (σ : Equiv.Perm (Fin n))
    (s : Fin n → ℤˣ) : Orthonormal ℝ (signFrame s (b ∘ σ)) := by
  rw [orthonormal_iff_ite] at hb ⊢
  intro i j
  simp only [signFrame, Function.comp, inner_smul_left, inner_smul_right, hb, conj_trivial,
    σ.injective.eq_iff]
  split_ifs with hij
  · subst hij
    rw [mul_one, unit_sq]
  · simp

lemma IsoFrame.signFrame {b : Fin n → E} (hb : IsoFrame B b) (σ : Equiv.Perm (Fin n))
    (s : Fin n → ℤˣ) : IsoFrame B (signFrame s (b ∘ σ)) :=
  ⟨orthonormal_signFrame hb.orthonormal σ s, fun i => by simp [ExactDropoutLossBarriersBetweenArbitraryDeep.signFrame, hb.iso]⟩

lemma continuous_signFrame (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) :
    Continuous fun b : Fin n → E => signFrame s (b ∘ σ) :=
  continuous_pi fun i => (continuous_apply (σ i)).const_smul _

lemma FrameLinked.mapSign {b b' : Fin n → E}
    (h : JoinedIn {c : Fin n → E | IsoFrame B c} b b') (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) :
    JoinedIn {c : Fin n → E | IsoFrame B c} (signFrame s (b ∘ σ)) (signFrame s (b' ∘ σ)) :=
  (h.map (continuous_signFrame σ s).continuousOn).mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact IsoFrame.signFrame hx σ s)

lemma signFrame_signFrame (b : Fin n → E) (σ τ : Equiv.Perm (Fin n)) (s t : Fin n → ℤˣ) :
    signFrame s (signFrame t (b ∘ τ) ∘ σ) = signFrame (fun i => s i * t (σ i)) (b ∘ (τ * σ : Equiv.Perm (Fin n))) := by
  funext i
  simp [signFrame, smul_smul]

lemma signFrame_one (b : Fin n → E) : signFrame (fun _ => 1) (b ∘ (1 : Equiv.Perm (Fin n))) = b := by
  funext i
  simp [signFrame]

lemma FrameLinked.ofJoined {b b' : Fin n → E}
    (h : JoinedIn {c : Fin n → E | IsoFrame B c} b b') : FrameLinked B b b' :=
  ⟨1, fun _ => 1, by rwa [signFrame_one]⟩

lemma FrameLinked.symm {b b' : Fin n → E} (h : FrameLinked B b b') : FrameLinked B b' b := by
  obtain ⟨σ, s, h⟩ := h
  refine ⟨σ⁻¹, fun i => s (σ⁻¹ i), ?_⟩
  have := (FrameLinked.mapSign h σ⁻¹ fun i => s (σ⁻¹ i)).symm
  rw [signFrame_signFrame] at this
  convert this using 1
  rw [← signFrame_one b']
  congr 1
  · funext i; simp
  · rw [signFrame_one]; simp

lemma FrameLinked.trans {b b' b'' : Fin n → E} (h : FrameLinked B b b') (h' : FrameLinked B b' b'') :
    FrameLinked B b b'' := by
  obtain ⟨σ, s, h⟩ := h
  obtain ⟨τ, t, h'⟩ := h'
  refine ⟨τ * σ, fun i => s i * t (σ i), h.trans ?_⟩
  rw [← signFrame_signFrame]
  exact FrameLinked.mapSign h' σ s

lemma FrameLinked.ofSign {b : Fin n → E} (hb : IsoFrame B b) (σ : Equiv.Perm (Fin n))
    (s : Fin n → ℤˣ) : FrameLinked B (ExactDropoutLossBarriersBetweenArbitraryDeep.signFrame s (b ∘ σ)) b :=
  ⟨σ, s, JoinedIn.refl (hb.signFrame σ s)⟩

lemma FrameLinked.neg {b b' : Fin n → E} (h : FrameLinked B b b') : FrameLinked (-B) b b' := by
  obtain ⟨σ, s, h⟩ := h
  exact ⟨σ, s, h.mono fun c hc => ⟨hc.orthonormal, fun i => by simp [hc.iso i]⟩⟩

lemma IsoFrame.neg {b : Fin n → E} (h : IsoFrame B b) : IsoFrame (-B) b :=
  ⟨h.orthonormal, fun i => by simp [h.iso i]⟩

variable [FiniteDimensional ℝ E]

/-- An orthonormal family of the right size is an orthonormal basis. -/
lemma exists_orthonormalBasis_eq (hn : finrank ℝ E = n) {b : Fin n → E} (hb : Orthonormal ℝ b) :
    ∃ e : OrthonormalBasis (Fin n) ℝ E, ⇑e = b := by
  have hv : Orthonormal ℝ (Set.domRestrict Set.univ b) :=
    hb.comp (fun i : (Set.univ : Set (Fin n)) => (i : Fin n)) Subtype.val_injective
  obtain ⟨e, he⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simpa using hn)
  exact ⟨e, funext fun i => he i (Set.mem_univ i)⟩

/-- The trace does not depend on the orthonormal basis. -/
lemma traceZero_of_sum (hn : finrank ℝ E = n) {b : Fin n → E} (hb : Orthonormal ℝ b)
    (h0 : ∑ i, B (b i) (b i) = 0) : TraceZero n B := by
  intro c hc
  obtain ⟨e, he⟩ := exists_orthonormalBasis_eq hn hb
  obtain ⟨f, hf⟩ := exists_orthonormalBasis_eq hn hc
  have h1 : ∀ i, B (c i) (c i) = ∑ k, ∑ l, ⟪b k, c i⟫_ℝ * ⟪c i, b l⟫_ℝ * B (b k) (b l) := by
    intro i
    conv_lhs => rw [← e.sum_repr (c i), he]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      e.repr_apply_apply, he, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_comm (c i) (b l)]
    ring
  simp_rw [h1]
  rw [← h0, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single k]
  · rw [← Finset.sum_mul, ← hf, f.sum_inner_mul_inner, orthonormal_iff_ite.1 hb]
    simp
  · intro l _ hl
    rw [← Finset.sum_mul, ← hf, f.sum_inner_mul_inner, orthonormal_iff_ite.1 hb, ite_eq_right hl.symm,
      zero_mul]
  · simp

lemma IsoFrame.traceZero (hn : finrank ℝ E = n) {b : Fin n → E} (hb : IsoFrame B b) :
    TraceZero n B :=
  traceZero_of_sum hn hb.orthonormal (Finset.sum_eq_zero fun i _ => hb.iso i)

lemma continuous_form {X : Type*} [TopologicalSpace X] {f g : X → E} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => B (f x) (g x) := by
  have : Continuous fun x => B.toContinuousBilinearMap (f x) (g x) :=
    (B.toContinuousBilinearMap.continuous.comp hf).clm_apply hg
  exact this

/-- The form on the orthogonal complement of `u`. -/
noncomputable def restrictForm (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u : E) : (ℝ ∙ u)ᗮ →ₗ[ℝ] (ℝ ∙ u)ᗮ →ₗ[ℝ] ℝ :=
  B.domRestrict₁₂ (ℝ ∙ u)ᗮ (ℝ ∙ u)ᗮ

omit [FiniteDimensional ℝ E] in
@[simp] lemma restrictForm_apply (u : E) (x y : (ℝ ∙ u)ᗮ) :
    restrictForm B u x y = B (x : E) (y : E) := rfl

omit [FiniteDimensional ℝ E] in
lemma isoFrame_consFrame {u : E} (hu : ‖u‖ = 1) (hB : B u u = 0) {c : Fin n → (ℝ ∙ u)ᗮ} :
    IsoFrame B (consFrame u c) ↔ IsoFrame (restrictForm B u) c := by
  constructor
  · intro h
    exact ⟨(orthonormal_consFrame hu).1 h.orthonormal, fun i => h.iso i.succ⟩
  · intro h
    refine ⟨(orthonormal_consFrame hu).2 h.orthonormal, fun i => ?_⟩
    induction i using Fin.cases with
    | zero => exact hB
    | succ i => exact h.iso i

omit [FiniteDimensional ℝ E] in
lemma TraceZero.restrict {u : E} (hu : ‖u‖ = 1) (hB : B u u = 0) (h : TraceZero (n + 1) B) :
    TraceZero n (restrictForm B u) := by
  intro c hc
  have := h _ ((orthonormal_consFrame hu).2 hc)
  rw [Fin.sum_univ_succ] at this
  simpa [hB] using this

/-- The mean eigenvalue step in the choice of the first row in Section 2 of the written proof. -/
lemma exists_isotropic (hn : finrank ℝ E = n + 1) (h : TraceZero (n + 1) B) :
    ∃ u : E, ‖u‖ = 1 ∧ B u u = 0 := by
  let e := (stdOrthonormalBasis ℝ E).reindex (finCongr hn)
  have hs := h e e.orthonormal
  obtain ⟨i, hi⟩ : ∃ i, 0 ≤ B (e i) (e i) := by
    by_contra! hc
    exact absurd hs (Finset.sum_neg (fun i _ => hc i) Finset.univ_nonempty).ne
  obtain ⟨j, hj⟩ : ∃ j, B (e j) (e j) ≤ 0 := by
    by_contra! hc
    exact absurd hs (Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty).ne'
  by_cases hij : i = j
  · subst hij
    exact ⟨e i, e.orthonormal.1 i, le_antisymm hj hi⟩
  · let f : ℝ → E := fun t => planeRot (e i) (e j) t (e i)
    have hf : Continuous fun t => B (f t) (f t) :=
      continuous_form (continuous_planeRot _ _ _) (continuous_planeRot _ _ _)
    have ho : ⟪e i, e j⟫_ℝ = 0 := e.orthonormal.2 hij
    have h0 : f 0 = e i := planeRot_zero _ _ _
    have h1 : f (Real.pi / 2) = e j := by
      simp only [f]
      rw [planeRot_self (e.orthonormal.1 i) ho]
      simp
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf (c := 0)
      ⟨Real.pi / 2, by simpa only [h1] using hj⟩ ⟨0, by simpa only [h0] using hi⟩
    refine ⟨f t, ?_, ht⟩
    have := inner_planeRot (e.orthonormal.1 i) (e.orthonormal.1 j) ho t (e i) (e i)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

end

/-- The sets of matrices `Q(H)` in Section 2 of the written proof are not empty. -/
theorem exists_isoFrame {n : ℕ} : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}, finrank ℝ E = n → TraceZero n B →
    ∃ b : Fin n → E, IsoFrame B b := by
  induction n with
  | zero => exact fun _ _ => ⟨fun i => i.elim0, ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩⟩
  | succ n ih =>
    intro E _ _ _ B hn h
    obtain ⟨u, hu, hB⟩ := exists_isotropic hn h
    obtain ⟨c, hc⟩ := ih (finrank_orthogonal_unit hn hu) (h.restrict hu hB)
    exact ⟨consFrame u c, (isoFrame_consFrame hu hB).2 hc⟩

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

lemma exists_isoFrame_head (hn : finrank ℝ E = n + 1) (h : TraceZero (n + 1) B) {u : E}
    (hu : ‖u‖ = 1) (hB : B u u = 0) : ∃ b : Fin (n + 1) → E, IsoFrame B b ∧ b 0 = u := by
  obtain ⟨c, hc⟩ := exists_isoFrame (finrank_orthogonal_unit hn hu) (h.restrict hu hB)
  exact ⟨consFrame u c, (isoFrame_consFrame hu hB).2 hc, rfl⟩

lemma exists_isoFrame_pair (hn : finrank ℝ E = n + 2) (h : TraceZero (n + 2) B) {u w : E}
    (hu : ‖u‖ = 1) (hB : B u u = 0) (hw : ‖w‖ = 1) (hBw : B w w = 0) (huw : ⟪u, w⟫_ℝ = 0) :
    ∃ b : Fin (n + 2) → E, IsoFrame B b ∧ b 0 = u ∧ b 1 = w := by
  let w' : (ℝ ∙ u)ᗮ := ⟨w, Submodule.mem_orthogonal_singleton_iff_inner_right.2 huw⟩
  obtain ⟨c, hc, hc0⟩ := exists_isoFrame_head (finrank_orthogonal_unit hn hu) (h.restrict hu hB)
    (u := w') hw hBw
  refine ⟨consFrame u c, (isoFrame_consFrame hu hB).2 hc, rfl, ?_⟩
  have := consFrame_succ u c 0
  rw [hc0] at this
  exact this

variable (n) in
/-- The first connectivity lemma of Section 2 of the written proof in dimension `n`: any two isotropic
frames are joined by a path of isotropic frames, up to a permutation and signs. -/
def AllLinked : Prop :=
  ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ), (∀ x y, B x y = B y x) → finrank ℝ F = n →
    ∀ b b' : Fin n → F, IsoFrame B b → IsoFrame B b' → FrameLinked B b b'

lemma linked_of_head_eq (ih : AllLinked.{u} n) (hs : ∀ x y, B x y = B y x)
    (hn : finrank ℝ E = n + 1) {b b' : Fin (n + 1) → E} (hb : IsoFrame B b) (hb' : IsoFrame B b')
    (h0 : b 0 = b' 0) : FrameLinked B b b' := by
  have hu : ‖b 0‖ = 1 := hb.orthonormal.1 0
  have hB : B (b 0) (b 0) = 0 := hb.iso 0
  obtain ⟨c, hc⟩ := exists_consFrame hb.orthonormal rfl
  obtain ⟨c', hc'⟩ := exists_consFrame hb'.orthonormal h0.symm
  obtain ⟨σ, s, h⟩ := ih _ (restrictForm B (b 0)) (fun x y => hs _ _)
    (finrank_orthogonal_unit hn hu) c c' ((isoFrame_consFrame hu hB).1 (hc.symm ▸ hb))
    ((isoFrame_consFrame hu hB).1 (hc'.symm ▸ hb'))
  refine ⟨Equiv.Perm.decomposeFin.symm (0, σ), Fin.cons 1 s, ?_⟩
  have := (h.map (continuous_consFrame (b 0)).continuousOn).mono
    (V := {c : Fin (n + 1) → E | IsoFrame B c}) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (isoFrame_consFrame hu hB).2 hx)
  rw [hc] at this
  convert this using 1
  funext i
  induction i using Fin.cases with
  | zero => simp [signFrame, h0]
  | succ i =>
    have := congrFun hc' (σ i).succ
    simp only [consFrame_succ] at this
    simp [signFrame, Equiv.Perm.decomposeFin_symm_apply_succ, ← this]

/-- `u` or `-u` is a vector of the family `b`. -/
def Meets (b : Fin n → E) (u : E) : Prop := ∃ i, b i = u ∨ b i = -u

omit [FiniteDimensional ℝ E] in
lemma exists_linked_head {b : Fin (n + 1) → E} (hb : IsoFrame B b) {u : E} (h : Meets b u) :
    ∃ c, IsoFrame B c ∧ c 0 = u ∧ FrameLinked B c b := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨_, hb.signFrame (Equiv.swap 0 i) fun _ => 1, by simp [signFrame, h], .ofSign hb _ _⟩
  · exact ⟨_, hb.signFrame (Equiv.swap 0 i) fun _ => -1, by simp [signFrame, h], .ofSign hb _ _⟩

lemma linked_of_meets (ih : AllLinked.{u} n) (hs : ∀ x y, B x y = B y x)
    (hn : finrank ℝ E = n + 1) {b b' : Fin (n + 1) → E} (hb : IsoFrame B b) (hb' : IsoFrame B b')
    {u : E} (h : Meets b u) (h' : Meets b' u) : FrameLinked B b b' := by
  obtain ⟨c, hc, h0, hl⟩ := exists_linked_head hb h
  obtain ⟨c', hc', h0', hl'⟩ := exists_linked_head hb' h'
  exact hl.symm.trans ((linked_of_head_eq ih hs hn hc hc' (h0.trans h0'.symm)).trans hl')

/-- Two frames are linked if they contain orthogonal vectors, since a third frame contains both. -/
lemma linked_of_orthogonal (ih : AllLinked.{u} (n + 1)) (hs : ∀ x y, B x y = B y x)
    (hn : finrank ℝ E = n + 2) {b b' : Fin (n + 2) → E} (hb : IsoFrame B b) (hb' : IsoFrame B b')
    {u w : E} (h : Meets b u) (h' : Meets b' w) (huw : ⟪u, w⟫_ℝ = 0) : FrameLinked B b b' := by
  have key : ∀ {n : ℕ} {b : Fin n → E} {u : E}, IsoFrame B b → Meets b u → ‖u‖ = 1 ∧ B u u = 0 := by
    rintro n b u hb ⟨i, h | h⟩
    · exact h ▸ ⟨hb.orthonormal.1 i, hb.iso i⟩
    · have h1 := hb.orthonormal.1 i
      have h2 := hb.iso i
      rw [h] at h1 h2
      simpa using And.intro h1 h2
  obtain ⟨hu, hBu⟩ := key hb h
  obtain ⟨hw, hBw⟩ := key hb' h'
  obtain ⟨c, hc, h0, h1⟩ := exists_isoFrame_pair hn (hb.traceZero hn) hu hBu hw hBw huw
  exact (linked_of_meets ih hs hn hb hc h ⟨0, Or.inl h0⟩).trans
    (linked_of_meets ih hs hn hc hb' ⟨1, Or.inl h1⟩ h')

omit [FiniteDimensional ℝ E] in
/-- The case `H = I` of the written proof. -/
lemma linked_of_form_zero (hn : finrank ℝ E = n) (h0 : ∀ x y, B x y = 0) {b b' : Fin n → E}
    (hb : IsoFrame B b) (hb' : IsoFrame B b') : FrameLinked B b b' := by
  obtain ⟨s, h⟩ := joinedIn_orthonormal hn hb.orthonormal hb'.orthonormal
  exact ⟨1, s, h.mono fun c hc => ⟨hc, fun i => h0 _ _⟩⟩

lemma allLinked_zero : AllLinked.{u} 0 := by
  intro F _ _ _ B _ _ b b' hb _
  rw [Subsingleton.elim b' b]
  exact .ofJoined (JoinedIn.refl hb)

lemma allLinked_one : AllLinked.{u} 1 := by
  intro F _ _ _ B hs hn b b' hb hb'
  obtain ⟨e, he⟩ := exists_orthonormalBasis_eq hn hb.orthonormal
  have h := e.sum_repr (b' 0)
  rw [Fin.sum_univ_one, he] at h
  have h1 : |e.repr (b' 0) 0| = 1 := by
    have := hb'.orthonormal.1 0
    rwa [← h, norm_smul, hb.orthonormal.1 0, mul_one] at this
  refine linked_of_meets allLinked_zero hs hn hb hb' ⟨0, Or.inl rfl⟩ ⟨0, ?_⟩
  rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h1 | h1
  · left; rw [← h, h1, one_smul]
  · right; rw [← h, h1, neg_one_smul]

omit [FiniteDimensional ℝ E] in
lemma form_eq_zero_of_basis (e : OrthonormalBasis (Fin n) ℝ E) (h : ∀ i j, B (e i) (e j) = 0)
    (x y : E) : B x y = 0 := by
  rw [← e.sum_repr x, ← e.sum_repr y]
  simp [map_sum, LinearMap.sum_apply, h]

lemma allLinked_two : AllLinked.{u} 2 := by
  intro F _ _ _ B hs hn b b' hb hb'
  obtain ⟨e, he⟩ := exists_orthonormalBasis_eq hn hb.orthonormal
  by_cases h : B (b 0) (b 1) = 0
  · refine linked_of_form_zero hn (form_eq_zero_of_basis e fun i j => ?_) hb hb'
    rw [he]
    fin_cases i <;> fin_cases j
    · exact hb.iso 0
    · exact h
    · exact (hs _ _).trans h
    · exact hb.iso 1
  · have h1 := e.sum_repr (b' 0)
    rw [Fin.sum_univ_two, he] at h1
    have h2 := hb'.iso 0
    rw [← h1] at h2
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hb.iso 0,
      hb.iso 1, hs (b 1) (b 0)] at h2
    have h3 : e.repr (b' 0) 0 * e.repr (b' 0) 1 = 0 := by
      have : (e.repr (b' 0) 0 * e.repr (b' 0) 1) * B (b 0) (b 1) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right h
    rcases mul_eq_zero.1 h3 with h3 | h3
    · refine linked_of_orthogonal allLinked_one hs hn hb hb' ⟨0, Or.inl rfl⟩ ⟨0, Or.inl rfl⟩ ?_
      rw [← he, ← e.repr_apply_apply, h3]
    · refine linked_of_orthogonal allLinked_one hs hn hb hb' ⟨1, Or.inl rfl⟩ ⟨0, Or.inl rfl⟩ ?_
      rw [← he, ← e.repr_apply_apply, h3]

end

end ExactDropoutLossBarriersBetweenArbitraryDeep
