/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The loss as a quadratic function of the output weight

The first and second moments of the masked network, and the loss formula
`R(W) = d - 2 tr(V N_L) + tr(V C_L Vᵀ)` of Section 1 of the written proof, where `V` is the output weight.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open MeasureTheory ProbabilityTheory
open scoped Matrix

universe u

variable (N : Network)

/-- The masked product `Y_j = D_j W_j ⋯ D_1 W_1`. -/
def maskedPrefix (D : ∀ j : Fin N.L, Fin (N.n j) → ℝ) (W : Weights N) (j : Fin (N.L + 1)) :
    Matrix (Fin (N.dim j)) (Fin N.d) ℝ :=
  Fin.induction (motive := fun j => Matrix (Fin (N.dim j)) (Fin N.d) ℝ)
    (1 : Matrix (Fin N.d) (Fin N.d) ℝ)
    (fun j Y => (Matrix.diagonal (D j) :
      Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ) * (W.1 j * Y)) j

/-- The mean `N_j = W_j ⋯ W_1`. -/
def meanPrefix (W : Weights N) (j : Fin (N.L + 1)) : Matrix (Fin (N.dim j)) (Fin N.d) ℝ :=
  Fin.induction (motive := fun j => Matrix (Fin (N.dim j)) (Fin N.d) ℝ)
    (1 : Matrix (Fin N.d) (Fin N.d) ℝ) (fun j Y => W.1 j * Y) j

/-- The second moment `C_j`, with `C_j = P + a_j diagpart(P)` for `P = W_j C_{j-1} W_jᵀ`. -/
def secondMoment (W : Weights N) (j : Fin (N.L + 1)) : Matrix (Fin (N.dim j)) (Fin (N.dim j)) ℝ :=
  Fin.induction (motive := fun j => Matrix (Fin (N.dim j)) (Fin (N.dim j)) ℝ)
    (1 : Matrix (Fin N.d) (Fin N.d) ℝ)
    (fun j C => W.1 j * C * (W.1 j)ᵀ +
      N.a j • Matrix.diagonal (fun i => (W.1 j * C * (W.1 j)ᵀ) i i)) j

variable {N}

lemma maskedProduct_eq (D : ∀ j : Fin N.L, Fin (N.n j) → ℝ) (W : Weights N) :
    maskedProduct N D W = W.2 * maskedPrefix N D W (Fin.last N.L) := rfl

lemma maskedPrefix_succ (D : ∀ j : Fin N.L, Fin (N.n j) → ℝ) (W : Weights N) (j : Fin N.L) :
    maskedPrefix N D W j.succ = (Matrix.diagonal (D j) :
      Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ) * (W.1 j * maskedPrefix N D W j.castSucc) := rfl

lemma maskedPrefix_succ_apply (D : ∀ j : Fin N.L, Fin (N.n j) → ℝ) (W : Weights N) (j : Fin N.L)
    (i : Fin (N.n j)) (c : Fin N.d) :
    maskedPrefix N D W j.succ i c = D j i * (W.1 j * maskedPrefix N D W j.castSucc) i c :=
  Matrix.diagonal_mul _ _ _ _

lemma meanPrefix_succ (W : Weights N) (j : Fin N.L) :
    meanPrefix N W j.succ = W.1 j * meanPrefix N W j.castSucc := rfl

lemma secondMoment_succ (W : Weights N) (j : Fin N.L) :
    secondMoment N W j.succ = W.1 j * secondMoment N W j.castSucc * (W.1 j)ᵀ +
      N.a j • Matrix.diagonal (fun i => (W.1 j * secondMoment N W j.castSucc * (W.1 j)ᵀ) i i) := rfl

/-- The product up to layer `j` only depends on the masks of the layers before. -/
lemma maskedPrefix_congr (W : Weights N) (j : Fin (N.L + 1)) {D D' : ∀ j : Fin N.L, Fin (N.n j) → ℝ}
    (h : ∀ l : Fin N.L, l.val < j.val → D l = D' l) : maskedPrefix N D W j = maskedPrefix N D' W j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [maskedPrefix_succ, maskedPrefix_succ, h j (by simp),
      ih fun l hl => h l (by simp at hl ⊢; omega)]

lemma continuous_maskedPrefix (W : Weights N) (j : Fin (N.L + 1)) :
    Continuous fun D : ∀ j : Fin N.L, Fin (N.n j) → ℝ => maskedPrefix N D W j := by
  induction j using Fin.induction with
  | zero => exact continuous_const
  | succ j ih =>
    simp only [maskedPrefix_succ]
    exact (Continuous.matrix_diagonal (continuous_apply j)).matrix_mul (continuous_const.matrix_mul ih)

section

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ}

lemma IsMaskFamily.aemeasurable (hξ : IsMaskFamily N μ ξ) (j : Fin N.L) : AEMeasurable (ξ j) μ :=
  AEMeasurable.of_eval fun i => (hξ.square_integrable j i).aestronglyMeasurable.aemeasurable

/-- The masks of a layer are independent of the product of the layers before it. -/
lemma IsMaskFamily.indepFun_prefix (hξ : IsMaskFamily N μ ξ) (W : Weights N) (j : Fin N.L) :
    IndepFun (ξ j) (fun ω (i : Fin (N.n j)) (c : Fin N.d) =>
      (W.1 j * maskedPrefix N (fun l => ξ l ω) W j.castSucc) i c) μ := by
  classical
  let A : Finset (Fin N.L) := {j}
  let B : Finset (Fin N.L) := Finset.univ.filter fun l => l.val < j.val
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro l hl hl'
    simp only [A, B, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hl hl'
    rw [hl] at hl'
    exact lt_irrefl _ hl'
  have h := hξ.layers_independent.indepFun_finset₀ A B hAB hξ.aemeasurable
  let ext : (∀ l : B, Fin (N.n l) → ℝ) → ∀ l : Fin N.L, Fin (N.n l) → ℝ := fun D l =>
    if hl : l ∈ B then D ⟨l, hl⟩ else 0
  have hext : Continuous ext := by
    refine continuous_pi fun l => ?_
    by_cases hl : l ∈ B
    · simp only [ext, dite_eq_left hl]; exact continuous_apply _
    · simp only [ext, dite_eq_right hl]; exact continuous_const
  have m1 : Measurable fun D : (∀ l : A, Fin (N.n l) → ℝ) => D ⟨j, Finset.mem_singleton_self j⟩ :=
    measurable_pi_apply _
  have m2 : Measurable fun (D : ∀ l : B, Fin (N.n l) → ℝ) (i : Fin (N.n j)) (c : Fin N.d) =>
      (W.1 j * maskedPrefix N (ext D) W j.castSucc) i c := by
    have : Continuous fun D : (∀ l : B, Fin (N.n l) → ℝ) =>
        W.1 j * maskedPrefix N (ext D) W j.castSucc :=
      continuous_const.matrix_mul ((continuous_maskedPrefix W j.castSucc).comp hext)
    have : Continuous fun (D : ∀ l : B, Fin (N.n l) → ℝ) (i : Fin (N.n j)) (c : Fin N.d) =>
      (W.1 j * maskedPrefix N (ext D) W j.castSucc) i c := this
    exact this.measurable
  have h' := h.comp m1 m2
  have e : (fun ω (i : Fin (N.n j)) (c : Fin N.d) =>
      (W.1 j * maskedPrefix N (fun l => ξ l ω) W j.castSucc) i c) =
      (fun (D : ∀ l : B, Fin (N.n l) → ℝ) (i : Fin (N.n j)) (c : Fin N.d) =>
        (W.1 j * maskedPrefix N (ext D) W j.castSucc) i c) ∘ fun ω (l : B) => ξ l ω := by
    funext ω
    simp only [Function.comp]
    rw [maskedPrefix_congr W j.castSucc fun l hl => ?_]
    have hl' : l ∈ B := by simpa [B] using hl
    simp only [ext, dite_eq_left hl']
  rw [e]
  exact h'

/-- The moments of the masks in one layer. -/
lemma IsMaskFamily.integral_mul_same (hξ : IsMaskFamily N μ ξ) (j : Fin N.L) (i i' : Fin (N.n j)) :
    ∫ ω, ξ j ω i * ξ j ω i' ∂μ = 1 + if i = i' then N.a j else 0 := by
  have := hξ.isProbabilityMeasure
  by_cases h : i = i'
  · subst h
    simp only [ite_true, ← hξ.integral_sq j i, sq]
  · have h1 := (hξ.square_integrable j i).integrable one_le_two
    have h2 := (hξ.square_integrable j i').integrable one_le_two
    have h3 : Integrable (fun ω => ξ j ω i * ξ j ω i') μ :=
      (hξ.square_integrable j i).integrable_mul (hξ.square_integrable j i')
    have h5 : Integrable (fun ω => ξ j ω i + ξ j ω i') μ := h1.add h2
    have h0 := hξ.uncorrelated j i i' h
    have e : (fun ω => (ξ j ω i - 1) * (ξ j ω i' - 1)) =
        fun ω => ξ j ω i * ξ j ω i' - (ξ j ω i + ξ j ω i') + 1 := by funext ω; ring
    have h4 : Integrable (fun ω => ξ j ω i * ξ j ω i' - (ξ j ω i + ξ j ω i')) μ := h3.sub h5
    rw [e, integral_add h4 (integrable_const _), integral_sub h3 h5,
      integral_add h1 h2, hξ.mean_one, hξ.mean_one] at h0
    simp only [integral_const, probReal_univ, smul_eq_mul] at h0
    simp only [h, ite_false]
    linarith

/-- The mean `M` of a random matrix `Y` and the mean `C` of `Y Yᵀ`. -/
structure HasMoments {q r : ℕ} (μ : Measure Ω) (Y : Ω → Matrix (Fin q) (Fin r) ℝ)
    (M : Matrix (Fin q) (Fin r) ℝ) (C : Matrix (Fin q) (Fin q) ℝ) : Prop where
  memLp : ∀ i c, MemLp (fun ω => Y ω i c) 2 μ
  mean : ∀ i c, ∫ ω, Y ω i c ∂μ = M i c
  second : ∀ i i', ∑ c, ∫ ω, Y ω i c * Y ω i' c ∂μ = C i i'

lemma hasMoments_one [IsProbabilityMeasure μ] (q : ℕ) :
    HasMoments μ (fun _ => (1 : Matrix (Fin q) (Fin q) ℝ)) 1 1 := by
  refine ⟨fun i c => memLp_const _, fun i c => by simp, fun i i' => ?_⟩
  simp [Matrix.one_apply]

lemma HasMoments.mul [IsProbabilityMeasure μ] {p q r : ℕ} {Y : Ω → Matrix (Fin q) (Fin r) ℝ}
    {M : Matrix (Fin q) (Fin r) ℝ} {C : Matrix (Fin q) (Fin q) ℝ} (h : HasMoments μ Y M C)
    (A : Matrix (Fin p) (Fin q) ℝ) : HasMoments μ (fun ω => A * Y ω) (A * M) (A * C * Aᵀ) := by
  have hZ : ∀ i c, (fun ω => (A * Y ω) i c) = fun ω => ∑ k, A i k * Y ω k c := fun i c => by
    funext ω; exact Matrix.mul_apply
  refine ⟨fun i c => ?_, fun i c => ?_, fun i i' => ?_⟩
  · rw [hZ]; exact memLp_finsetSum _ fun k _ => (h.memLp k c).const_mul _
  · rw [hZ, integral_finsetSum _ fun k _ => ((h.memLp k c).integrable one_le_two).const_mul _]
    simp only [integral_const_mul, h.mean]
    rw [Matrix.mul_apply]
  · have e : ∀ c, ∫ ω, (A * Y ω) i c * (A * Y ω) i' c ∂μ = ∑ k', ∑ k, A i k * A i' k' *
        ∫ ω, Y ω k c * Y ω k' c ∂μ := by
      intro c
      have e1 : (fun ω => (A * Y ω) i c * (A * Y ω) i' c) = fun ω => ∑ k', ∑ k, A i k * A i' k' *
          (Y ω k c * Y ω k' c) := by
        funext ω
        rw [congrFun (hZ i c) ω, congrFun (hZ i' c) ω, Finset.sum_mul_sum, Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
      have hi : ∀ k k', Integrable (fun ω => A i k * A i' k' * (Y ω k c * Y ω k' c)) μ := fun k k' =>
        ((h.memLp k c).integrable_mul (h.memLp k' c)).const_mul _
      rw [e1, integral_finsetSum _ fun k' _ => integrable_finsetSum _ fun k _ => hi k k']
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [integral_finsetSum _ fun k _ => hi k k']
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    simp only [e]
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, h.second]
    ring

lemma HasMoments.mask {q r : ℕ} {Y : Ω → Matrix (Fin q) (Fin r) ℝ}
    {M : Matrix (Fin q) (Fin r) ℝ} {C : Matrix (Fin q) (Fin q) ℝ} (h : HasMoments μ Y M C)
    {η : Ω → Fin q → ℝ} {a : ℝ} (h2 : ∀ i, MemLp (fun ω => η ω i) 2 μ) (h1 : ∀ i, ∫ ω, η ω i ∂μ = 1)
    (hs : ∀ i i', ∫ ω, η ω i * η ω i' ∂μ = 1 + if i = i' then a else 0)
    (hind : IndepFun η (fun ω i c => Y ω i c) μ) :
    HasMoments μ (fun ω => Matrix.diagonal (η ω) * Y ω) M (C + a • Matrix.diagonal fun i => C i i) := by
  have hY : ∀ i c, (fun ω => (Matrix.diagonal (η ω) * Y ω) i c) = fun ω => η ω i * Y ω i c := fun i c => by
    funext ω; exact Matrix.diagonal_mul _ _ _ _
  have ment : ∀ i c, Measurable fun Z : Fin q → Fin r → ℝ => Z i c := fun i c =>
    (measurable_pi_apply c).comp (measurable_pi_apply i)
  refine ⟨fun i c => ?_, fun i c => ?_, fun i i' => ?_⟩
  · rw [hY]
    have hi : IndepFun (fun ω => η ω i ^ 2) (fun ω => Y ω i c ^ 2) μ :=
      hind.comp ((measurable_pi_apply i).pow_const 2) ((ment i c).pow_const 2)
    refine (memLp_two_iff_integrable_sq ((h2 i).aestronglyMeasurable.mul
      (h.memLp i c).aestronglyMeasurable)).2 ?_
    have := hi.integrable_mul (h2 i).integrable_sq (h.memLp i c).integrable_sq
    exact this.congr (Filter.Eventually.of_forall fun ω => by simp [mul_pow])
  · rw [hY]
    have hi : IndepFun (fun ω => η ω i) (fun ω => Y ω i c) μ :=
      hind.comp (measurable_pi_apply i) (ment i c)
    rw [hi.integral_fun_mul_eq_mul_integral (h2 i).aestronglyMeasurable
      (h.memLp i c).aestronglyMeasurable, h1, one_mul, h.mean]
  · have e : ∀ c, ∫ ω, (Matrix.diagonal (η ω) * Y ω) i c * (Matrix.diagonal (η ω) * Y ω) i' c ∂μ =
        (1 + if i = i' then a else 0) * ∫ ω, Y ω i c * Y ω i' c ∂μ := by
      intro c
      have e1 : (fun ω => (Matrix.diagonal (η ω) * Y ω) i c * (Matrix.diagonal (η ω) * Y ω) i' c) =
          fun ω => (η ω i * η ω i') * (Y ω i c * Y ω i' c) := by
        funext ω
        rw [congrFun (hY i c) ω, congrFun (hY i' c) ω]
        ring
      have hi : IndepFun (fun ω => η ω i * η ω i') (fun ω => Y ω i c * Y ω i' c) μ :=
        hind.comp ((measurable_pi_apply i).mul (measurable_pi_apply i'))
          ((ment i c).mul (ment i' c))
      rw [e1, hi.integral_fun_mul_eq_mul_integral
        ((h2 i).aestronglyMeasurable.mul (h2 i').aestronglyMeasurable)
        ((h.memLp i c).aestronglyMeasurable.mul (h.memLp i' c).aestronglyMeasurable), hs]
    simp only [e]
    rw [← Finset.mul_sum, h.second, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply]
    by_cases hii : i = i'
    · subst hii; simp; ring
    · simp [hii]

/-- The moment recursion of Section 1 of the written proof. -/
lemma IsMaskFamily.prefix_moments (hξ : IsMaskFamily N μ ξ) (W : Weights N) (j : Fin (N.L + 1)) :
    HasMoments μ (fun ω => maskedPrefix N (fun l => ξ l ω) W j) (meanPrefix N W j) (secondMoment N W j) := by
  have := hξ.isProbabilityMeasure
  induction j using Fin.induction with
  | zero => exact hasMoments_one N.d
  | succ j ih =>
    exact (ih.mul (W.1 j)).mask (hξ.square_integrable j) (hξ.mean_one j) (hξ.integral_mul_same j)
      (hξ.indepFun_prefix W j)

/-- The loss formula before the completion of the square. -/
theorem loss_eq (hξ : IsMaskFamily N μ ξ) (W : Weights N) :
    loss N μ ξ W = N.d - 2 * (W.2 * meanPrefix N W (Fin.last N.L)).trace +
      (W.2 * secondMoment N W (Fin.last N.L) * W.2ᵀ).trace := by
  have := hξ.isProbabilityMeasure
  have h : HasMoments μ (fun ω => maskedProduct N (fun l => ξ l ω) W)
      (W.2 * meanPrefix N W (Fin.last N.L)) (W.2 * secondMoment N W (Fin.last N.L) * W.2ᵀ) :=
    (hξ.prefix_moments W (Fin.last N.L)).mul W.2
  set M := W.2 * meanPrefix N W (Fin.last N.L)
  set C := W.2 * secondMoment N W (Fin.last N.L) * W.2ᵀ
  have hterm : ∀ i c, Integrable (fun ω => (maskedProduct N (fun j => ξ j ω) W i c -
      (1 : Matrix (Fin N.d) (Fin N.d) ℝ) i c) ^ 2) μ := fun i c =>
    ((h.memLp i c).sub (memLp_const _)).integrable_sq
  have hval : ∀ i c, ∫ ω, (maskedProduct N (fun j => ξ j ω) W i c -
      (1 : Matrix (Fin N.d) (Fin N.d) ℝ) i c) ^ 2 ∂μ =
      ∫ ω, maskedProduct N (fun l => ξ l ω) W i c * maskedProduct N (fun l => ξ l ω) W i c ∂μ -
        2 * (1 : Matrix (Fin N.d) (Fin N.d) ℝ) i c * M i c +
        (1 : Matrix (Fin N.d) (Fin N.d) ℝ) i c ^ 2 := fun i c => by
    have e : (fun ω => (maskedProduct N (fun j => ξ j ω) W i c -
        (1 : Matrix (Fin N.d) (Fin N.d) ℝ) i c) ^ 2) = fun ω =>
        maskedProduct N (fun l => ξ l ω) W i c * maskedProduct N (fun l => ξ l ω) W i c -
          2 * (1 : Matrix (Fin N.d) (Fin N.d) ℝ) i c * maskedProduct N (fun l => ξ l ω) W i c +
          (1 : Matrix (Fin N.d) (Fin N.d) ℝ) i c ^ 2 := by funext ω; ring
    have i1 : Integrable (fun ω => maskedProduct N (fun l => ξ l ω) W i c *
      maskedProduct N (fun l => ξ l ω) W i c) μ := (h.memLp i c).integrable_mul (h.memLp i c)
    have i2 := ((h.memLp i c).integrable one_le_two).const_mul
      (2 * (1 : Matrix (Fin N.d) (Fin N.d) ℝ) i c)
    have i3 : Integrable (fun ω => maskedProduct N (fun l => ξ l ω) W i c *
      maskedProduct N (fun l => ξ l ω) W i c -
        2 * (1 : Matrix (Fin N.d) (Fin N.d) ℝ) i c * maskedProduct N (fun l => ξ l ω) W i c) μ := i1.sub i2
    rw [e, integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul, h.mean]
    simp
  rw [loss, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun c _ => hterm i c]
  simp only [integral_finsetSum _ fun c _ => hterm _ c, hval, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h.second]
  have t1 : ∀ i : Fin N.d, ∑ c, 2 * (1 : Matrix (Fin N.d) (Fin N.d) ℝ) i c * M i c = 2 * M i i := by
    intro i
    rw [Finset.sum_eq_single i (fun c _ hc => by simp [Matrix.one_apply_ne hc.symm]) (by simp)]
    simp
  have t2 : ∀ i : Fin N.d, ∑ c, (1 : Matrix (Fin N.d) (Fin N.d) ℝ) i c ^ 2 = 1 := by
    intro i
    rw [Finset.sum_eq_single i (fun c _ hc => by simp [Matrix.one_apply_ne hc.symm]) (by simp)]
    simp
  simp only [t1, t2, ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply]
  simp
  ring

end

end ExactDropoutLossBarriersBetweenArbitraryDeep
