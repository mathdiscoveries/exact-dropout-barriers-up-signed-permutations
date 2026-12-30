/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Rotate
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The channels of a tuple that no path improves

If a tuple has unit rows and no path improves it, then right singular vectors of the product `Z = T_L ⋯ T_1`
with nonzero singular value are carried through all layers as channels with positive values, and the gains of
these channels add up to the whole gain. For local maxima this replaces the alignment lemma of Section 2 of the
written proof.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set
open scoped Matrix InnerProductSpace

section plain

variable {n r : ℕ}

lemma toLp_inner (a b : Fin n → ℝ) : ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ = ∑ c, a c * b c := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- The matrix with the columns `v`. -/
def columns (v : Fin r → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun c i => v i c

lemma columns_orth {v : Fin r → EuclideanSpace ℝ (Fin n)} (h : Orthonormal ℝ v) :
    (columns v)ᵀ * columns v = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.1 h i k]
  exact (toLp_inner (v i).ofLp (v k).ofLp).symm

lemma columns_eigen {H : Matrix (Fin n) (Fin n) ℝ} {v : Fin r → EuclideanSpace ℝ (Fin n)} {l : Fin r → ℝ}
    (h : ∀ i, Matrix.toEuclideanLin H (v i) = l i • v i) : H * columns v = columns v * Matrix.diagonal l := by
  ext c i
  have := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w c) (h i)
  simp only [PiLp.smul_apply, smul_eq_mul] at this
  rw [Matrix.mul_diagonal, mul_comm]
  exact this

lemma isSymmetric_toEuclideanLin {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) :
    (Matrix.toEuclideanLin H).IsSymmetric := by
  refine Matrix.isSymmetric_toEuclideanLin_iff.2 ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hH]

/-- A symmetric matrix is a multiple of the identity on an eigenspace of `H`, if it commutes with `H` and
its orthonormal eigenvectors there have equal eigenvalues. -/
lemma scalar_on_eigenspace {H X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ = X) (hc : H * X = X * H) (ζ : ℝ)
    (h : ∀ (V : Matrix (Fin n) (Fin 2) ℝ) (ξ : Fin 2 → ℝ), Vᵀ * V = 1 →
      H * V = V * Matrix.diagonal (fun _ => ζ) → X * V = V * Matrix.diagonal ξ → ξ 0 = ξ 1) :
    ∃ ξ : ℝ, ∀ v : EuclideanSpace ℝ (Fin n), Matrix.toEuclideanLin H v = ζ • v →
      Matrix.toEuclideanLin X v = ξ • v := by
  let F := Module.End.eigenspace (Matrix.toEuclideanLin H) ζ
  have hF : ∀ v, v ∈ F ↔ Matrix.toEuclideanLin H v = ζ • v := fun v => Module.End.mem_eigenspace_iff
  have hcomm : ∀ v, Matrix.toEuclideanLin H (Matrix.toEuclideanLin X v) =
      Matrix.toEuclideanLin X (Matrix.toEuclideanLin H v) := by
    intro v
    change WithLp.toLp 2 (H.mulVec (X.mulVec v.ofLp)) = WithLp.toLp 2 (X.mulVec (H.mulVec v.ofLp))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc]
  have hinv : ∀ v ∈ F, Matrix.toEuclideanLin X v ∈ F := by
    intro v hv
    rw [hF] at hv ⊢
    rw [hcomm, hv, map_smul]
  have hT := (isSymmetric_toEuclideanLin hX).restrict_invariant hinv
  let b := hT.eigenvectorBasis rfl
  have hb : ∀ i, Matrix.toEuclideanLin X (b i : EuclideanSpace ℝ (Fin n)) = hT.eigenvalues rfl i • (b i : _) :=
    fun i => congrArg Subtype.val (hT.apply_eigenvectorBasis rfl i)
  have heq : ∀ i k, hT.eigenvalues rfl i = hT.eigenvalues rfl k := by
    intro i k
    by_cases hik : i = k
    · rw [hik]
    let v : Fin 2 → EuclideanSpace ℝ (Fin n) := fun a => (b (![i, k] a) : EuclideanSpace ℝ (Fin n))
    have hinj : Function.Injective ![i, k] := by
      intro a c; fin_cases a <;> fin_cases c <;> simp [hik, Ne.symm hik]
    have hv : Orthonormal ℝ v :=
      (b.orthonormal.comp_linearIsometry F.subtypeₗᵢ).comp _ hinj
    exact h (columns v) (fun a => hT.eigenvalues rfl (![i, k] a)) (columns_orth hv)
      (columns_eigen fun a => (hF _).1 (b (![i, k] a)).2) (columns_eigen fun a => hb _)
  by_cases hne : Nonempty (Fin (Module.finrank ℝ F))
  · obtain ⟨i0⟩ := hne
    refine ⟨hT.eigenvalues rfl i0, fun v hv => ?_⟩
    have h1 : (Matrix.toEuclideanLin X).restrict hinv = hT.eigenvalues rfl i0 • LinearMap.id := by
      refine b.toBasis.ext fun i => ?_
      rw [b.coe_toBasis, LinearMap.smul_apply, LinearMap.id_apply, ← heq i i0]
      exact hT.apply_eigenvectorBasis rfl i
    exact congrArg Subtype.val (LinearMap.congr_fun h1 ⟨v, (hF v).2 hv⟩)
  · refine ⟨0, fun v hv => ?_⟩
    have h1 : Module.finrank ℝ F = 0 := by
      by_contra h0; exact hne ⟨⟨0, Nat.pos_of_ne_zero h0⟩⟩
    have h2 : v ∈ F := (hF v).2 hv
    rw [Submodule.finrank_eq_zero.1 h1, Submodule.mem_bot] at h2
    rw [h2, map_zero, smul_zero]

end plain

variable {N : Network}

/-- The matrix `X = Rᵀ R` of the earlier factors at the input. -/
noncomputable def inputGram (A : HiddenTuple N) (m : Fin (N.L + 1)) : Matrix (Fin N.d) (Fin N.d) ℝ :=
  (transferPrefix N A m)ᵀ * transferPrefix N A m

/-- The matrix `H = Zᵀ Z`. -/
noncomputable def fullGram (A : HiddenTuple N) : Matrix (Fin N.d) (Fin N.d) ℝ :=
  (fullTransfer N A)ᵀ * fullTransfer N A

lemma fullGram_eq (A : HiddenTuple N) (m : Fin (N.L + 1)) :
    fullGram A = (transferPrefix N A m)ᵀ * laterGram A m * transferPrefix N A m := by
  rw [fullGram, ← suffix_mul_prefix A m, laterGram, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

section spans

variable {A : HiddenTuple N} {r : ℕ} {V : Matrix (Fin N.d) (Fin r) ℝ} {ζ ξ : Fin r → ℝ}

/-- The later factors act on the images of joint eigenvectors. -/
lemma later_mul {m : Fin (N.L + 1)} (hc : earlierGram A m * laterGram A m = laterGram A m * earlierGram A m)
    (hH : fullGram A * V = V * Matrix.diagonal ζ) (hX : inputGram A m * V = V * Matrix.diagonal ξ)
    (hξ : ∀ i, 0 < ξ i) :
    laterGram A m * (transferPrefix N A m * V) =
      transferPrefix N A m * V * Matrix.diagonal fun i => ζ i / ξ i := by
  have h1 : laterGram A m * (transferPrefix N A m * V) * Matrix.diagonal ξ =
      transferPrefix N A m * V * Matrix.diagonal ζ := by
    calc _ = laterGram A m * (transferPrefix N A m * (V * Matrix.diagonal ξ)) := by
          simp only [Matrix.mul_assoc]
      _ = laterGram A m * earlierGram A m * (transferPrefix N A m * V) := by
          rw [← hX, inputGram, earlierGram]; simp only [Matrix.mul_assoc]
      _ = transferPrefix N A m * (fullGram A * V) := by
          rw [← hc, fullGram_eq A m, earlierGram]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hH, Matrix.mul_assoc]
  have h2 : Matrix.diagonal ξ * Matrix.diagonal (fun i => (ξ i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hξ i).ne'
  have h3 := congrArg (fun Y => Y * Matrix.diagonal fun i => (ξ i)⁻¹) h1
  simp only [Matrix.mul_assoc, h2, Matrix.mul_one, Matrix.diagonal_mul_diagonal] at h3
  rw [Matrix.mul_assoc, h3]
  simp only [div_eq_mul_inv]

/-- The normalized images of joint eigenvectors in the layer `m`. -/
noncomputable def images (A : HiddenTuple N) (V : Matrix (Fin N.d) (Fin r) ℝ) (ξ : Fin r → ℝ)
    (m : Fin (N.L + 1)) : Matrix (Fin (N.dim m)) (Fin r) ℝ :=
  transferPrefix N A m * V * Matrix.diagonal fun i => (√(ξ i))⁻¹

lemma images_orth {m : Fin (N.L + 1)} (hV : Vᵀ * V = 1) (hX : inputGram A m * V = V * Matrix.diagonal ξ)
    (hξ : ∀ i, 0 < ξ i) : (images A V ξ m)ᵀ * images A V ξ m = 1 := by
  have e : (images A V ξ m)ᵀ * images A V ξ m = Matrix.diagonal (fun i => (√(ξ i))⁻¹) *
      (Vᵀ * (inputGram A m * V)) * Matrix.diagonal (fun i => (√(ξ i))⁻¹) := by
    rw [images, inputGram, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc]
  rw [e, hX, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i
  have := Real.sqrt_pos.2 (hξ i)
  have h2 := Real.mul_self_sqrt (hξ i).le
  field_simp
  rw [sq, h2]

lemma mul_images {m : Fin (N.L + 1)} {Y : Matrix (Fin (N.dim m)) (Fin (N.dim m)) ℝ} {β : Fin r → ℝ}
    (h : Y * (transferPrefix N A m * V) = transferPrefix N A m * V * Matrix.diagonal β) :
    Y * images A V ξ m = images A V ξ m * Matrix.diagonal β := by
  rw [images, ← Matrix.mul_assoc, h, Matrix.mul_assoc (transferPrefix N A m * V),
    Matrix.mul_assoc (transferPrefix N A m * V), Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 2; funext i; exact mul_comm _ _

lemma earlier_mul {m : Fin (N.L + 1)} (hX : inputGram A m * V = V * Matrix.diagonal ξ) :
    earlierGram A m * (transferPrefix N A m * V) = transferPrefix N A m * V * Matrix.diagonal ξ := by
  rw [Matrix.mul_assoc _ V, ← hX, earlierGram, inputGram]
  simp only [Matrix.mul_assoc]

/-- The eigenvalue of `X` is positive where that of `H` is not zero. -/
lemma inputGram_eigen_pos {m : Fin (N.L + 1)} (hV : Vᵀ * V = 1) (hH : fullGram A * V = V * Matrix.diagonal ζ)
    (hX : inputGram A m * V = V * Matrix.diagonal ξ) {i : Fin r} (hζ : ζ i ≠ 0) : 0 < ξ i := by
  have h1 : (transferPrefix N A m * V)ᵀ * (transferPrefix N A m * V) = Matrix.diagonal ξ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ V, ← inputGram, hX, ← Matrix.mul_assoc,
      hV, Matrix.one_mul]
  have h2 := congrFun (congrFun h1 i) i
  rw [Matrix.mul_apply, Matrix.diagonal_apply_eq] at h2
  have h3 : 0 ≤ ξ i := by rw [← h2]; exact Finset.sum_nonneg fun c _ => mul_self_nonneg _
  refine lt_of_le_of_ne h3 fun h0 => hζ ?_
  rw [← h0] at h2
  have h4 : ∀ c, (transferPrefix N A m * V) c i = 0 := fun c =>
    mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg _).1 h2 c
      (Finset.mem_univ c))
  have h5 : Vᵀ * (fullGram A * V) = Matrix.diagonal ζ := by rw [hH, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have h6 := congrFun (congrFun h5 i) i
  rw [Matrix.diagonal_apply_eq, fullGram_eq A m,
    show Vᵀ * ((transferPrefix N A m)ᵀ * laterGram A m * transferPrefix N A m * V) =
      Vᵀ * (transferPrefix N A m)ᵀ * laterGram A m * (transferPrefix N A m * V) by
      simp only [Matrix.mul_assoc], Matrix.mul_apply] at h6
  rw [← h6]
  exact Finset.sum_eq_zero fun c _ => by rw [h4 c, mul_zero]

end spans

/-- `X` is a multiple of the identity on every eigenspace of `H` with nonzero eigenvalue. -/
lemma inputGram_scalar {A : HiddenTuple N} (hA : UnitRowTuple N A) (h : ¬ Improvable A) (m : Fin (N.L + 1))
    {ζ : ℝ} (hζ : ζ ≠ 0) : ∃ ξ : ℝ, ∀ v : EuclideanSpace ℝ (Fin N.d),
      Matrix.toEuclideanLin (fullGram A) v = ζ • v → Matrix.toEuclideanLin (inputGram A m) v = ξ • v := by
  have hcomm := gram_commute hA h m
  refine scalar_on_eigenspace (by rw [inputGram, Matrix.transpose_mul, Matrix.transpose_transpose]) ?_ ζ ?_
  · calc fullGram A * inputGram A m = (transferPrefix N A m)ᵀ * (laterGram A m * earlierGram A m) *
          transferPrefix N A m := by rw [fullGram_eq A m, inputGram, earlierGram]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hcomm, fullGram_eq A m, inputGram, earlierGram]; simp only [Matrix.mul_assoc]
  · intro V ξ hV hH hX
    have hξ : ∀ i, 0 < ξ i := fun i => inputGram_eigen_pos hV hH hX hζ
    have h1 := gram_ordered hA h m (images_orth hV hX hξ) (mul_images (later_mul hcomm hH hX hξ))
      (mul_images (earlier_mul hX))
    have h2 : (ζ / ξ 0 - ζ / ξ 1) * (ξ 0 - ξ 1) = -(ζ * (ξ 0 - ξ 1) ^ 2 / (ξ 0 * ξ 1)) := by
      have := (hξ 0).ne'
      have := (hξ 1).ne'
      field_simp
      ring
    have h3 : 0 < ζ := by
      have h4 : Vᵀ * (fullGram A * V) = Matrix.diagonal fun _ => ζ := by
        rw [hH, ← Matrix.mul_assoc, hV, Matrix.one_mul]
      have h5 := congrFun (congrFun h4 0) 0
      rw [Matrix.diagonal_apply_eq, fullGram, show Vᵀ * ((fullTransfer N A)ᵀ * fullTransfer N A * V) =
        (fullTransfer N A * V)ᵀ * (fullTransfer N A * V) by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc], Matrix.mul_apply] at h5
      refine lt_of_le_of_ne ?_ hζ.symm
      rw [← h5]; exact Finset.sum_nonneg fun c _ => mul_self_nonneg _
    rw [h2] at h1
    by_contra hne
    have h6 : 0 < ζ * (ξ 0 - ξ 1) ^ 2 / (ξ 0 * ξ 1) :=
      div_pos (mul_pos h3 (by have := sub_ne_zero.2 hne; positivity)) (mul_pos (hξ 0) (hξ 1))
    linarith

section back

variable {m n r : ℕ}

lemma shift_eq {a t : ℝ} (h : 1 - t ≠ 0) : a * t / (1 - t) = a / (1 - t) - a := by
  field_simp
  ring

/-- From singular vectors of the factor `T` to those of `A`. -/
lemma exists_eigen_of_transfer {a : ℝ} (ha : 0 < a) {A : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} {τ : Fin r → ℝ} (hU : Uᵀ * U = 1) (hτ : ∀ i, 0 < τ i)
    (h1 : transfer a A * V = U * Matrix.diagonal τ) (h2 : (transfer a A)ᵀ * U = V * Matrix.diagonal τ) :
    ∃ x : Fin r → ℝ, (∀ i, 0 < x i) ∧ A * V = U * Matrix.diagonal (fun i => √(x i)) ∧
      Aᵀ * U = V * Matrix.diagonal fun i => √(x i) := by
  set J := gramRoot a A
  have hJ : IsUnit J.det := isUnit_gramRoot_det ha A
  have hJT : Jᵀ = J := gramRoot_transpose a A
  have hA : J * transfer a A = A := gramRoot_mul_transfer ha A
  have hJ2 : J * J = A * Aᵀ + a • (1 : Matrix (Fin m) (Fin m) ℝ) := gramRoot_mul_self ha A
  have hTT : transfer a A * (transfer a A)ᵀ * U = U * Matrix.diagonal fun i => τ i * τ i := by
    rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  -- the identity `T Tᵀ + a J⁻² = 1`
  have hI : transfer a A * (transfer a A)ᵀ + a • (J⁻¹ * J⁻¹) = 1 := by
    have e1 : transfer a A * (transfer a A)ᵀ = J⁻¹ * (A * Aᵀ) * J⁻¹ := by
      rw [transfer, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hJT]; simp only [Matrix.mul_assoc]; rfl
    have e2 : A * Aᵀ = J * J - a • (1 : Matrix (Fin m) (Fin m) ℝ) := by rw [hJ2, add_sub_cancel_right]
    rw [e1, e2, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc J⁻¹ J, Matrix.nonsing_inv_mul _ hJ,
      Matrix.one_mul, Matrix.mul_nonsing_inv _ hJ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      sub_add_cancel]
  have hinv : J⁻¹ * J⁻¹ * U = U * Matrix.diagonal fun i => (1 - τ i * τ i) / a := by
    have h3 := congrArg (fun X => X * U) hI
    simp only [Matrix.add_mul, Matrix.one_mul, hTT, Matrix.smul_mul] at h3
    ext c i
    have h4 := congrFun (congrFun h3 c) i
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at h4
    rw [Matrix.mul_diagonal, mul_div_assoc', eq_div_iff ha.ne']
    linarith
  have hlt : ∀ i, 0 < 1 - τ i * τ i := by
    intro i
    have h3 : (J⁻¹ * U)ᵀ * (J⁻¹ * U) = Matrix.diagonal fun i => (1 - τ i * τ i) / a := by
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hJT, Matrix.mul_assoc, ← Matrix.mul_assoc J⁻¹,
        hinv, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    have h4 := congrFun (congrFun h3 i) i
    rw [Matrix.mul_apply, Matrix.diagonal_apply_eq] at h4
    have h5 : 0 ≤ (1 - τ i * τ i) / a := by rw [← h4]; exact Finset.sum_nonneg fun c _ => mul_self_nonneg _
    have h6 : (1 - τ i * τ i) / a ≠ 0 := by
      intro h0
      rw [h0] at h4
      have h7 : ∀ c, (J⁻¹ * U) c i = 0 := fun c =>
        mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg _).1 h4 c
          (Finset.mem_univ c))
      have h8 : U = J * (J⁻¹ * U) := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJ, Matrix.one_mul]
      have h9 : ∀ c, U c i = 0 := fun c => by
        rw [h8, Matrix.mul_apply]; exact Finset.sum_eq_zero fun e _ => by rw [h7 e, mul_zero]
      have h10 := congrFun (congrFun hU i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h10
      simp [h9] at h10
    exact (div_pos_iff_of_pos_right ha).1 (lt_of_le_of_ne h5 (Ne.symm h6))
  have hgram : A * Aᵀ * U = U * Matrix.diagonal fun i => a * (τ i * τ i) / (1 - τ i * τ i) := by
    have h3 : J * J * U = U * Matrix.diagonal fun i => a / (1 - τ i * τ i) := by
      have e1 : J * J * (J⁻¹ * J⁻¹ * U) = U := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc J, ← Matrix.mul_assoc J J⁻¹, Matrix.mul_nonsing_inv _ hJ,
          Matrix.one_mul, Matrix.mul_nonsing_inv _ hJ, Matrix.one_mul]
      rw [hinv, ← Matrix.mul_assoc] at e1
      have e2 := congrArg (fun X => X * Matrix.diagonal fun i => a / (1 - τ i * τ i)) e1
      simp only [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal] at e2
      rw [← e2, Matrix.mul_assoc]
      have : (Matrix.diagonal fun i => (1 - τ i * τ i) / a * (a / (1 - τ i * τ i))) =
          (1 : Matrix (Fin r) (Fin r) ℝ) := by
        rw [← Matrix.diagonal_one]; congr 1; funext i
        exact div_mul_div_cancel₀' (hlt i).ne' _ _ |>.trans (div_self ha.ne')
      rw [this, Matrix.mul_one]
    rw [hJ2, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h3
    ext c i
    have h4 := congrFun (congrFun h3 c) i
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at h4
    rw [Matrix.mul_diagonal]
    have : a * (τ i * τ i) / (1 - τ i * τ i) = a / (1 - τ i * τ i) - a := by
      exact shift_eq (hlt i).ne'
    rw [this, mul_sub, ← h4]; ring
  set x : Fin r → ℝ := fun i => a * (τ i * τ i) / (1 - τ i * τ i)
  have hx : ∀ i, 0 < x i := fun i => div_pos (mul_pos ha (mul_pos (hτ i) (hτ i))) (hlt i)
  have hJU := gramRoot_mul_of_eigen ha (fun i => (hx i).le) hgram
  have hxt : ∀ i, √(x i + a) * τ i = √(x i) := by
    intro i
    have h3 : x i = (x i + a) * (τ i * τ i) := by
      simp only [x]
      rw [shift_eq (hlt i).ne', sub_add_cancel, ← shift_eq (hlt i).ne', mul_div_right_comm]
    rw [← Real.sqrt_mul_self (hτ i).le, ← Real.sqrt_mul (by linarith [hx i]), ← h3]
  refine ⟨x, hx, ?_, ?_⟩
  · rw [← hA, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, hJU, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    simp only [hxt]
  · rw [← hA, Matrix.transpose_mul, hJT, Matrix.mul_assoc, hJU, ← Matrix.mul_assoc, h2, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal]
    simp only [mul_comm (τ _), hxt]

end back

/-- **The channels.** A tuple with unit rows that no path improves has channels which make up the whole gain. -/
theorem exists_channels {A : HiddenTuple N} (hA : UnitRowTuple N A) (h : ¬ Improvable A) :
    ∃ (r : ℕ) (U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ) (x : Fin r → Fin N.L → ℝ),
      Channels A U x ∧ (∀ i j, 0 < x i j) ∧ tupleGain N A = ∑ i, gain N (x i) := by
  classical
  have hHT : (fullGram A)ᵀ = fullGram A := by rw [fullGram, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hT := isSymmetric_toEuclideanLin hHT
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin N.d)) = N.d := by simp
  let b := hT.eigenvectorBasis hd
  let l := hT.eigenvalues hd
  have hb : ∀ i, Matrix.toEuclideanLin (fullGram A) (b i) = l i • b i := hT.apply_eigenvectorBasis hd
  let s : Finset (Fin N.d) := {i | l i ≠ 0}
  let e : Fin s.card → Fin N.d := fun k => (s.equivFin.symm k : Fin N.d)
  have he : Function.Injective e := Subtype.val_injective.comp s.equivFin.symm.injective
  have hle : ∀ k, l (e k) ≠ 0 := fun k => (Finset.mem_filter.1 (s.equivFin.symm k).2).2
  let V : Matrix (Fin N.d) (Fin s.card) ℝ := columns fun k => b (e k)
  have hV : Vᵀ * V = 1 := columns_orth (b.orthonormal.comp e he)
  have hH : fullGram A * V = V * Matrix.diagonal fun k => l (e k) := columns_eigen fun k => hb _
  choose ξ hξ using fun (m : Fin (N.L + 1)) (k : Fin s.card) => inputGram_scalar hA h m (hle k)
  have hX : ∀ m, inputGram A m * V = V * Matrix.diagonal (ξ m) := fun m =>
    columns_eigen fun k => hξ m k _ (hb _)
  have hpos : ∀ m k, 0 < ξ m k := fun m k => inputGram_eigen_pos hV hH (hX m) (hle k)
  let U := fun m => images A V (ξ m) m
  have hU : ∀ m, (U m)ᵀ * U m = 1 := fun m => images_orth hV (hX m) (hpos m)
  let τ : Fin N.L → Fin s.card → ℝ := fun j k => √(ξ j.succ k) * (√(ξ j.castSucc k))⁻¹
  have hsq : ∀ m k, 0 < √(ξ m k) := fun m k => Real.sqrt_pos.2 (hpos m k)
  have hτ : ∀ j k, 0 < τ j k := fun j k => mul_pos (hsq _ _) (inv_pos.2 (hsq _ _))
  have h1 : ∀ j, transfer (N.a j) (A j) * U j.castSucc = U j.succ * Matrix.diagonal (τ j) := by
    intro j
    change transfer (N.a j) (A j) * (transferPrefix N A j.castSucc * V * _) = transferPrefix N A j.succ * V * _ * _
    rw [transferPrefix_succ, Matrix.mul_assoc _ (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
    congr 4; funext k
    simp only [τ]
    rw [← mul_assoc, inv_mul_cancel₀ (hsq _ _).ne', one_mul]
  have h2 : ∀ j, (transfer (N.a j) (A j))ᵀ * U j.succ = U j.castSucc * Matrix.diagonal (τ j) := by
    intro j
    have e1 := later_mul (gram_commute hA h j.succ) hH (hX j.succ) (hpos _)
    have e2 := later_mul (gram_commute hA h j.castSucc) hH (hX j.castSucc) (hpos _)
    have e3 : (transfer (N.a j) (A j))ᵀ * (laterGram A j.succ * (transferPrefix N A j.succ * V)) =
        laterGram A j.castSucc * (transferPrefix N A j.castSucc * V) := by
      rw [laterGram, laterGram, transferSuffix_castSucc, transferPrefix_succ, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [e1, e2, ← Matrix.mul_assoc] at e3
    have e4 := congrArg (fun Y => Y * Matrix.diagonal fun k => (l (e k))⁻¹ * ξ j.succ k * (√(ξ j.succ k))⁻¹) e3
    simp only [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal] at e4
    change (transfer (N.a j) (A j))ᵀ * (transferPrefix N A j.succ * V * _) =
      transferPrefix N A j.castSucc * V * _ * _
    simp only [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have e5 : (fun k => l (e k) / ξ j.succ k * ((l (e k))⁻¹ * ξ j.succ k * (√(ξ j.succ k))⁻¹)) =
        fun k => (√(ξ j.succ k))⁻¹ := by
      funext k
      have := hle k
      have := (hpos j.succ k).ne'
      field_simp
    have e6 : (fun k => l (e k) / ξ j.castSucc k * ((l (e k))⁻¹ * ξ j.succ k * (√(ξ j.succ k))⁻¹)) =
        fun k => (√(ξ j.castSucc k))⁻¹ * τ j k := by
      funext k
      have h3 := hle k
      have h4 := (hpos j.castSucc k).ne'
      have h5 := (hsq j.succ k).ne'
      have h6 := (hsq j.castSucc k).ne'
      have h7 := Real.mul_self_sqrt (hpos j.succ k).le
      have h8 := Real.mul_self_sqrt (hpos j.castSucc k).le
      simp only [τ]
      field_simp
      rw [sq, sq, h7, h8, mul_comm]
    rw [e5, e6] at e4
    exact e4
  choose x hx h3 h4 using fun j => exists_eigen_of_transfer (N.a_pos j) (hU j.succ) (hτ j) (h1 j) (h2 j)
  have hc : Channels A U fun k j => x j k := ⟨hU, fun k j => (hx j k).le, h3, h4⟩
  refine ⟨_, U, _, hc, fun k j => hx j k, ?_⟩
  -- the channels carry the whole trace of `H`
  have h5 : tupleGain N A = ∑ i, l i := by
    have e1 : (fullGram A).trace = ∑ i, l i := by
      have h6 := columns_orth b.orthonormal
      have h7 := columns_eigen hb
      rw [← Matrix.mul_one (fullGram A), ← mul_eq_one_comm.1 h6, ← Matrix.mul_assoc, h7, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, h6, Matrix.one_mul, Matrix.trace_diagonal]
    exact e1
  have h6 : ∑ k, l (e k) = ∑ i, l i := by
    have e1 : ∑ i ∈ s, l i = ∑ i, l i := Finset.sum_filter_ne_zero _
    rw [← e1, ← Finset.sum_coe_sort s, ← s.equivFin.symm.sum_comp]
  have h7 : atInput U = V := by
    have e1 : ξ 0 = fun _ => 1 := by
      have e2 : Vᵀ * (inputGram A 0 * V) = Matrix.diagonal (ξ 0) := by
        rw [hX, ← Matrix.mul_assoc, hV, Matrix.one_mul]
      have e3 : inputGram A 0 = 1 := by
        exact (by simp : (1 : Matrix (Fin N.d) (Fin N.d) ℝ)ᵀ * (1 : Matrix (Fin N.d) (Fin N.d) ℝ) = 1)
      rw [e3, Matrix.one_mul, hV] at e2
      funext k
      have := congrFun (congrFun e2 k) k
      rw [Matrix.one_apply_eq, Matrix.diagonal_apply_eq] at this
      exact this.symm
    change (1 : Matrix (Fin N.d) (Fin N.d) ℝ) * V * Matrix.diagonal (fun i => (√(ξ 0 i))⁻¹) = V
    rw [e1]; simp
  rw [h5, ← h6, ← hc.trace_image, h7, Matrix.trace_mul_comm, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ V, ← fullGram, hH, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.trace_diagonal]

end ExactDropoutLossBarriersBetweenArbitraryDeep
