/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Basic
public import ExactDropoutLossBarriersBetweenArbitraryDeep.TestNetwork
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Weight tuples of the test network

The tuple with identity matrices in the hidden layers and `c` times the identity at the output, and the
tuple with all hidden entries `1` and output `0`. Their losses and singular values are explicit. The file
also has tuples of the families `E_r` for some networks.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder

universe u

/-- The matrix with entries `1` on the diagonal and `0` elsewhere, for any two sizes. -/
def eyeMatrix (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i k => if (i : ℕ) = (k : ℕ) then 1 else 0

lemma eyeMatrix_self (n : ℕ) : eyeMatrix n n = 1 := by
  ext i k
  simp [eyeMatrix, Matrix.one_apply, Fin.ext_iff]

/-- Hidden weights with ones on the diagonal, and the output weight `c I`. -/
def eyeTuple (N : Network) (c : ℝ) : Weights N :=
  (fun _ => eyeMatrix _ _, c • eyeMatrix _ _)

/-- Hidden weights with all entries `1`, and the output weight `0`. -/
def onesTuple (N : Network) : Weights N := (fun _ => Matrix.of fun _ _ => 1, 0)

/-- The first hidden weight of a tuple of the test network, as a matrix of size `2 × 2`. -/
def hidden0 (W : Weights testNetwork) : Matrix (Fin 2) (Fin 2) ℝ := W.1 (0 : Fin 2)

/-- The second hidden weight. -/
def hidden1 (W : Weights testNetwork) : Matrix (Fin 2) (Fin 2) ℝ := W.1 (1 : Fin 2)

/-- The output weight. -/
def output (W : Weights testNetwork) : Matrix (Fin 2) (Fin 2) ℝ := W.2

lemma hidden0_eyeTuple (c : ℝ) : hidden0 (eyeTuple testNetwork c) = 1 := eyeMatrix_self 2

lemma hidden1_eyeTuple (c : ℝ) : hidden1 (eyeTuple testNetwork c) = 1 := eyeMatrix_self 2

lemma output_eyeTuple (c : ℝ) : output (eyeTuple testNetwork c) = c • 1 :=
  congrArg (c • ·) (eyeMatrix_self 2)

/-- The masked product of the test network, as a matrix of size `2 × 2`. -/
def product (D : ∀ j : Fin testNetwork.L, Fin (testNetwork.n j) → ℝ) (W : Weights testNetwork) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  output W * (Matrix.diagonal (fun i : Fin 2 => D (1 : Fin 2) i) *
    (hidden1 W * (Matrix.diagonal (fun i : Fin 2 => D (0 : Fin 2) i) * (hidden0 W * 1))))

lemma maskedProduct_test (D : ∀ j : Fin testNetwork.L, Fin (testNetwork.n j) → ℝ)
    (W : Weights testNetwork) : maskedProduct testNetwork D W = product D W := rfl

lemma product_eyeTuple (D : ∀ j : Fin testNetwork.L, Fin (testNetwork.n j) → ℝ) (c : ℝ) :
    product D (eyeTuple testNetwork c) =
      Matrix.diagonal fun i : Fin 2 => c * (D (1 : Fin 2) i * D (0 : Fin 2) i) := by
  rw [product, output_eyeTuple, hidden0_eyeTuple, hidden1_eyeTuple, mul_one, mul_one,
    one_mul, Matrix.diagonal_mul_diagonal, smul_mul_assoc, one_mul]
  ext i k
  simp [Matrix.diagonal_apply]

section Loss

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : ∀ j : Fin testNetwork.L, Ω → Fin (testNetwork.n j) → ℝ}

lemma loss_test (W : Weights testNetwork) : loss testNetwork μ ξ W =
    ∫ ω, ∑ i : Fin 2, ∑ k : Fin 2,
      (product (fun j => ξ j ω) W i k - (1 : Matrix (Fin 2) (Fin 2) ℝ) i k) ^ 2 ∂μ := rfl

lemma loss_eyeTuple (hξ : IsMaskFamily testNetwork μ ξ) (c : ℝ) :
    loss testNetwork μ ξ (eyeTuple testNetwork c) = 2 * (49 / 9 * c ^ 2 - 2 * c + 1) := by
  have := hξ.isProbabilityMeasure
  have hij : (1 : Fin 2) ≠ 0 := by decide
  have key : ∀ i : Fin 2,
      Integrable (fun ω => (c * (ξ (1 : Fin 2) ω i * ξ (0 : Fin 2) ω i) - 1) ^ 2) μ ∧
      ∫ ω, (c * (ξ (1 : Fin 2) ω i * ξ (0 : Fin 2) ω i) - 1) ^ 2 ∂μ =
        49 / 9 * c ^ 2 - 2 * c + 1 := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := hξ.integral_mul (j := (1 : Fin 2)) (j' := (0 : Fin 2)) hij i i
    have e : (fun ω => (c * (ξ (1 : Fin 2) ω i * ξ (0 : Fin 2) ω i) - 1) ^ 2) =
        fun ω => c ^ 2 * (ξ (1 : Fin 2) ω i ^ 2 * ξ (0 : Fin 2) ω i ^ 2) -
          2 * c * (ξ (1 : Fin 2) ω i * ξ (0 : Fin 2) ω i) + 1 := by
      funext ω
      ring
    rw [e]
    have i1 : Integrable (fun ω => c ^ 2 * (ξ (1 : Fin 2) ω i ^ 2 * ξ (0 : Fin 2) ω i ^ 2) -
        2 * c * (ξ (1 : Fin 2) ω i * ξ (0 : Fin 2) ω i)) μ := (h3.const_mul (c ^ 2)).sub (h1.const_mul (2 * c))
    refine ⟨i1.add (integrable_const 1), ?_⟩
    rw [integral_add i1 (integrable_const 1),
      integral_sub (h3.const_mul (c ^ 2)) (h1.const_mul (2 * c)), integral_const_mul,
      integral_const_mul, h2, h4]
    change c ^ 2 * ((1 + 4 / 3) * (1 + 4 / 3)) - 2 * c * 1 + ∫ _, (1 : ℝ) ∂μ = _
    simp only [integral_const, probReal_univ, smul_eq_mul]
    ring
  have e : ∀ ω, ∑ i : Fin 2, ∑ k : Fin 2, (product (fun j => ξ j ω) (eyeTuple testNetwork c) i k -
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i k) ^ 2 =
      (c * (ξ (1 : Fin 2) ω (0 : Fin 2) * ξ (0 : Fin 2) ω (0 : Fin 2)) - 1) ^ 2 +
      (c * (ξ (1 : Fin 2) ω (1 : Fin 2) * ξ (0 : Fin 2) ω (1 : Fin 2)) - 1) ^ 2 := by
    intro ω
    rw [product_eyeTuple]
    simp [Fin.sum_univ_two]
  rw [loss_test]
  simp only [e]
  rw [integral_add (key 0).1 (key 1).1, (key 0).2, (key 1).2]
  ring

lemma loss_zero (hξ : IsMaskFamily testNetwork μ ξ) : loss testNetwork μ ξ 0 = 2 := by
  have := hξ.isProbabilityMeasure
  have e : ∀ ω, ∑ i : Fin 2, ∑ k : Fin 2, (product (fun j => ξ j ω) 0 i k -
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i k) ^ 2 = 2 := by
    intro ω
    have h0 : output 0 = 0 := rfl
    rw [product, h0, zero_mul]
    simp [Fin.sum_univ_two]
    norm_num
  rw [loss_test]
  simp only [e, integral_const, probReal_univ, smul_eq_mul, one_mul]

end Loss

section Spectrum

lemma rowNorm_smul_one {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (i : Fin n) :
    rowNorm (s • (1 : Matrix (Fin n) (Fin n) ℝ)) i = s := by
  have : ∑ k, (s • (1 : Matrix (Fin n) (Fin n) ℝ)) i k ^ 2 = s ^ 2 := by
    rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
  rw [rowNorm, this, Real.sqrt_sq hs]

lemma unitRows_smul_one {n : ℕ} {s : ℝ} (hs : 0 < s) :
    unitRows (s • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
  ext i k
  rw [unitRows, Matrix.of_apply, rowNorm_smul_one hs.le]
  simp [hs.ne']

lemma sqrt_smul_one {n : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    CFC.sqrt (s • (1 : Matrix (Fin n) (Fin n) ℝ)) = √s • 1 := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [smul_mul_smul_comm, one_mul, Real.mul_self_sqrt hs]
  · exact smul_nonneg (Real.sqrt_nonneg s) zero_le_one

/-- One step of the recursion for `K_j`, as a function of `Z = W_j K_{j-1}`. -/
noncomputable def rootStep {m n : ℕ} (a : ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (rowNorm Z) *
    CFC.sqrt (unitRows Z * (unitRows Z).transpose + a • (1 : Matrix (Fin m) (Fin m) ℝ))

lemma covarianceRoot_succ (N : Network) (W : Weights N) (j : Fin N.L) :
    covarianceRoot N W j.succ = rootStep (N.a j) (W.1 j * covarianceRoot N W j.castSucc) := rfl

lemma rootStep_smul_one {n : ℕ} {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    rootStep a (s • (1 : Matrix (Fin n) (Fin n) ℝ)) = (s * √(1 + a)) • 1 := by
  have h1 : (Matrix.diagonal (rowNorm (s • (1 : Matrix (Fin n) (Fin n) ℝ))) :
      Matrix (Fin n) (Fin n) ℝ) = s • 1 := by
    have h : rowNorm (s • (1 : Matrix (Fin n) (Fin n) ℝ)) = fun _ => s :=
      funext fun i => rowNorm_smul_one hs.le i
    rw [h, Matrix.smul_one_eq_diagonal]
  have h2 : (1 : Matrix (Fin n) (Fin n) ℝ) + a • 1 = (1 + a) • 1 := by rw [add_smul, one_smul]
  rw [rootStep, h1, unitRows_smul_one hs, Matrix.transpose_one, one_mul, h2, sqrt_smul_one (by linarith),
    smul_mul_smul_comm, one_mul]

/-- The matrix `K_1` of a tuple of the test network, as a matrix of size `2 × 2`. -/
noncomputable def root1 (W : Weights testNetwork) : Matrix (Fin 2) (Fin 2) ℝ :=
  covarianceRoot testNetwork W (1 : Fin 3)

lemma root1_eq (W : Weights testNetwork) : root1 W = rootStep (4 / 3) (hidden0 W * 1) :=
  covarianceRoot_succ testNetwork W (0 : Fin 2)

lemma root1_eyeTuple (c : ℝ) : root1 (eyeTuple testNetwork c) = √(1 + 4 / 3) • 1 := by
  have h := rootStep_smul_one (n := 2) (s := 1) (a := 4 / 3) one_pos (by norm_num)
  rw [root1_eq, hidden0_eyeTuple, mul_one]
  simpa only [one_smul, one_mul] using h

/-- The matrix `A_1` of a tuple of the test network, of size `2 × 2`. -/
noncomputable def normalized0 (W : Weights testNetwork) : Matrix (Fin 2) (Fin 2) ℝ :=
  normalizedWeight testNetwork W (0 : Fin 2)

/-- The matrix `A_2` of a tuple of the test network, of size `2 × 2`. -/
noncomputable def normalized1 (W : Weights testNetwork) : Matrix (Fin 2) (Fin 2) ℝ :=
  normalizedWeight testNetwork W (1 : Fin 2)

lemma normalized0_eq (W : Weights testNetwork) : normalized0 W = unitRows (hidden0 W * 1) := rfl

lemma normalized1_eq (W : Weights testNetwork) : normalized1 W = unitRows (hidden1 W * root1 W) :=
  rfl

lemma normalized0_eyeTuple (c : ℝ) : normalized0 (eyeTuple testNetwork c) = 1 := by
  have h := unitRows_smul_one (n := 2) one_pos
  rw [normalized0_eq, hidden0_eyeTuple, mul_one]
  simpa only [one_smul] using h

lemma normalized1_eyeTuple (c : ℝ) : normalized1 (eyeTuple testNetwork c) = 1 := by
  rw [normalized1_eq, root1_eyeTuple, hidden1_eyeTuple, one_mul]
  exact unitRows_smul_one (Real.sqrt_pos.2 (by norm_num))

lemma sq_singularValue_one {n i : ℕ} (hi : i < n) :
    (Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)).singularValues i ^ 2 = 1 := by
  have h := (Matrix.toEuclideanLin
    (1 : Matrix (Fin n) (Fin n) ℝ)).hasEigenvalue_adjoint_comp_self_sq_singularValues
      (n := i) (by simpa using hi)
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have e : (Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)) = LinearMap.id :=
    Matrix.toLpLin_one 2
  have h1 := hv.apply_eq_smul
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_one, e,
    LinearMap.comp_id, LinearMap.id_apply] at h1
  rw [e]
  have h2 : ((LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)
      ).singularValues i ^ 2 - 1) • v = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact h1.symm
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv.2)

lemma spectralVector_eyeTuple (c : ℝ) :
    spectralVector testNetwork 2 (eyeTuple testNetwork c) (0 : Fin 2) = 1 ∧
      spectralVector testNetwork 2 (eyeTuple testNetwork c) (1 : Fin 2) = 1 := by
  constructor
  · change (Matrix.toEuclideanLin (normalized0 (eyeTuple testNetwork c))).singularValues 1 ^ 2 = 1
    rw [normalized0_eyeTuple]
    exact sq_singularValue_one one_lt_two
  · change (Matrix.toEuclideanLin (normalized1 (eyeTuple testNetwork c))).singularValues 1 ^ 2 = 1
    rw [normalized1_eyeTuple]
    exact sq_singularValue_one one_lt_two

/-- A matrix with equal rows has rank at most one, so its second singular value vanishes. -/
lemma singularValue_unitRows_ones {m n l : ℕ} (K : Matrix (Fin n) (Fin l) ℝ) :
    (Matrix.toEuclideanLin (unitRows ((Matrix.of fun _ _ => 1 : Matrix (Fin m) (Fin n) ℝ) * K))
      ).singularValues 1 = 0 := by
  set A := unitRows ((Matrix.of fun _ _ => 1 : Matrix (Fin m) (Fin n) ℝ) * K)
  have hA : A = Matrix.vecMulVec (fun _ => 1)
      (fun k => (∑ i, K i k) / √(∑ k', (∑ i, K i k') ^ 2)) := by
    ext i k
    simp [A, unitRows, rowNorm, Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
  have h1 : A.rank ≤ 1 := by
    rw [hA]
    exact Matrix.rank_vecMulVec_le _ _
  rwa [A.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun _ ℝ).toBasis
    (EuclideanSpace.basisFun _ ℝ).toBasis, ← Matrix.toEuclideanLin_eq_toLin_orthonormal] at h1

lemma spectralVector_onesTuple (N : Network) (j : Fin N.L) :
    spectralVector N 2 (onesTuple N) j = 0 := by
  have h : (Matrix.toEuclideanLin (normalizedWeight N (onesTuple N) j)).singularValues 1 = 0 :=
    singularValue_unitRows_ones _
  change (Matrix.toEuclideanLin (normalizedWeight N (onesTuple N) j)).singularValues 1 ^ 2 = 0
  rw [h]
  norm_num

end Spectrum

lemma isLive_test {W : Weights testNetwork} (h0 : ∀ i, hidden0 W i ≠ 0)
    (h1 : ∀ i, hidden1 W i ≠ 0) : IsLive testNetwork W := by
  intro j
  change Fin 2 at j
  fin_cases j
  · exact h0
  · exact h1

lemma isLive_eyeTuple (c : ℝ) : IsLive testNetwork (eyeTuple testNetwork c) := by
  have h : ∀ i, (1 : Matrix (Fin 2) (Fin 2) ℝ) i ≠ 0 := by
    intro i h
    have := congrFun h i
    simp at this
  refine isLive_test ?_ ?_
  · rwa [hidden0_eyeTuple]
  · rwa [hidden1_eyeTuple]

lemma isLive_onesTuple (N : Network) : IsLive N (onesTuple N) := by
  intro j i h
  have hpos : 0 < N.dim j.castSucc := by
    induction j.castSucc using Fin.cases with
    | zero => exact lt_of_lt_of_le two_pos N.two_le_d
    | succ l => exact lt_of_lt_of_le two_pos (N.two_le_n l)
  exact one_ne_zero (congrFun h ⟨0, hpos⟩)

/-! ## Tuples of the families `E_r` -/

/-- The tuple that `U` and the `F_j` give in the definition of `E_r`. -/
noncomputable def uniformTuple (N : Network) (r : ℕ) (U : Matrix (Fin N.d) (Fin r) ℝ)
    (F : ∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ) : Weights N :=
  (fun j => ((Fin.cons 1 (fun i => (N.n i : ℝ) / r) : Fin (N.L + 1) → ℝ) j.castSucc)⁻¹ •
      (F j * (Fin.cases (motive := fun j => Matrix (Fin (N.dim j)) (Fin r) ℝ) U F
        j.castSucc).transpose),
    (gain N (fun j => N.n j / r) /
        (Fin.cons 1 (fun i => (N.n i : ℝ) / r) : Fin (N.L + 1) → ℝ) (Fin.last N.L)) •
      (U * (Fin.cases (motive := fun j => Matrix (Fin (N.dim j)) (Fin r) ℝ) U F
        (Fin.last N.L)).transpose))

lemma eyeMatrix_gram {m r : ℕ} (h : m = r) :
    (eyeMatrix m r).transpose * eyeMatrix m r = 1 ∧ ∀ i, ∑ l, eyeMatrix m r i l ^ 2 = 1 := by
  subst h
  rw [eyeMatrix_self]
  refine ⟨by rw [Matrix.transpose_one, one_mul], fun i => ?_⟩
  rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]

/-- If all sizes are `r`, identity matrices give a tuple of `E_r`. -/
lemma uniformTuple_eye_mem (N : Network) (r : ℕ) (hr : r ≠ 0) (hd : N.d = r)
    (hn : ∀ j, N.n j = r) :
    uniformTuple N r (eyeMatrix N.d r) (fun j => eyeMatrix (N.n j) r) ∈ uniformFamily N r := by
  refine ⟨_, _, (eyeMatrix_gram hd).1, fun j => (eyeMatrix_gram (hn j)).2, fun j => ?_,
    fun _ => rfl, rfl⟩
  have h : (N.n j : ℝ) / r = 1 := by
    rw [hn j]
    exact div_self (by exact_mod_cast hr)
  rw [(eyeMatrix_gram (hn j)).1, h, one_smul]

/-- Columns of ones give a tuple of `E_1` for every network. -/
lemma uniformTuple_ones_mem (N : Network) :
    uniformTuple N 1 (Matrix.of fun i _ => if (i : ℕ) = 0 then 1 else 0)
      (fun _ => Matrix.of fun _ _ => 1) ∈ uniformFamily N 1 := by
  refine ⟨_, _, ?_, fun j i => by simp, fun j => ?_, fun _ => rfl, rfl⟩
  · ext i k
    obtain rfl := Subsingleton.elim i k
    have hd : 0 < N.d := lt_of_lt_of_le two_pos N.two_le_d
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  · ext i k
    simp [Matrix.mul_apply, Subsingleton.elim i k]

lemma eyeTuple_mem : eyeTuple testNetwork (9 / 49) ∈ uniformFamily testNetwork 2 := by
  have h := uniformTuple_eye_mem testNetwork 2 two_ne_zero rfl (fun _ => rfl)
  have e : uniformTuple testNetwork 2 (eyeMatrix 2 2) (fun _ => eyeMatrix 2 2) =
      eyeTuple testNetwork (9 / 49) := by
    refine Prod.ext (funext fun j => ?_) ?_
    · change Fin 2 at j
      fin_cases j
      · change (1 : ℝ)⁻¹ • (eyeMatrix 2 2 * (eyeMatrix 2 2).transpose) = eyeMatrix 2 2
        rw [eyeMatrix_self, Matrix.transpose_one, one_mul, inv_one, one_smul]
      · change (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))⁻¹ • (eyeMatrix 2 2 * (eyeMatrix 2 2).transpose) =
          eyeMatrix 2 2
        rw [eyeMatrix_self, Matrix.transpose_one, one_mul, div_self (by norm_num), inv_one,
          one_smul]
    · change (gain testNetwork (fun j => testNetwork.n j / ((2 : ℕ) : ℝ)) /
        (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) • (eyeMatrix 2 2 * (eyeMatrix 2 2).transpose) =
          (9 / 49 : ℝ) • eyeMatrix 2 2
      have hg : gain testNetwork (fun j => testNetwork.n j / ((2 : ℕ) : ℝ)) = 9 / 49 := by
        rw [gain_test]
        change ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) + 4 / 3) *
          (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) + 4 / 3)) = _
        norm_num
      rw [hg, eyeMatrix_self, Matrix.transpose_one, one_mul, div_self (by norm_num), div_one]
  rw [← e]
  exact h

lemma frame_product_ne_zero {r : ℕ} {U F : Matrix (Fin 2) (Fin r) ℝ} (hU : U.transpose * U = 1)
    (hF : ∑ l, F 0 l ^ 2 = 1) : F * U.transpose ≠ 0 := by
  intro h
  have h1 : F = 0 := by
    rw [← Matrix.mul_one F, ← hU, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [h1] at hF
  simp at hF

/-! ## Two more helpers for the tests -/

/-- The tuple after the first step of a repair of the zero tuple: identity, zero, zero. -/
noncomputable def middleTuple : Weights testNetwork :=
  (fun j => if (j : ℕ) = 0 then eyeMatrix _ _ else 0, 0)

lemma eyeMatrix_row_ne (i : Fin 2) : eyeMatrix 2 2 i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [eyeMatrix] at this

lemma vertex_mem {r : ℕ} (hr : 1 ≤ r) (hr2 : r ≤ 2) {h : ℝ} (hh : 41 / 25 ≤ h) :
    1 ≤ r ∧ r ≤ maxRank testNetwork ∧ rankLoss testNetwork r ≤ h := by
  refine ⟨hr, by rwa [maxRank_test], ?_⟩
  interval_cases r
  · rwa [rankLoss_test_one]
  · rw [rankLoss_test_two]
    linarith

end ExactDropoutLossBarriersBetweenArbitraryDeep
