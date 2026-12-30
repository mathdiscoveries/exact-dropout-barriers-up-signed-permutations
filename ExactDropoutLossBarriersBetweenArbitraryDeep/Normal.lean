/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Moments
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Normalized weights

Every live tuple of weights comes from matrices `A_j` with rows of norm one, positive diagonal matrices
`S_j` and an output weight. In these coordinates the loss is `d - ‖Z‖² + ‖V K_L - Zᵀ‖²`, which is formula (1)
of the written proof. The maps in both directions are continuous.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

universe u

/-! ### The positive root of `A Aᵀ + a I` -/

section root

variable {m n : ℕ}

/-- The matrix `J = (A Aᵀ + a I)^{1/2}`. -/
noncomputable def gramRoot (a : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  CFC.sqrt (A * Aᵀ + a • (1 : Matrix (Fin m) (Fin m) ℝ))

/-- The matrix `T = J⁻¹ A`. -/
noncomputable def transfer (a : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (gramRoot a A)⁻¹ * A

variable {a : ℝ}

lemma gram_nonneg (ha : 0 < a) (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ A * Aᵀ + a • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [Matrix.nonneg_iff_posSemidef]
  have h1 := Matrix.posSemidef_self_mul_conjTranspose A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  exact h1.add (Matrix.PosSemidef.one.smul ha.le)

lemma gramRoot_mul_self (ha : 0 < a) (A : Matrix (Fin m) (Fin n) ℝ) :
    gramRoot a A * gramRoot a A = A * Aᵀ + a • (1 : Matrix (Fin m) (Fin m) ℝ) :=
  CFC.sqrt_mul_sqrt_self _ (gram_nonneg ha A)

lemma gramRoot_posSemidef (a : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : (gramRoot a A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)

lemma gramRoot_transpose (a : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : (gramRoot a A)ᵀ = gramRoot a A := by
  have := (gramRoot_posSemidef a A).isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

lemma gram_posDef (ha : 0 < a) (A : Matrix (Fin m) (Fin n) ℝ) :
    (A * Aᵀ + a • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := by
  have h1 := Matrix.posSemidef_self_mul_conjTranspose A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  exact Matrix.PosDef.posSemidef_add h1 (Matrix.PosDef.one.smul ha)

lemma isUnit_gramRoot_det (ha : 0 < a) (A : Matrix (Fin m) (Fin n) ℝ) : IsUnit (gramRoot a A).det := by
  have h := (gram_posDef ha A).det_pos
  rw [← gramRoot_mul_self ha A, Matrix.det_mul] at h
  exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h

lemma gramRoot_mul_transfer (ha : 0 < a) (A : Matrix (Fin m) (Fin n) ℝ) :
    gramRoot a A * transfer a A = A := by
  rw [transfer, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_gramRoot_det ha A), Matrix.one_mul]

open scoped Matrix.Norms.L2Operator in
lemma continuous_gramRoot (ha : 0 < a) :
    Continuous fun A : Matrix (Fin m) (Fin n) ℝ => gramRoot a A := by
  have h : ContinuousOn (fun A : Matrix (Fin m) (Fin m) ℝ => CFC.sqrt A) {A | 0 ≤ A} := by
    unfold CFC.sqrt
    exact ContinuousOn.cfcₙ_nnreal_of_mem_nhdsSet (s := Set.univ) NNReal.sqrt Filter.univ_mem
      continuousOn_id (fun x hx => hx)
  have h2 : Continuous fun A : Matrix (Fin m) (Fin n) ℝ =>
      A * Aᵀ + a • (1 : Matrix (Fin m) (Fin m) ℝ) :=
    (continuous_id.matrix_mul continuous_id.matrix_transpose).add continuous_const
  exact h.comp_continuous h2 fun A => gram_nonneg ha A

lemma continuousAt_nonsing_inv {A : Matrix (Fin m) (Fin m) ℝ} (h : IsUnit A.det) :
    ContinuousAt (fun B : Matrix (Fin m) (Fin m) ℝ => B⁻¹) A :=
  continuousAt_matrix_inv A (NormedRing.inverse_continuousAt h.unit)

lemma continuous_gramRoot_inv (ha : 0 < a) :
    Continuous fun A : Matrix (Fin m) (Fin n) ℝ => (gramRoot a A)⁻¹ :=
  continuous_iff_continuousAt.2 fun A =>
    ContinuousAt.comp (f := fun A : Matrix (Fin m) (Fin n) ℝ => gramRoot a A)
      (g := fun B : Matrix (Fin m) (Fin m) ℝ => B⁻¹)
      (continuousAt_nonsing_inv (isUnit_gramRoot_det ha A)) (continuous_gramRoot ha).continuousAt

lemma continuous_transfer (ha : 0 < a) :
    Continuous fun A : Matrix (Fin m) (Fin n) ℝ => transfer a A :=
  (continuous_gramRoot_inv ha).matrix_mul continuous_id

end root

/-! ### Tuples of matrices with unit rows -/

variable (N : Network)

/-- A matrix of the size of every hidden weight. -/
abbrev HiddenTuple : Type :=
  ∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.castSucc)) ℝ

/-- All rows have Euclidean norm one. -/
def UnitRowTuple (A : HiddenTuple N) : Prop := ∀ j i, ∑ k, A j i k ^ 2 = 1

/-- The product `T_j ⋯ T_1`. -/
noncomputable def transferPrefix (A : HiddenTuple N) (j : Fin (N.L + 1)) :
    Matrix (Fin (N.dim j)) (Fin N.d) ℝ :=
  Fin.induction (motive := fun j => Matrix (Fin (N.dim j)) (Fin N.d) ℝ)
    (1 : Matrix (Fin N.d) (Fin N.d) ℝ) (fun j R => transfer (N.a j) (A j) * R) j

/-- The product `Z = T_L ⋯ T_1`. -/
noncomputable def fullTransfer (A : HiddenTuple N) : Matrix (Fin (N.dim (Fin.last N.L))) (Fin N.d) ℝ :=
  transferPrefix N A (Fin.last N.L)

/-- The gain `‖Z‖²` of a tuple. -/
noncomputable def tupleGain (A : HiddenTuple N) : ℝ := ((fullTransfer N A)ᵀ * fullTransfer N A).trace

/-- The matrices `K_0 = I` and `K_j = S_j J_j`. -/
noncomputable def scaledRoot (A : HiddenTuple N) (S : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ) (j : Fin (N.L + 1)) :
    Matrix (Fin (N.dim j)) (Fin (N.dim j)) ℝ :=
  Fin.cases (motive := fun j => Matrix (Fin (N.dim j)) (Fin (N.dim j)) ℝ)
    (1 : Matrix (Fin N.d) (Fin N.d) ℝ)
    (fun j => Matrix.diagonal (S j) *
      gramRoot (N.a j) (A j)) j

/-- The hidden weights of `W` come from the unit rows `A` and the row norms `S`. -/
structure Factors (W : Weights N) (A : HiddenTuple N) (S : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ) : Prop where
  pos : ∀ j i, 0 < S j i
  unit : UnitRowTuple N A
  eq : ∀ j : Fin N.L, W.1 j * scaledRoot N A S j.castSucc =
    Matrix.diagonal (S j) * A j

variable {N}

lemma transferPrefix_succ (A : HiddenTuple N) (j : Fin N.L) :
    transferPrefix N A j.succ = transfer (N.a j) (A j) * transferPrefix N A j.castSucc := rfl

lemma scaledRoot_succ (A : HiddenTuple N) (S : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ) (j : Fin N.L) :
    scaledRoot N A S j.succ = Matrix.diagonal (S j) *
      gramRoot (N.a j) (A j) := rfl

lemma isUnit_diagonal_det {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    IsUnit (Matrix.diagonal s).det := by
  rw [Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.2 (Finset.prod_pos fun i _ => hs i).ne'

lemma isUnit_scaledRoot_det {A : HiddenTuple N} {S : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ}
    (hS : ∀ j i, 0 < S j i) (j : Fin (N.L + 1)) : IsUnit (scaledRoot N A S j).det := by
  induction j using Fin.cases with
  | zero =>
    show IsUnit (1 : Matrix (Fin N.d) (Fin N.d) ℝ).det
    rw [Matrix.det_one]; exact isUnit_one
  | succ j =>
    rw [scaledRoot_succ, Matrix.det_mul]
    exact (isUnit_diagonal_det (hS j)).mul (isUnit_gramRoot_det (N.a_pos j) (A j))

lemma diagonal_mul_gram {m n : ℕ} (a : ℝ) (s : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ i, ∑ k, A i k ^ 2 = 1) :
    (Matrix.diagonal s * A) * (Matrix.diagonal s * A)ᵀ +
      a • Matrix.diagonal (fun i => ((Matrix.diagonal s * A) * (Matrix.diagonal s * A)ᵀ) i i) =
      Matrix.diagonal s * (A * Aᵀ + a • (1 : Matrix (Fin m) (Fin m) ℝ)) * Matrix.diagonal s := by
  have h : ∀ i i', ((Matrix.diagonal s * A) * (Matrix.diagonal s * A)ᵀ) i i' =
      s i * (A * Aᵀ) i i' * s i' := by
    intro i i'
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc A,
      ← Matrix.mul_assoc, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h1 : ∀ i, (A * Aᵀ) i i = 1 := fun i => by
    rw [← hA i, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply, sq]
  ext i i'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.add_apply, h, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, h, h1]
  by_cases hii : i = i'
  · subst hii; simp; ring
  · simp [hii]

namespace Factors

variable {W : Weights N} {A : HiddenTuple N} {S : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ}

/-- The identity `C_j = K_j K_jᵀ`. -/
lemma second (h : Factors N W A S) (j : Fin (N.L + 1)) :
    secondMoment N W j = scaledRoot N A S j * (scaledRoot N A S j)ᵀ := by
  induction j using Fin.induction with
  | zero =>
    exact (by simp : (1 : Matrix (Fin N.d) (Fin N.d) ℝ) = 1 * 1ᵀ)
  | succ j ih =>
    have e : W.1 j * secondMoment N W j.castSucc * (W.1 j)ᵀ =
        (Matrix.diagonal (S j) * A j) *
          (Matrix.diagonal (S j) * A j)ᵀ := by
      rw [← h.eq, ih, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [secondMoment_succ, e, diagonal_mul_gram (N.a j) (S j) (A j) (h.unit j), scaledRoot_succ,
      Matrix.transpose_mul, gramRoot_transpose, Matrix.diagonal_transpose,
      ← gramRoot_mul_self (N.a_pos j)]
    simp only [Matrix.mul_assoc]

/-- The identity `N_j = K_j T_j ⋯ T_1`. -/
lemma mean (h : Factors N W A S) (j : Fin (N.L + 1)) :
    meanPrefix N W j = scaledRoot N A S j * transferPrefix N A j := by
  induction j using Fin.induction with
  | zero =>
    exact (by simp : (1 : Matrix (Fin N.d) (Fin N.d) ℝ) = 1 * 1)
  | succ j ih =>
    rw [meanPrefix_succ, ih, ← Matrix.mul_assoc, h.eq, scaledRoot_succ, transferPrefix_succ,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (gramRoot _ _),
      gramRoot_mul_transfer (N.a_pos j)]

/-- Formula (1) of the written proof. -/
theorem loss_eq {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ} (hξ : IsMaskFamily N μ ξ) (h : Factors N W A S) :
    loss N μ ξ W = N.d - tupleGain N A +
      ((W.2 * scaledRoot N A S (Fin.last N.L) - (fullTransfer N A)ᵀ) *
        (W.2 * scaledRoot N A S (Fin.last N.L) - (fullTransfer N A)ᵀ)ᵀ).trace := by
  rw [ExactDropoutLossBarriersBetweenArbitraryDeep.loss_eq hξ, h.second, h.mean]
  change _ = N.d - ((fullTransfer N A)ᵀ * fullTransfer N A).trace + _
  change (N.d : ℝ) - 2 * (W.2 * (scaledRoot N A S (Fin.last N.L) * fullTransfer N A)).trace + _ = _
  set K := scaledRoot N A S (Fin.last N.L)
  set Z := fullTransfer N A
  have e1 : W.2 * (K * Kᵀ) * W.2ᵀ = (W.2 * K) * (W.2 * K)ᵀ := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have e2 : ((W.2 * K) * Z).trace = (Zᵀ * (W.2 * K)ᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul]
  rw [e1, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.transpose_transpose, ← e2, ← Matrix.mul_assoc]
  ring

lemma trace_mul_transpose_nonneg {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ (X * Xᵀ).trace :=
  Finset.sum_nonneg fun i _ => by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _

lemma le_loss {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ} (hξ : IsMaskFamily N μ ξ) (h : Factors N W A S) :
    N.d - tupleGain N A ≤ loss N μ ξ W := by
  rw [h.loss_eq hξ]
  exact le_add_of_nonneg_right (trace_mul_transpose_nonneg _)

end Factors

/-- The weights with unit rows `A`, row norms `S` and the optimal output: formula (2) of the written
proof. -/
noncomputable def weightsOf (A : HiddenTuple N) (S : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ) : Weights N :=
  (fun j => Matrix.diagonal (S j) * A j *
      (scaledRoot N A S j.castSucc)⁻¹,
    (fullTransfer N A)ᵀ * (scaledRoot N A S (Fin.last N.L))⁻¹)

lemma factors_weightsOf {A : HiddenTuple N} {S : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ}
    (hA : UnitRowTuple N A) (hS : ∀ j i, 0 < S j i) : Factors N (weightsOf A S) A S := by
  refine ⟨hS, hA, fun j => ?_⟩
  change Matrix.diagonal (S j) * A j * (scaledRoot N A S j.castSucc)⁻¹ * _ = _
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_scaledRoot_det hS _), Matrix.mul_one]

lemma weightsOf_output {A : HiddenTuple N} {S : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ}
    (hS : ∀ j i, 0 < S j i) :
    (weightsOf A S).2 * scaledRoot N A S (Fin.last N.L) = (fullTransfer N A)ᵀ := by
  change (fullTransfer N A)ᵀ * (scaledRoot N A S (Fin.last N.L))⁻¹ * _ = _
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_scaledRoot_det hS _), Matrix.mul_one]

lemma loss_weightsOf {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ} (hξ : IsMaskFamily N μ ξ)
    {A : HiddenTuple N} {S : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ}
    (hA : UnitRowTuple N A) (hS : ∀ j i, 0 < S j i) :
    loss N μ ξ (weightsOf A S) = N.d - tupleGain N A := by
  rw [(factors_weightsOf hA hS).loss_eq hξ, weightsOf_output hS]
  simp

/-- The weights are determined by the factors, if the output is optimal. -/
lemma Factors.eq_weightsOf {W : Weights N} {A : HiddenTuple N} {S : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ}
    (h : Factors N W A S) (ho : W.2 * scaledRoot N A S (Fin.last N.L) = (fullTransfer N A)ᵀ) :
    W = weightsOf A S := by
  refine Prod.ext (funext fun j => ?_) ?_
  · change W.1 j = Matrix.diagonal (S j) * A j * (scaledRoot N A S j.castSucc)⁻¹
    rw [← h.eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_scaledRoot_det h.pos _), Matrix.mul_one]
  · change W.2 = (fullTransfer N A)ᵀ * (scaledRoot N A S (Fin.last N.L))⁻¹
    rw [← ho, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_scaledRoot_det h.pos _), Matrix.mul_one]

/-! ### The factors of a live tuple -/

section rows

variable {m n : ℕ}

lemma sum_sq_pos_iff (Z : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : 0 < ∑ k, Z i k ^ 2 ↔ Z i ≠ 0 := by
  constructor
  · intro h h0
    rw [h0] at h
    simp at h
  · intro h
    obtain ⟨k, hk⟩ := Function.ne_iff.1 h
    exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨k, Finset.mem_univ k, by
      have : Z i k ≠ 0 := hk
      positivity⟩

lemma rowNorm_pos {Z : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} (h : Z i ≠ 0) : 0 < rowNorm Z i :=
  Real.sqrt_pos.2 ((sum_sq_pos_iff Z i).2 h)

lemma diagonal_mul_unitRows {Z : Matrix (Fin m) (Fin n) ℝ} (h : ∀ i, Z i ≠ 0) :
    Matrix.diagonal (rowNorm Z) * unitRows Z = Z := by
  ext i k
  rw [Matrix.diagonal_mul]
  have := (rowNorm_pos (h i)).ne'
  simp only [unitRows, Matrix.of_apply]
  field_simp

lemma sum_sq_unitRows {Z : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} (h : Z i ≠ 0) :
    ∑ k, unitRows Z i k ^ 2 = 1 := by
  have h1 := (sum_sq_pos_iff Z i).2 h
  simp only [unitRows, Matrix.of_apply, div_pow, ← Finset.sum_div]
  rw [rowNorm, Real.sq_sqrt h1.le, div_self h1.ne']

lemma rowNorm_diagonal_mul {s : Fin m → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} (hs : ∀ i, 0 < s i)
    (hA : ∀ i, ∑ k, A i k ^ 2 = 1) : rowNorm (Matrix.diagonal s * A) = s := by
  funext i
  simp only [rowNorm, Matrix.diagonal_mul, mul_pow, ← Finset.mul_sum, hA, mul_one]
  exact Real.sqrt_sq (hs i).le

lemma unitRows_diagonal_mul {s : Fin m → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} (hs : ∀ i, 0 < s i)
    (hA : ∀ i, ∑ k, A i k ^ 2 = 1) : unitRows (Matrix.diagonal s * A) = A := by
  ext i k
  simp only [unitRows, Matrix.of_apply, rowNorm_diagonal_mul hs hA, Matrix.diagonal_mul]
  have := (hs i).ne'
  field_simp

lemma mul_row_ne_zero {Z : Matrix (Fin m) (Fin n) ℝ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsUnit K.det)
    {i : Fin m} (h : Z i ≠ 0) : (Z * K) i ≠ 0 := by
  intro h0
  apply h
  have : Z = Z * K * K⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hK, Matrix.mul_one]
  funext k
  rw [this, Matrix.mul_apply]
  simp [h0]

end rows

/-- The row norms `S_j` of a tuple of weights. -/
noncomputable def rowScales (W : Weights N) (j : Fin N.L) : Fin (N.dim j.succ) → ℝ :=
  rowNorm (W.1 j * covarianceRoot N W j.castSucc)

lemma covarianceRoot_eq_scaledRoot (W : Weights N) (j : Fin (N.L + 1)) :
    covarianceRoot N W j = scaledRoot N (normalizedWeight N W) (rowScales W) j := by
  induction j using Fin.cases with
  | zero => rfl
  | succ j => rfl

lemma isUnit_covarianceRoot_det {W : Weights N} (hW : IsLive N W) (j : Fin (N.L + 1)) :
    IsUnit (covarianceRoot N W j).det := by
  induction j using Fin.induction with
  | zero =>
    show IsUnit (1 : Matrix (Fin N.d) (Fin N.d) ℝ).det
    rw [Matrix.det_one]; exact isUnit_one
  | succ j ih =>
    rw [covarianceRoot_eq_scaledRoot, scaledRoot_succ, Matrix.det_mul]
    exact (isUnit_diagonal_det fun i => rowNorm_pos (mul_row_ne_zero ih (hW j i))).mul
      (isUnit_gramRoot_det (N.a_pos j) _)

/-- A live tuple has the factors of Section 1 of the written proof. -/
theorem factors_of_isLive {W : Weights N} (hW : IsLive N W) :
    Factors N W (normalizedWeight N W) (rowScales W) := by
  have h : ∀ j i, (W.1 j * covarianceRoot N W j.castSucc) i ≠ 0 := fun j i =>
    mul_row_ne_zero (isUnit_covarianceRoot_det hW _) (hW j i)
  refine ⟨fun j i => rowNorm_pos (h j i), fun j i => sum_sq_unitRows (h j i), fun j => ?_⟩
  rw [← covarianceRoot_eq_scaledRoot]
  exact (diagonal_mul_unitRows (h j)).symm

lemma Factors.isLive {W : Weights N} {A : HiddenTuple N} {S : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ}
    (h : Factors N W A S) : IsLive N W := by
  intro j i h0
  have h1 : (W.1 j * scaledRoot N A S j.castSucc) i = 0 := by
    funext k; rw [Matrix.mul_apply]; simp [h0]
  rw [h.eq] at h1
  have h2 := h.unit j i
  have h3 : A j i = 0 := by
    funext k
    have := congrFun h1 k
    rw [Matrix.diagonal_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (h.pos j i).ne'
  rw [h3] at h2
  simp at h2

/-- The factors of a tuple are unique. -/
theorem Factors.unique {W : Weights N} {A : HiddenTuple N} {S : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ}
    (h : Factors N W A S) : normalizedWeight N W = A ∧ rowScales W = S := by
  have key : ∀ j : Fin (N.L + 1), covarianceRoot N W j = scaledRoot N A S j := by
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [covarianceRoot_eq_scaledRoot, scaledRoot_succ, scaledRoot_succ, rowScales, normalizedWeight, ih,
        h.eq]
      have e1 := unitRows_diagonal_mul (h.pos j) (h.unit j)
      have e2 := rowNorm_diagonal_mul (h.pos j) (h.unit j)
      exact congrArg₂ (fun (s : Fin (N.dim j.succ) → ℝ) (B : Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.castSucc)) ℝ) =>
        Matrix.diagonal s * gramRoot (N.a j) B) e2 e1
  constructor
  · funext j
    rw [normalizedWeight, key, h.eq]
    exact unitRows_diagonal_mul (h.pos j) (h.unit j)
  · funext j
    rw [rowScales, key, h.eq]
    exact rowNorm_diagonal_mul (h.pos j) (h.unit j)

/-! ### Continuity -/

lemma continuous_transferPrefix (j : Fin (N.L + 1)) :
    Continuous fun A : HiddenTuple N => transferPrefix N A j := by
  induction j using Fin.induction with
  | zero => exact continuous_const
  | succ j ih => exact ((continuous_transfer (N.a_pos j)).comp (continuous_apply j)).matrix_mul ih

lemma continuous_tupleGain : Continuous (tupleGain N) :=
  ((continuous_transferPrefix _).matrix_transpose.matrix_mul (continuous_transferPrefix _)).matrix_trace

lemma tupleGain_nonneg (A : HiddenTuple N) : 0 ≤ tupleGain N A := by
  have := Factors.trace_mul_transpose_nonneg (fullTransfer N A)ᵀ
  rwa [Matrix.transpose_transpose] at this

lemma continuous_scaledRoot (j : Fin (N.L + 1)) :
    Continuous fun p : HiddenTuple N × (∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ) => scaledRoot N p.1 p.2 j := by
  induction j using Fin.cases with
  | zero => exact continuous_const
  | succ j =>
    exact (Continuous.matrix_diagonal ((continuous_apply j).comp continuous_snd)).matrix_mul
      ((continuous_gramRoot (N.a_pos j)).comp ((continuous_apply j).comp continuous_fst))

lemma continuousOn_weightsOf :
    ContinuousOn (fun p : HiddenTuple N × (∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ) => weightsOf p.1 p.2)
      {p | ∀ j i, 0 < p.2 j i} := by
  have hinv : ∀ j, ContinuousOn (fun p : HiddenTuple N × (∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ) =>
      (scaledRoot N p.1 p.2 j)⁻¹) {p | ∀ j i, 0 < p.2 j i} := fun j p hp =>
    (ContinuousAt.comp (f := fun p : HiddenTuple N × (∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ) =>
      scaledRoot N p.1 p.2 j) (g := fun B : Matrix (Fin (N.dim j)) (Fin (N.dim j)) ℝ => B⁻¹)
      (continuousAt_nonsing_inv (isUnit_scaledRoot_det hp j))
      (continuous_scaledRoot j).continuousAt).continuousWithinAt
  have hmul : ∀ {p q r : ℕ} {X : Type} [TopologicalSpace X] {T : Set X} {f : X → Matrix (Fin p) (Fin q) ℝ}
      {g : X → Matrix (Fin q) (Fin r) ℝ}, ContinuousOn f T → ContinuousOn g T →
      ContinuousOn (fun x => f x * g x) T := by
    intro p q r X _ T f g hf hg
    exact (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hf.prodMk hg)
  refine ContinuousOn.prodMk (continuousOn_pi.2 fun j => ?_) ?_
  · refine hmul (Continuous.continuousOn ?_) (hinv j.castSucc)
    exact (Continuous.matrix_diagonal ((continuous_apply j).comp continuous_snd)).matrix_mul
      ((continuous_apply j).comp continuous_fst)
  · exact hmul ((continuous_transferPrefix _).comp continuous_fst).matrix_transpose.continuousOn
      (hinv _)

end ExactDropoutLossBarriersBetweenArbitraryDeep
