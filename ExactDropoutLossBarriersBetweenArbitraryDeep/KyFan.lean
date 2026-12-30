/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Stuck
public import ExactDropoutLossBarriersBetweenArbitraryDeep.Moves
public import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Sums of the largest eigenvalues

For a real matrix `Aᵀ A` of size `n`, Ky Fan's inequality bounds the trace on `q` orthonormal vectors by the
sum of the `q` largest eigenvalues, and for `q ≤ n` the bound is attained. `Spectral.lean` uses this for the
continuity of the ordered squared singular values and for the upper bound in (4) of the written proof.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set
open scoped Matrix InnerProductSpace

section scalar

/-- Partial sums against a descending sequence of weights. -/
lemma sum_mul_le_of_partial {M M' γ : ℕ → ℝ} (hγ : Antitone γ) (h0 : ∀ i, 0 ≤ γ i)
    (h : ∀ p, ∑ i ∈ Finset.range p, M i ≤ ∑ i ∈ Finset.range p, M' i) (n : ℕ) :
    ∑ i ∈ Finset.range n, γ i * M i ≤ ∑ i ∈ Finset.range n, γ i * M' i := by
  -- summation by parts
  have key : ∀ (K : ℕ → ℝ) (n : ℕ), ∑ i ∈ Finset.range n, γ i * K i =
      ∑ i ∈ Finset.range n, (γ i - γ (i + 1)) * ∑ l ∈ Finset.range (i + 1), K l +
        γ n * ∑ l ∈ Finset.range n, K l := by
    intro K n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => (γ i - γ (i + 1)) * _),
        Finset.sum_range_succ K n]
      ring
  rw [key M, key M']
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (mul_le_mul_of_nonneg_left (h n) (h0 n))
  exact mul_le_mul_of_nonneg_left (h _) (sub_nonneg.2 (hγ (Nat.le_succ i)))

/-- Weights in `[0, 1]` with sum at most `q` against a descending sequence. -/
lemma sum_mul_le_sum_range {h c : ℕ → ℝ} (hh : Antitone h) (h0 : ∀ i, 0 ≤ h i) {n q : ℕ}
    (hc0 : ∀ i < n, 0 ≤ c i) (hc1 : ∀ i < n, c i ≤ 1) (hq : ∑ i ∈ Finset.range n, c i ≤ q) :
    ∑ i ∈ Finset.range n, c i * h i ≤ ∑ i ∈ Finset.range q, h i := by
  have h1 : ∀ i ∈ Finset.range n, c i * h i ≤ c i * h q + if i < q then h i - h q else 0 := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    split_ifs with hiq
    · nlinarith [hh hiq.le, hc1 i hi]
    · nlinarith [hh (not_lt.1 hiq), hc0 i hi]
  have h2 : ∑ i ∈ Finset.range n, (if i < q then h i - h q else 0) ≤ ∑ i ∈ Finset.range q, (h i - h q) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i hi _ => ?_
    · exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
    · exact sub_nonneg.2 (hh (Finset.mem_range.1 hi).le)
  calc _ ≤ ∑ i ∈ Finset.range n, (c i * h q + if i < q then h i - h q else 0) := Finset.sum_le_sum h1
    _ ≤ (∑ i ∈ Finset.range n, c i) * h q + ∑ i ∈ Finset.range q, (h i - h q) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]; linarith
    _ ≤ q * h q + ∑ i ∈ Finset.range q, (h i - h q) := by
        have := mul_le_mul_of_nonneg_right hq (h0 q); linarith
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end scalar

section bessel

variable {n p q : ℕ}

lemma sum_sq_col_le {V : Matrix (Fin n) (Fin q) ℝ} (hV : Vᵀ * V = 1) {W : Matrix (Fin n) (Fin p) ℝ}
    (hW : Wᵀ * W = 1) (i : Fin p) : ∑ k, (Vᵀ * W) k i ^ 2 ≤ 1 := by
  have h1 := trace_projection (Z := Wᵀ.submatrix (fun _ : Fin 1 => i) id) hV
  have h2 : ((Wᵀ.submatrix (fun _ : Fin 1 => i) id) * (Wᵀ.submatrix (fun _ : Fin 1 => i) id)ᵀ).trace = 1 := by
    have := congrFun (congrFun hW i) i
    rw [Matrix.one_apply_eq, Matrix.mul_apply] at this
    rw [Matrix.trace_fin_one, Matrix.mul_apply, ← this]; rfl
  have h3 := Factors.trace_mul_transpose_nonneg (Wᵀ.submatrix (fun _ : Fin 1 => i) id -
    Wᵀ.submatrix (fun _ : Fin 1 => i) id * V * Vᵀ)
  have h4 : ((Wᵀ.submatrix (fun _ : Fin 1 => i) id * V) * (Wᵀ.submatrix (fun _ : Fin 1 => i) id * V)ᵀ).trace =
      ∑ k, (Vᵀ * W) k i ^ 2 := by
    rw [Matrix.trace_fin_one, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_apply, ← sq]
    congr 1
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  rw [h2, h4] at h1
  linarith

lemma sum_sq_row_le {V : Matrix (Fin n) (Fin q) ℝ} (hV : Vᵀ * V = 1) {W : Matrix (Fin n) (Fin p) ℝ}
    (hW : Wᵀ * W = 1) (k : Fin q) : ∑ i, (Vᵀ * W) k i ^ 2 ≤ 1 := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (sum_sq_col_le hW hV k)
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

end bessel

lemma unitDiag_gram_rect {q n : ℕ} {R : Matrix (Fin q) (Fin n) ℝ} {l : Fin n → ℝ} (i : Fin q) :
    (R * Matrix.diagonal l * Rᵀ) i i = ∑ k, R i k ^ 2 * l k := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring

/-! ### Ordered eigenvalues -/

section eigen

variable {m n q : ℕ}

/-- The ordered eigenvalues of `Aᵀ A` with an orthonormal eigenbasis: the squares of the singular values
of `A`, continued by zeros. -/
structure IsSpectrum (H : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (l : ℕ → ℝ) : Prop where
  orth : Vᵀ * V = 1
  eigen : H * V = V * Matrix.diagonal fun i : Fin n => l i
  anti : Antitone l
  nonneg : ∀ i, 0 ≤ l i
  zero : ∀ i, n ≤ i → l i = 0

/-- The squares of the singular values, numbered from zero. -/
noncomputable def squaredSingular (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues i ^ 2

lemma exists_isSpectrum (A : Matrix (Fin m) (Fin n) ℝ) : ∃ V, IsSpectrum (Aᵀ * A) V (squaredSingular A) := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  let T := Matrix.toEuclideanLin A
  have hT := T.isSymmetric_adjoint_comp_self
  have hadj : LinearMap.adjoint T ∘ₗ T = Matrix.toEuclideanLin (Aᵀ * A) := by
    have h1 : LinearMap.adjoint T = Matrix.toEuclideanLin Aᵀ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [h1]
    refine LinearMap.ext fun v => ?_
    change WithLp.toLp 2 (Aᵀ.mulVec (A.mulVec v.ofLp)) = WithLp.toLp 2 ((Aᵀ * A).mulVec v.ofLp)
    rw [Matrix.mulVec_mulVec]
  refine ⟨columns (hT.eigenvectorBasis hd), columns_orth (hT.eigenvectorBasis hd).orthonormal,
    columns_eigen fun i => ?_, fun i k hik => ?_, fun i => sq_nonneg _, fun i hi => ?_⟩
  · rw [← hadj, hT.apply_eigenvectorBasis, squaredSingular, T.sq_singularValues_fin hd]; rfl
  · exact pow_le_pow_left₀ (T.singularValues_nonneg k) (T.singularValues_antitone hik) 2
  · rw [squaredSingular, T.singularValues_of_finrank_le (by rw [hd]; exact hi)]; simp

variable {H V : Matrix (Fin n) (Fin n) ℝ} {l : ℕ → ℝ}

lemma IsSpectrum.eq (h : IsSpectrum H V l) : H = V * (Matrix.diagonal fun i : Fin n => l i) * Vᵀ := by
  rw [← h.eigen, Matrix.mul_assoc, mul_eq_one_comm.1 h.orth, Matrix.mul_one]

lemma IsSpectrum.trace_eq (h : IsSpectrum H V l) (E : Matrix (Fin n) (Fin q) ℝ) :
    (Eᵀ * H * E).trace = ∑ i : Fin n, (∑ k, (Eᵀ * V) k i ^ 2) * l i := by
  have e : Eᵀ * H * E = (Eᵀ * V) * (Matrix.diagonal fun i : Fin n => l i) * (Eᵀ * V)ᵀ := by
    rw [h.eq, Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace]
  simp only [Matrix.diag_apply, unitDiag_gram_rect, Finset.sum_mul]
  exact Finset.sum_comm

/-- Ky Fan's inequality. -/
lemma IsSpectrum.trace_le (h : IsSpectrum H V l) {E : Matrix (Fin n) (Fin q) ℝ} (hE : Eᵀ * E = 1) :
    (Eᵀ * H * E).trace ≤ ∑ i ∈ Finset.range q, l i := by
  rw [h.trace_eq]
  let c : ℕ → ℝ := fun i => if hi : i < n then ∑ k, (Eᵀ * V) k ⟨i, hi⟩ ^ 2 else 0
  have hc : ∀ i : Fin n, c i = ∑ k, (Eᵀ * V) k i ^ 2 := fun i => by simp [c, i.2]
  have h1 : ∑ i : Fin n, (∑ k, (Eᵀ * V) k i ^ 2) * l i = ∑ i ∈ Finset.range n, c i * l i := by
    rw [Finset.sum_range]; exact Finset.sum_congr rfl fun i _ => by rw [hc]
  rw [h1]
  refine sum_mul_le_sum_range h.anti h.nonneg (fun i hi => ?_) (fun i hi => ?_) ?_
  · rw [hc ⟨i, hi⟩]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
  · rw [hc ⟨i, hi⟩]; exact sum_sq_col_le hE h.orth _
  · rw [Finset.sum_range, Finset.sum_congr rfl fun i _ => hc i, Finset.sum_comm]
    refine (Finset.sum_le_sum fun k _ => sum_sq_row_le hE h.orth k).trans ?_
    simp

/-- The bound of Ky Fan's inequality is attained. -/
lemma IsSpectrum.exists_trace_eq (h : IsSpectrum H V l) (hq : q ≤ n) :
    ∃ E : Matrix (Fin n) (Fin q) ℝ, Eᵀ * E = 1 ∧ (Eᵀ * H * E).trace = ∑ i ∈ Finset.range q, l i := by
  refine ⟨V.submatrix id (Fin.castLE hq), ?_, ?_⟩
  · have := congrArg (fun X => X.submatrix (Fin.castLE hq) (Fin.castLE hq)) h.orth
    simp only [Matrix.submatrix_one _ (Fin.castLE_injective hq)] at this
    rw [← this]; ext i k; simp [Matrix.mul_apply]
  · have h1 : Vᵀ * H * V = Matrix.diagonal fun i : Fin n => l i := by
      rw [Matrix.mul_assoc, h.eigen, ← Matrix.mul_assoc, h.orth, Matrix.one_mul]
    have h2 : (V.submatrix id (Fin.castLE hq))ᵀ * H * V.submatrix id (Fin.castLE hq) =
        (Vᵀ * H * V).submatrix (Fin.castLE hq) (Fin.castLE hq) := by
      ext i k; simp [Matrix.mul_apply]
    rw [h2, h1, Finset.sum_range, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => by simp

end eigen

end ExactDropoutLossBarriersBetweenArbitraryDeep
