/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Ascent
public import ExactDropoutLossBarriersBetweenArbitraryDeep.Channels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rotations at a hidden layer

If a tuple has unit rows and no path improves it, then at every layer the matrices `B = Pᵀ P` and `C = R Rᵀ`
commute, where `P` is the product of the later factors `T_j` and `R` that of the earlier ones, and their joint
eigenvectors are ordered alike. This is the first derivative test and the rotation step of the alignment lemma in
Section 2 of the written proof.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set
open scoped Matrix

section plain

variable {n p q : ℕ}

/-- The plane rotation by `φ`, minus the identity. -/
noncomputable def turn (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos φ - 1, -Real.sin φ; Real.sin φ, Real.cos φ - 1]

lemma turn_apply (φ : ℝ) : turn φ 0 0 = Real.cos φ - 1 ∧ turn φ 0 1 = -Real.sin φ ∧ turn φ 1 0 = Real.sin φ ∧
    turn φ 1 1 = Real.cos φ - 1 := ⟨rfl, rfl, rfl, rfl⟩

lemma diagonal_two (d : Fin 2 → ℝ) : Matrix.diagonal d 0 1 = 0 ∧ Matrix.diagonal d 1 0 = 0 :=
  ⟨Matrix.diagonal_apply_ne _ (by decide), Matrix.diagonal_apply_ne _ (by decide)⟩

/-- For `V` with two orthonormal columns, the rotation by `φ` in their plane. -/
noncomputable def rotIn (V : Matrix (Fin n) (Fin 2) ℝ) (φ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + V * turn φ * Vᵀ

lemma rotIn_zero (V : Matrix (Fin n) (Fin 2) ℝ) : rotIn V 0 = 1 := by
  have : turn 0 = 0 := by ext i k; fin_cases i <;> fin_cases k <;> simp [turn]
  rw [rotIn, this, Matrix.mul_zero, Matrix.zero_mul, add_zero]

lemma turn_orth (φ : ℝ) : turn φ + (turn φ)ᵀ + turn φ * (turn φ)ᵀ = 0 := by
  have h := Real.sin_sq_add_cos_sq φ
  have key : ∀ i k, (turn φ + (turn φ)ᵀ + turn φ * (turn φ)ᵀ) i k =
      turn φ i k + turn φ k i + (turn φ i 0 * turn φ k 0 + turn φ i 1 * turn φ k 1) := fun i k => by
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  obtain ⟨h1, h2, h3, h4⟩ := turn_apply φ
  have hz : ∀ i k, (turn φ + (turn φ)ᵀ + turn φ * (turn φ)ᵀ) i k = 0 := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
      rw [key] <;> simp only [h1, h2, h3, h4] <;> linarith
  exact Matrix.ext hz

lemma rotIn_orth {V : Matrix (Fin n) (Fin 2) ℝ} (hV : Vᵀ * V = 1) (φ : ℝ) :
    rotIn V φ * (rotIn V φ)ᵀ = 1 := by
  have e : rotIn V φ * (rotIn V φ)ᵀ =
      1 + V * (turn φ + (turn φ)ᵀ + turn φ * (Vᵀ * V) * (turn φ)ᵀ) * Vᵀ := by
    rw [rotIn, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    abel
  rw [e, hV, Matrix.mul_one, turn_orth, Matrix.mul_zero, Matrix.zero_mul, add_zero]

lemma continuous_rotIn (V : Matrix (Fin n) (Fin 2) ℝ) : Continuous (rotIn V) := by
  have : Continuous turn := by
    refine continuous_matrix fun i k => ?_
    fin_cases i <;> fin_cases k <;> simp [turn] <;> fun_prop
  exact continuous_const.add ((continuous_const.matrix_mul this).matrix_mul continuous_const)

/-- The gain after a rotation. -/
lemma trace_rotIn (P : Matrix (Fin p) (Fin n) ℝ) (R : Matrix (Fin n) (Fin q) ℝ) (V : Matrix (Fin n) (Fin 2) ℝ)
    (φ : ℝ) :
    ((P * rotIn V φ * R)ᵀ * (P * rotIn V φ * R)).trace =
      ((P * R)ᵀ * (P * R)).trace + 2 * (turn φ * (Vᵀ * (R * Rᵀ * (Pᵀ * P)) * V)).trace +
        ((Vᵀ * (Pᵀ * P) * V) * turn φ * (Vᵀ * (R * Rᵀ) * V) * (turn φ)ᵀ).trace := by
  set M := turn φ
  have e0 : P * rotIn V φ * R = P * R + P * V * M * Vᵀ * R := by
    rw [rotIn, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
    simp only [Matrix.mul_assoc]; rfl
  have e1 : ((P * R)ᵀ * (P * V * M * Vᵀ * R)).trace = (M * (Vᵀ * (R * Rᵀ * (Pᵀ * P)) * V)).trace := by
    rw [Matrix.trace_mul_comm M]
    rw [show (P * R)ᵀ * (P * V * M * Vᵀ * R) = Rᵀ * (Pᵀ * P * V * M * Vᵀ * R) by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    rw [show Pᵀ * P * V * M * Vᵀ * R * Rᵀ = (Pᵀ * P * V * M) * (Vᵀ * (R * Rᵀ)) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : ((P * V * M * Vᵀ * R)ᵀ * (P * R)).trace = ((P * R)ᵀ * (P * V * M * Vᵀ * R)).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have e3 : ((P * V * M * Vᵀ * R)ᵀ * (P * V * M * Vᵀ * R)).trace =
      ((Vᵀ * (Pᵀ * P) * V) * M * (Vᵀ * (R * Rᵀ) * V) * Mᵀ).trace := by
    rw [show (P * V * M * Vᵀ * R)ᵀ * (P * V * M * Vᵀ * R) =
        (Rᵀ * V * Mᵀ) * (Vᵀ * (Pᵀ * P) * V * M * Vᵀ * R) by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e0, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_add, e2, e1, e3]
  ring

/-- The first derivative of the gain under the rotation. -/
lemma hasDerivAt_trace_rotIn (P : Matrix (Fin p) (Fin n) ℝ) (R : Matrix (Fin n) (Fin q) ℝ)
    (V : Matrix (Fin n) (Fin 2) ℝ) :
    HasDerivAt (fun φ => ((P * rotIn V φ * R)ᵀ * (P * rotIn V φ * R)).trace)
      (2 * ((Vᵀ * (R * Rᵀ * (Pᵀ * P)) * V) 0 1 - (Vᵀ * (R * Rᵀ * (Pᵀ * P)) * V) 1 0)) 0 := by
  simp only [trace_rotIn]
  generalize Vᵀ * (R * Rᵀ * (Pᵀ * P)) * V = G
  generalize Vᵀ * (Pᵀ * P) * V = X
  generalize Vᵀ * (R * Rᵀ) * V = Y
  have h1 : ∀ φ, (turn φ * G).trace = (Real.cos φ - 1) * (G 0 0 + G 1 1) + Real.sin φ * (G 0 1 - G 1 0) := by
    intro φ
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, (turn_apply φ).1,
      (turn_apply φ).2.1, (turn_apply φ).2.2.1, (turn_apply φ).2.2.2]; ring
  have h2 : ∃ α β γ : ℝ, ∀ φ, (X * turn φ * Y * (turn φ)ᵀ).trace =
      α * (Real.cos φ - 1) ^ 2 + β * ((Real.cos φ - 1) * Real.sin φ) + γ * Real.sin φ ^ 2 := by
    refine ⟨X 0 0 * Y 0 0 + X 0 1 * Y 1 0 + X 1 0 * Y 0 1 + X 1 1 * Y 1 1,
      X 0 0 * -(Y 1 0 + Y 0 1) + X 0 1 * (Y 0 0 - Y 1 1) + X 1 0 * (Y 0 0 - Y 1 1) + X 1 1 * (Y 0 1 + Y 1 0),
      X 0 0 * Y 1 1 - X 0 1 * Y 0 1 - X 1 0 * Y 1 0 + X 1 1 * Y 0 0, fun φ => ?_⟩
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, (turn_apply φ).1,
      (turn_apply φ).2.1, (turn_apply φ).2.2.1, (turn_apply φ).2.2.2]; ring
  obtain ⟨α, β, γ, h2⟩ := h2
  simp only [h1, h2]
  have hc : HasDerivAt (fun φ => Real.cos φ - 1) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).sub_const 1
  have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have h3 := ((((hc.mul_const (G 0 0 + G 1 1)).add (hs.mul_const (G 0 1 - G 1 0))).const_mul 2).const_add
    ((P * R)ᵀ * (P * R)).trace).add ((((hc.pow 2).const_mul α).add ((hc.mul hs).const_mul β)).add
      ((hs.pow 2).const_mul γ))
  refine h3.congr_deriv ?_
  simp

/-- The gain under a rotation of two joint eigenvectors. -/
lemma trace_rotIn_of_eigen {P : Matrix (Fin p) (Fin n) ℝ} {R : Matrix (Fin n) (Fin q) ℝ}
    {V : Matrix (Fin n) (Fin 2) ℝ} (hV : Vᵀ * V = 1) {β γ : Fin 2 → ℝ}
    (hB : Pᵀ * P * V = V * Matrix.diagonal β) (hC : R * Rᵀ * V = V * Matrix.diagonal γ) (φ : ℝ) :
    ((P * rotIn V φ * R)ᵀ * (P * rotIn V φ * R)).trace =
      ((P * R)ᵀ * (P * R)).trace - Real.sin φ ^ 2 * ((β 0 - β 1) * (γ 0 - γ 1)) := by
  have hX : Vᵀ * (Pᵀ * P) * V = Matrix.diagonal β := by
    rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hY : Vᵀ * (R * Rᵀ) * V = Matrix.diagonal γ := by
    rw [Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hG : Vᵀ * (R * Rᵀ * (Pᵀ * P)) * V = Matrix.diagonal fun i => γ i * β i := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc (R * Rᵀ), hB, ← Matrix.mul_assoc (R * Rᵀ), hC,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
  rw [trace_rotIn, hX, hY, hG]
  have h := Real.sin_sq_add_cos_sq φ
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, (turn_apply φ).1,
      (turn_apply φ).2.1, (turn_apply φ).2.2.1, (turn_apply φ).2.2.2,
      Matrix.diagonal_apply_eq, (diagonal_two _).1, (diagonal_two _).2]
  have h' : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith
  ring_nf
  rw [h']
  ring

/-- The coordinate vectors at the positions `e`. -/
def coordinateColumns (e : Fin p → Fin n) : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i a => if i = e a then 1 else 0

lemma coordinateColumns_mul (e : Fin p → Fin n) (X : Matrix (Fin n) (Fin n) ℝ) (a b : Fin p) :
    ((coordinateColumns e)ᵀ * X * coordinateColumns e) a b = X (e a) (e b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coordinateColumns, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma coordinateColumns_orth {e : Fin p → Fin n} (he : Function.Injective e) :
    (coordinateColumns e)ᵀ * coordinateColumns e = 1 := by
  ext a b
  have := coordinateColumns_mul e 1 a b
  rw [Matrix.mul_one] at this
  rw [this, Matrix.one_apply, Matrix.one_apply]
  simp only [he.eq_iff]

end plain

/-! ### The product of the later factors -/

variable {N : Network}

/-- The product `T_L ⋯ T_{m+1}` of the factors after the layer `m`. -/
noncomputable def transferSuffix (A : HiddenTuple N) (m : Fin (N.L + 1)) :
    Matrix (Fin (N.dim (Fin.last N.L))) (Fin (N.dim m)) ℝ :=
  Fin.reverseInduction (motive := fun m => Matrix (Fin (N.dim (Fin.last N.L))) (Fin (N.dim m)) ℝ)
    (1 : Matrix (Fin (N.dim (Fin.last N.L))) (Fin (N.dim (Fin.last N.L))) ℝ)
    (fun j P => P * transfer (N.a j) (A j)) m

lemma transferSuffix_last (A : HiddenTuple N) : transferSuffix A (Fin.last N.L) = 1 :=
  Fin.reverseInduction_last ..

lemma transferSuffix_castSucc (A : HiddenTuple N) (j : Fin N.L) :
    transferSuffix A j.castSucc = transferSuffix A j.succ * transfer (N.a j) (A j) :=
  Fin.reverseInduction_castSucc ..

lemma suffix_mul_prefix (A : HiddenTuple N) (m : Fin (N.L + 1)) :
    transferSuffix A m * transferPrefix N A m = fullTransfer N A := by
  induction m using Fin.reverseInduction with
  | last => rw [transferSuffix_last, Matrix.one_mul]; rfl
  | cast j ih => rw [transferSuffix_castSucc, Matrix.mul_assoc, ← transferPrefix_succ, ih]

lemma transferSuffix_congr {A B : HiddenTuple N} (m : Fin (N.L + 1))
    (h : ∀ j : Fin N.L, m.val ≤ j.val → A j = B j) : transferSuffix A m = transferSuffix B m := by
  induction m using Fin.reverseInduction with
  | last => rw [transferSuffix_last, transferSuffix_last]
  | cast j ih =>
    rw [transferSuffix_castSucc, transferSuffix_castSucc, h j (by simp),
      ih fun l hl => h l (by simp at hl ⊢; omega)]

lemma transferPrefix_congr {A B : HiddenTuple N} (m : Fin (N.L + 1))
    (h : ∀ j : Fin N.L, j.val < m.val → A j = B j) : transferPrefix N A m = transferPrefix N B m := by
  induction m using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [transferPrefix_succ, transferPrefix_succ, h j (by simp), ih fun l hl => h l (by simp at hl ⊢; omega)]

/-- The tuple with `A_j` replaced by `A_j O`. -/
def rotated (A : HiddenTuple N) (j : Fin N.L)
    (O : Matrix (Fin (N.dim j.castSucc)) (Fin (N.dim j.castSucc)) ℝ) : HiddenTuple N :=
  Function.update A j (A j * O)

lemma transfer_mul_orth {m n : ℕ} (a : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O * Oᵀ = 1) : transfer a (A * O) = transfer a A * O := by
  have : gramRoot a (A * O) = gramRoot a A := by
    rw [gramRoot, gramRoot, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A, hO, Matrix.mul_one]
  rw [transfer, transfer, this, Matrix.mul_assoc]

lemma tupleGain_rotated (A : HiddenTuple N) (j : Fin N.L)
    {O : Matrix (Fin (N.dim j.castSucc)) (Fin (N.dim j.castSucc)) ℝ} (hO : O * Oᵀ = 1) :
    tupleGain N (rotated A j O) =
      ((transferSuffix A j.castSucc * O * transferPrefix N A j.castSucc)ᵀ *
        (transferSuffix A j.castSucc * O * transferPrefix N A j.castSucc)).trace := by
  have h1 : transferPrefix N (rotated A j O) j.castSucc = transferPrefix N A j.castSucc :=
    transferPrefix_congr _ fun l hl => Function.update_of_ne (by rintro rfl; simp at hl) _ _
  have h2 : transferSuffix (rotated A j O) j.succ = transferSuffix A j.succ :=
    transferSuffix_congr _ fun l hl => Function.update_of_ne (by rintro rfl; simp at hl) _ _
  have h3 : rotated A j O j = A j * O := Function.update_self _ _ _
  rw [tupleGain, ← suffix_mul_prefix _ j.castSucc, transferSuffix_castSucc, h1, h2, h3,
    transfer_mul_orth _ _ hO, transferSuffix_castSucc]
  simp only [Matrix.mul_assoc]

lemma tupleGain_eq_trace (A : HiddenTuple N) (m : Fin (N.L + 1)) :
    tupleGain N A = ((transferSuffix A m * transferPrefix N A m)ᵀ *
      (transferSuffix A m * transferPrefix N A m)).trace := by rw [suffix_mul_prefix]; rfl

lemma rotated_unit {A : HiddenTuple N} (hA : UnitRowTuple N A) (j : Fin N.L)
    {O : Matrix (Fin (N.dim j.castSucc)) (Fin (N.dim j.castSucc)) ℝ} (hO : O * Oᵀ = 1) :
    UnitRowTuple N (rotated A j O) := by
  intro l i
  by_cases hl : l = j
  · subst hl
    rw [show rotated A l O l = A l * O from Function.update_self _ _ _]
    have h1 : (A l * O) * (A l * O)ᵀ = A l * (A l)ᵀ := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (A l), hO, Matrix.mul_one]
    have h2 := congrFun (congrFun h1 i) i
    rw [Matrix.mul_apply, Matrix.mul_apply] at h2
    simp only [Matrix.transpose_apply, ← sq] at h2
    rw [h2, hA l i]
  · rw [show rotated A j O l = A l from Function.update_of_ne hl _ _]; exact hA l i

lemma continuous_rotated (A : HiddenTuple N) (j : Fin N.L) : Continuous (rotated A j) :=
  continuous_const.update j (continuous_const.matrix_mul continuous_id)

lemma rotated_one (A : HiddenTuple N) (j : Fin N.L) : rotated A j 1 = A := by
  rw [rotated, Matrix.mul_one, Function.update_eq_self]

/-- The matrix `B = Pᵀ P` of the later factors. -/
noncomputable def laterGram (A : HiddenTuple N) (m : Fin (N.L + 1)) : Matrix (Fin (N.dim m)) (Fin (N.dim m)) ℝ :=
  (transferSuffix A m)ᵀ * transferSuffix A m

/-- The matrix `C = R Rᵀ` of the earlier factors. -/
noncomputable def earlierGram (A : HiddenTuple N) (m : Fin (N.L + 1)) :
    Matrix (Fin (N.dim m)) (Fin (N.dim m)) ℝ :=
  transferPrefix N A m * (transferPrefix N A m)ᵀ

/-- The two matrices of a layer commute, if the tuple has unit rows and no path improves it. -/
lemma gram_commute {A : HiddenTuple N} (hA : UnitRowTuple N A) (h : ¬ Improvable A) (m : Fin (N.L + 1)) :
    earlierGram A m * laterGram A m = laterGram A m * earlierGram A m := by
  induction m using Fin.lastCases with
  | last => rw [laterGram, transferSuffix_last, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  | cast j =>
    have key : ∀ i k, i ≠ k → (earlierGram A j.castSucc * laterGram A j.castSucc) i k =
        (earlierGram A j.castSucc * laterGram A j.castSucc) k i := by
      intro i k hik
      let V : Matrix (Fin (N.dim j.castSucc)) (Fin 2) ℝ := coordinateColumns ![i, k]
      have hV : Vᵀ * V = 1 := coordinateColumns_orth (by
        intro a b
        fin_cases a <;> fin_cases b <;> simp [hik, Ne.symm hik])
      by_contra hne
      refine h (improvable_of_deriv (γ := fun φ => rotated A j (rotIn V φ))
        ((continuous_rotated A j).comp (continuous_rotIn V)) (by simp only [rotIn_zero, rotated_one])
        (fun φ => rotated_unit hA j (rotIn_orth hV φ))
        (g' := 2 * ((Vᵀ * (earlierGram A j.castSucc * laterGram A j.castSucc) * V) 0 1 -
          (Vᵀ * (earlierGram A j.castSucc * laterGram A j.castSucc) * V) 1 0)) ?_ ?_)
      · simp only [tupleGain_rotated A j (rotIn_orth hV _)]
        exact hasDerivAt_trace_rotIn _ _ V
      · rw [coordinateColumns_mul, coordinateColumns_mul]
        exact mul_ne_zero two_ne_zero (sub_ne_zero.2 hne)
    have hs : (earlierGram A j.castSucc * laterGram A j.castSucc)ᵀ =
        earlierGram A j.castSucc * laterGram A j.castSucc := by
      ext i k
      rw [Matrix.transpose_apply]
      by_cases hik : i = k
      · rw [hik]
      · exact key k i (Ne.symm hik)
    rw [← hs, Matrix.transpose_mul, earlierGram, laterGram, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose]

/-- Joint eigenvectors of the two matrices of a layer are ordered alike, if the tuple has unit rows and no path
improves it. -/
lemma gram_ordered {A : HiddenTuple N} (hA : UnitRowTuple N A) (h : ¬ Improvable A) (m : Fin (N.L + 1))
    {V : Matrix (Fin (N.dim m)) (Fin 2) ℝ} (hV : Vᵀ * V = 1) {β γ : Fin 2 → ℝ}
    (hB : laterGram A m * V = V * Matrix.diagonal β) (hC : earlierGram A m * V = V * Matrix.diagonal γ) :
    0 ≤ (β 0 - β 1) * (γ 0 - γ 1) := by
  induction m using Fin.lastCases with
  | last =>
    rw [laterGram, transferSuffix_last, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul] at hB
    have h1 := congrArg (fun X => Vᵀ * X) hB
    simp only [← Matrix.mul_assoc, hV, Matrix.one_mul] at h1
    have h2 := congrFun (congrFun h1 0) 0
    have h3 := congrFun (congrFun h1 1) 1
    simp at h2 h3
    rw [← h2, ← h3, sub_self, zero_mul]
  | cast j =>
    by_contra! hlt
    have e : ∀ φ, tupleGain N (rotated A j (rotIn V φ)) =
        tupleGain N A - Real.sin φ ^ 2 * ((β 0 - β 1) * (γ 0 - γ 1)) := by
      intro φ
      rw [tupleGain_rotated A j (rotIn_orth hV _), tupleGain_eq_trace A j.castSucc]
      exact trace_rotIn_of_eigen hV hB hC φ
    refine h (improvable_of_curve (γ := fun φ => rotated A j (rotIn V φ)) (half_pos Real.pi_pos)
      ((continuous_rotated A j).comp (continuous_rotIn V)).continuousOn (by simp only [rotIn_zero, rotated_one])
      (fun φ _ => rotated_unit hA j (rotIn_orth hV φ)) (fun φ _ => ?_) ?_)
    · rw [e]; nlinarith [mul_nonneg (sq_nonneg (Real.sin φ)) (neg_nonneg.2 hlt.le)]
    · rw [e, Real.sin_pi_div_two]; linarith

end ExactDropoutLossBarriersBetweenArbitraryDeep
