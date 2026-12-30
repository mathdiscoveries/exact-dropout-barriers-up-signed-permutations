/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.WeightPaths
public import ExactDropoutLossBarriersBetweenArbitraryDeep.UnitDiagonal

/-!
# Hidden signed permutations

The hidden signed permutations form a group that acts on the weights by homeomorphisms. For masks
with the moment conditions the loss does not change. The matrices `A_j` of a live tuple become
`P_j A_j P_{j-1}ᵀ`, with the identity matrix as `P_0`.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set
open scoped Matrix MatrixOrder

universe u

section plain

variable {m n : ℕ}

lemma signedPermMatrix_mul_signedPermMatrix (σ τ : Equiv.Perm (Fin n)) (s t : Fin n → ℤˣ) :
    signedPermMatrix σ s * signedPermMatrix τ t =
      signedPermMatrix (σ.trans τ) fun i => s i * t (σ i) := by
  ext i k
  rw [signedPermMatrix_mul]
  simp only [signedPermMatrix, Matrix.of_apply, Equiv.trans_apply, Units.val_mul, Int.cast_mul, mul_ite, mul_zero]

lemma gram_apply_self (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : (A * Aᵀ) i i = ∑ k, A i k ^ 2 := by
  rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply, sq]

lemma signedPerm_one_eq : signedPermMatrix (1 : Equiv.Perm (Fin n)) (fun _ => 1) = 1 := by
  ext i k
  simp [signedPermMatrix, Matrix.one_apply]

lemma signedPermMatrix_transpose (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) :
    (signedPermMatrix σ s)ᵀ = signedPermMatrix σ.symm fun i => s (σ.symm i) := by
  ext i k
  simp only [Matrix.transpose_apply, signedPermMatrix, Matrix.of_apply]
  by_cases h : σ k = i
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right]
    rintro rfl; exact h (σ.apply_symm_apply i)

lemma signedPermMatrix_transpose_mul (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) :
    (signedPermMatrix σ s)ᵀ * signedPermMatrix σ s = 1 :=
  mul_eq_one_comm.1 (signedPermMatrix_mul_transpose σ s)

/-- The conjugate of a matrix by a signed permutation, entry by entry. -/
lemma signedPerm_conj (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) (C : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    (signedPermMatrix σ s * C * (signedPermMatrix σ s)ᵀ) i k =
      ((s i : ℤ) : ℝ) * ((s k : ℤ) : ℝ) * C (σ i) (σ k) := by
  have h : ∀ X : Matrix (Fin n) (Fin n) ℝ, (X * (signedPermMatrix σ s)ᵀ) i k =
      (signedPermMatrix σ s * Xᵀ) k i := fun X => by
    rw [← Matrix.transpose_apply (signedPermMatrix σ s * Xᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [h, signedPermMatrix_mul, Matrix.transpose_apply, signedPermMatrix_mul]
  ring

/-- Taking the diagonal part commutes with the conjugation. -/
lemma signedPerm_conj_diagonal (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) (d : Fin n → ℝ) :
    signedPermMatrix σ s * Matrix.diagonal d * (signedPermMatrix σ s)ᵀ = Matrix.diagonal fun i => d (σ i) := by
  ext i k
  rw [signedPerm_conj, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : i = k
  · subst h
    have := unit_sq (s i)
    simp [this]
  · simp [h]

lemma diagonal_mul_signedPerm (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) (d : Fin n → ℝ) :
    (Matrix.diagonal fun i => d (σ i)) * signedPermMatrix σ s = signedPermMatrix σ s * Matrix.diagonal d := by
  rw [← signedPerm_conj_diagonal σ s d, Matrix.mul_assoc, signedPermMatrix_transpose_mul, Matrix.mul_one]

lemma gramRoot_conj {a : ℝ} (ha : 0 < a) (A : Matrix (Fin m) (Fin n) ℝ) {O : Matrix (Fin m) (Fin m) ℝ}
    {O' : Matrix (Fin n) (Fin n) ℝ} (hO : O * Oᵀ = 1) (hO' : O'ᵀ * O' = 1) :
    gramRoot a (O * A * O'ᵀ) = O * gramRoot a A * Oᵀ := by
  have hO1 : Oᵀ * O = 1 := mul_eq_one_comm.1 hO
  have h1 : (O * gramRoot a A * Oᵀ).PosSemidef := by
    have := (gramRoot_posSemidef a A).mul_mul_conjTranspose_same O
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have h2 : (O * gramRoot a A * Oᵀ) * (O * gramRoot a A * Oᵀ) =
      (O * A * O'ᵀ) * (O * A * O'ᵀ)ᵀ + a • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    calc _ = O * (gramRoot a A * (Oᵀ * O) * gramRoot a A) * Oᵀ := by simp only [Matrix.mul_assoc]
      _ = O * (A * Aᵀ) * Oᵀ + a • (O * Oᵀ) := by
          rw [hO1, Matrix.mul_one, gramRoot_mul_self ha, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
            Matrix.mul_one, Matrix.smul_mul]
      _ = O * (A * (O'ᵀ * O') * Aᵀ) * Oᵀ + a • (O * Oᵀ) := by rw [hO', Matrix.mul_one]
      _ = _ := by
          rw [hO, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
  rw [gramRoot, ← h2]
  exact CFC.sqrt_mul_self _ (Matrix.nonneg_iff_posSemidef.2 h1)

end plain

variable {N : Network}

lemma symmetryMatrix_orth (P : HiddenSymmetry N) (m : Fin (N.L + 1)) :
    symmetryMatrix N P m * (symmetryMatrix N P m)ᵀ = 1 := by
  induction m using Fin.cases with
  | zero => exact (by simp : (1 : Matrix (Fin N.d) (Fin N.d) ℝ) * 1ᵀ = 1)
  | succ j => exact signedPermMatrix_mul_transpose _ _

lemma symmetryMatrix_orth' (P : HiddenSymmetry N) (m : Fin (N.L + 1)) :
    (symmetryMatrix N P m)ᵀ * symmetryMatrix N P m = 1 := mul_eq_one_comm.1 (symmetryMatrix_orth P m)

/-- The product of two hidden symmetries. -/
def symmMul (P Q : HiddenSymmetry N) : HiddenSymmetry N :=
  fun j => ((P j).1.trans (Q j).1, fun i => (P j).2 i * (Q j).2 ((P j).1 i))

/-- The inverse hidden symmetry. -/
def symmInv (P : HiddenSymmetry N) : HiddenSymmetry N :=
  fun j => ((P j).1.symm, fun i => (P j).2 ((P j).1.symm i))

/-- The trivial hidden symmetry. -/
def symmOne (N : Network) : HiddenSymmetry N := fun _ => (1, fun _ => 1)

lemma symmetryMatrix_mul (P Q : HiddenSymmetry N) (m : Fin (N.L + 1)) :
    symmetryMatrix N (symmMul P Q) m = symmetryMatrix N P m * symmetryMatrix N Q m := by
  induction m using Fin.cases with
  | zero => exact (by simp : (1 : Matrix (Fin N.d) (Fin N.d) ℝ) = 1 * 1)
  | succ j => exact (signedPermMatrix_mul_signedPermMatrix _ _ _ _).symm

lemma symmetryMatrix_inv (P : HiddenSymmetry N) (m : Fin (N.L + 1)) :
    symmetryMatrix N (symmInv P) m = (symmetryMatrix N P m)ᵀ := by
  induction m using Fin.cases with
  | zero => exact (by simp : (1 : Matrix (Fin N.d) (Fin N.d) ℝ) = 1ᵀ)
  | succ j => exact (signedPermMatrix_transpose _ _).symm

lemma symmetryMatrix_one (m : Fin (N.L + 1)) : symmetryMatrix N (symmOne N) m = 1 := by
  induction m using Fin.cases with
  | zero => rfl
  | succ j => exact signedPerm_one_eq

lemma act_act (P Q : HiddenSymmetry N) (W : Weights N) : act N P (act N Q W) = act N (symmMul P Q) W := by
  refine Prod.ext (funext fun j => ?_) ?_
  · simp only [act, symmetryMatrix_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  · simp only [act, symmetryMatrix_mul, Matrix.transpose_mul, Matrix.mul_assoc]

lemma act_one (W : Weights N) : act N (symmOne N) W = W := by
  refine Prod.ext (funext fun j => ?_) ?_
  · simp only [act, symmetryMatrix_one, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]
  · simp only [act, symmetryMatrix_one, Matrix.transpose_one, Matrix.mul_one]

lemma act_inv (P : HiddenSymmetry N) (W : Weights N) : act N (symmInv P) (act N P W) = W := by
  rw [act_act]
  have h : ∀ m, symmetryMatrix N (symmMul (symmInv P) P) m = 1 := fun m => by
    rw [symmetryMatrix_mul, symmetryMatrix_inv, symmetryMatrix_orth']
  refine Prod.ext (funext fun j => ?_) ?_
  · simp only [act, h, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]
  · simp only [act, h, Matrix.transpose_one, Matrix.mul_one]

lemma continuous_act (P : HiddenSymmetry N) : Continuous (act N P) :=
  (continuous_pi fun j => (continuous_const.matrix_mul ((continuous_apply j).comp continuous_fst)).matrix_mul
    continuous_const).prodMk (continuous_snd.matrix_mul continuous_const)

lemma meanPrefix_act (P : HiddenSymmetry N) (W : Weights N) (m : Fin (N.L + 1)) :
    meanPrefix N (act N P W) m = symmetryMatrix N P m * meanPrefix N W m := by
  induction m using Fin.induction with
  | zero => exact (by simp : (1 : Matrix (Fin N.d) (Fin N.d) ℝ) = 1 * 1)
  | succ j ih =>
    rw [meanPrefix_succ, meanPrefix_succ, ih]
    change symmetryMatrix N P j.succ * W.1 j * (symmetryMatrix N P j.castSucc)ᵀ * _ = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (symmetryMatrix N P j.castSucc), symmetryMatrix_orth',
      Matrix.one_mul, Matrix.mul_assoc]

lemma secondMoment_act (P : HiddenSymmetry N) (W : Weights N) (m : Fin (N.L + 1)) :
    secondMoment N (act N P W) m = symmetryMatrix N P m * secondMoment N W m * (symmetryMatrix N P m)ᵀ := by
  induction m using Fin.induction with
  | zero => exact (by simp : (1 : Matrix (Fin N.d) (Fin N.d) ℝ) = 1 * 1 * 1ᵀ)
  | succ j ih =>
    have e : (act N P W).1 j * secondMoment N (act N P W) j.castSucc * ((act N P W).1 j)ᵀ =
        symmetryMatrix N P j.succ * (W.1 j * secondMoment N W j.castSucc * (W.1 j)ᵀ) *
          (symmetryMatrix N P j.succ)ᵀ := by
      rw [ih]
      change symmetryMatrix N P j.succ * W.1 j * (symmetryMatrix N P j.castSucc)ᵀ * _ *
        (symmetryMatrix N P j.succ * W.1 j * (symmetryMatrix N P j.castSucc)ᵀ)ᵀ = _
      set O := symmetryMatrix N P j.castSucc
      have hO : Oᵀ * O = 1 := symmetryMatrix_orth' P _
      calc _ = symmetryMatrix N P j.succ * W.1 j * (Oᵀ * O) * secondMoment N W j.castSucc * (Oᵀ * O) *
            (W.1 j)ᵀ * (symmetryMatrix N P j.succ)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = _ := by rw [hO, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [secondMoment_succ, secondMoment_succ, e]
    generalize W.1 j * secondMoment N W j.castSucc * (W.1 j)ᵀ = C
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    refine Eq.trans ?_ (signedPerm_conj_diagonal (P j).1 (P j).2 fun i => C i i).symm
    congr 1; funext i
    refine (signedPerm_conj (P j).1 (P j).2 C i i).trans ?_
    rw [unit_sq, one_mul]

section loss

variable {Ω : Type u} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ}

lemma loss_act (hξ : IsMaskFamily N μ ξ) (P : HiddenSymmetry N) (W : Weights N) :
    loss N μ ξ (act N P W) = loss N μ ξ W := by
  rw [loss_eq hξ, loss_eq hξ, meanPrefix_act, secondMoment_act]
  change (N.d : ℝ) - 2 * (W.2 * (symmetryMatrix N P (Fin.last N.L))ᵀ * _).trace +
    (W.2 * (symmetryMatrix N P (Fin.last N.L))ᵀ * _ * (W.2 * (symmetryMatrix N P (Fin.last N.L))ᵀ)ᵀ).trace = _
  set O := symmetryMatrix N P (Fin.last N.L)
  have hO : Oᵀ * O = 1 := symmetryMatrix_orth' P _
  have e1 : W.2 * Oᵀ * (O * meanPrefix N W (Fin.last N.L)) = W.2 * meanPrefix N W (Fin.last N.L) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO, Matrix.one_mul]
  have e2 : W.2 * Oᵀ * (O * secondMoment N W (Fin.last N.L) * Oᵀ) * (W.2 * Oᵀ)ᵀ =
      W.2 * secondMoment N W (Fin.last N.L) * W.2ᵀ := by
    calc _ = W.2 * (Oᵀ * O) * secondMoment N W (Fin.last N.L) * (Oᵀ * O) * W.2ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = _ := by rw [hO, Matrix.mul_one, Matrix.mul_one]
  rw [e1, e2]

/-- A path within a sublevel set is moved by a symmetry. -/
lemma joinedIn_act (hξ : IsMaskFamily N μ ξ) (P : HiddenSymmetry N) {h : ℝ} {W W' : Weights N}
    (hj : JoinedIn {X | loss N μ ξ X ≤ h} W W') : JoinedIn {X | loss N μ ξ X ≤ h} (act N P W) (act N P W') :=
  (hj.map (continuous_act P).continuousOn).mono (by
    rintro _ ⟨X, hX, rfl⟩
    rw [mem_ofPred_eq, loss_act hξ]; exact hX)

lemma joinedModSymm_iff {h : ℝ} {W W' : Weights N} :
    JoinedModSymm N μ ξ h W W' ↔ ∃ P, JoinedIn {X | loss N μ ξ X ≤ h} W (act N P W') :=
  ⟨fun ⟨P, γ, hγ⟩ => ⟨P, γ, hγ⟩, fun ⟨P, γ, hγ⟩ => ⟨P, γ, hγ⟩⟩

lemma JoinedModSymm.of_joinedIn {h : ℝ} {W W' : Weights N} (hj : JoinedIn {X | loss N μ ξ X ≤ h} W W') :
    JoinedModSymm N μ ξ h W W' := joinedModSymm_iff.2 ⟨symmOne N, by rwa [act_one]⟩

lemma JoinedModSymm.symm (hξ : IsMaskFamily N μ ξ) {h : ℝ} {W W' : Weights N}
    (hj : JoinedModSymm N μ ξ h W W') : JoinedModSymm N μ ξ h W' W := by
  obtain ⟨P, hP⟩ := joinedModSymm_iff.1 hj
  refine joinedModSymm_iff.2 ⟨symmInv P, ?_⟩
  have := joinedIn_act hξ (symmInv P) hP
  rw [act_inv] at this
  exact this.symm

lemma JoinedModSymm.trans (hξ : IsMaskFamily N μ ξ) {h : ℝ} {W W' W'' : Weights N}
    (hj : JoinedModSymm N μ ξ h W W') (hj' : JoinedModSymm N μ ξ h W' W'') : JoinedModSymm N μ ξ h W W'' := by
  obtain ⟨P, hP⟩ := joinedModSymm_iff.1 hj
  obtain ⟨Q, hQ⟩ := joinedModSymm_iff.1 hj'
  refine joinedModSymm_iff.2 ⟨symmMul P Q, ?_⟩
  have := joinedIn_act hξ P hQ
  rw [act_act] at this
  exact hP.trans this

end loss

/-- The tuple `P_j A_j P_{j-1}ᵀ`. -/
def actTuple (P : HiddenSymmetry N) (A : HiddenTuple N) : HiddenTuple N :=
  fun j => symmetryMatrix N P j.succ * A j * (symmetryMatrix N P j.castSucc)ᵀ

lemma scaledRoot_act (P : HiddenSymmetry N) (A : HiddenTuple N)
    (S : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ) (m : Fin (N.L + 1)) :
    scaledRoot N (actTuple P A) (fun j i => S j ((P j).1 i)) m =
      symmetryMatrix N P m * scaledRoot N A S m * (symmetryMatrix N P m)ᵀ := by
  induction m using Fin.cases with
  | zero => exact (by simp : (1 : Matrix (Fin N.d) (Fin N.d) ℝ) = 1 * 1 * 1ᵀ)
  | succ j =>
    rw [scaledRoot_succ, scaledRoot_succ, actTuple,
      gramRoot_conj (N.a_pos j) (A j) (symmetryMatrix_orth P j.succ) (symmetryMatrix_orth P j.castSucc |> fun h =>
        mul_eq_one_comm.1 h), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 2
    exact diagonal_mul_signedPerm (P j).1 (P j).2 (S j)

/-- The factors of a tuple moved by a symmetry. -/
lemma Factors.act {W : Weights N} {A : HiddenTuple N} {S : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ}
    (h : Factors N W A S) (P : HiddenSymmetry N) :
    Factors N (act N P W) (actTuple P A) fun j i => S j ((P j).1 i) := by
  refine ⟨fun j i => h.pos _ _, fun j i => ?_, fun j => ?_⟩
  · have h1 : actTuple P A j * (actTuple P A j)ᵀ =
        symmetryMatrix N P j.succ * (A j * (A j)ᵀ) * (symmetryMatrix N P j.succ)ᵀ := by
      calc _ = symmetryMatrix N P j.succ * A j * ((symmetryMatrix N P j.castSucc)ᵀ *
            symmetryMatrix N P j.castSucc) * (A j)ᵀ * (symmetryMatrix N P j.succ)ᵀ := by
            simp only [actTuple, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = _ := by rw [symmetryMatrix_orth', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h2 := (congrFun (congrFun h1 i) i).trans (signedPerm_conj (P j).1 (P j).2 (A j * (A j)ᵀ) i i)
    rw [unit_sq, one_mul] at h2
    exact (gram_apply_self _ i).symm.trans (h2.trans ((gram_apply_self _ _).trans (h.unit j _)))
  · rw [scaledRoot_act]
    change symmetryMatrix N P j.succ * W.1 j * (symmetryMatrix N P j.castSucc)ᵀ * _ = _
    calc _ = symmetryMatrix N P j.succ * (W.1 j * ((symmetryMatrix N P j.castSucc)ᵀ *
          symmetryMatrix N P j.castSucc) * scaledRoot N A S j.castSucc) * (symmetryMatrix N P j.castSucc)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = symmetryMatrix N P j.succ * Matrix.diagonal (S j) * A j * (symmetryMatrix N P j.castSucc)ᵀ := by
          rw [symmetryMatrix_orth', Matrix.mul_one, h.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [actTuple, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
          congr 2
          exact (diagonal_mul_signedPerm (P j).1 (P j).2 (S j)).symm

lemma normalizedWeight_act {W : Weights N} (hW : IsLive N W) (P : HiddenSymmetry N) :
    IsLive N (act N P W) ∧ normalizedWeight N (act N P W) = actTuple P (normalizedWeight N W) := by
  have h := (factors_of_isLive hW).act P
  exact ⟨h.isLive, h.unique.1⟩

end ExactDropoutLossBarriersBetweenArbitraryDeep
