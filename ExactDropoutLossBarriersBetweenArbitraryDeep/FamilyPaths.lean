/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Families

/-!
# Paths within and between the uniform families

Each family `E_r` is connected up to hidden signed permutations, and the families `E_{k-1}` and `E_k` are
joined at the level `H_k`. The first part takes the place of the statement on the
uniform spectra in Section 3 of the written proof, and the second is the curve of Section 4.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set
open scoped Matrix

universe u

variable {N : Network} {r : ℕ}

lemma nodeFrame_act (P : HiddenSymmetry N) (U : Matrix (Fin N.d) (Fin r) ℝ)
    (F : ∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ) (E : Matrix (Fin r) (Fin r) ℝ) (m : Fin (N.L + 1)) :
    nodeFrame (U * E) (fun j => signedPermMatrix (P j).1 (P j).2 * (F j * E)) m =
      symmetryMatrix N P m * (nodeFrame U F m * E) := by
  induction m using Fin.cases with
  | zero =>
    have : ∀ {n : ℕ} (X : Matrix (Fin n) (Fin r) ℝ), X = (1 : Matrix (Fin n) (Fin n) ℝ) * X := fun X =>
      (Matrix.one_mul X).symm
    exact this (U * E)
  | succ j => rfl

/-- A symmetry of the hidden units and a common rotation of the channels. -/
lemma act_familyWeights (P : HiddenSymmetry N) (U : Matrix (Fin N.d) (Fin r) ℝ)
    (F : ∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ) {E : Matrix (Fin r) (Fin r) ℝ} (hE : E * Eᵀ = 1) :
    act N P (familyWeights N r U F) =
      familyWeights N r (U * E) fun j => signedPermMatrix (P j).1 (P j).2 * (F j * E) := by
  have key : ∀ {n p : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (O' : Matrix (Fin p) (Fin p) ℝ)
      (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin p) (Fin r) ℝ),
      (O * (X * E)) * (O' * (Y * E))ᵀ = O * (X * Yᵀ) * O'ᵀ := by
    intro n p O O' X Y
    calc _ = O * (X * (E * Eᵀ) * Yᵀ) * O'ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hE, Matrix.mul_one]
  have key' : ∀ {n p : ℕ} (O' : Matrix (Fin p) (Fin p) ℝ)
      (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin p) (Fin r) ℝ),
      (X * E) * (O' * (Y * E))ᵀ = (X * Yᵀ) * O'ᵀ := by
    intro n p O' X Y
    have := key 1 O' X Y
    rwa [Matrix.one_mul, Matrix.one_mul] at this
  refine Prod.ext (funext fun j => ?_) ?_
  · change symmetryMatrix N P j.succ * ((nodeMass N r j.castSucc)⁻¹ •
        (nodeFrame U F j.succ * (nodeFrame U F j.castSucc)ᵀ)) * (symmetryMatrix N P j.castSucc)ᵀ =
      (nodeMass N r j.castSucc)⁻¹ •
        (nodeFrame (U * E) (fun j => signedPermMatrix (P j).1 (P j).2 * (F j * E)) j.succ *
          (nodeFrame (U * E) (fun j => signedPermMatrix (P j).1 (P j).2 * (F j * E)) j.castSucc)ᵀ)
    rw [nodeFrame_act, nodeFrame_act, key, Matrix.mul_smul, Matrix.smul_mul]
  · change ((gain N (uniformRow N r) / nodeMass N r (Fin.last N.L)) • (U * (nodeFrame U F (Fin.last N.L))ᵀ)) *
        (symmetryMatrix N P (Fin.last N.L))ᵀ = (gain N (uniformRow N r) / nodeMass N r (Fin.last N.L)) •
      ((U * E) * (nodeFrame (U * E) (fun j => signedPermMatrix (P j).1 (P j).2 * (F j * E)) (Fin.last N.L))ᵀ)
    rw [nodeFrame_act, key', Matrix.smul_mul]

lemma FamilyData.act {U : Matrix (Fin N.d) (Fin r) ℝ} {F : ∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ}
    (h : FamilyData N r U F) (P : HiddenSymmetry N) {E : Matrix (Fin r) (Fin r) ℝ} (hE : E * Eᵀ = 1) :
    FamilyData N r (U * E) fun j => signedPermMatrix (P j).1 (P j).2 * (F j * E) := by
  have hE' : Eᵀ * E = 1 := mul_eq_one_comm.1 hE
  refine ⟨?_, fun j i => ?_, fun j => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, h.orth, Matrix.one_mul, hE']
  · have h1 : ∀ k, (signedPermMatrix (P j).1 (P j).2 * (F j * E)) i k ^ 2 = (F j * E) ((P j).1 i) k ^ 2 := by
      intro k
      rw [signedPermMatrix_mul, mul_pow, sq (((P j).2 i : ℤ) : ℝ), unit_sq, one_mul]
    rw [Finset.sum_congr rfl fun k _ => h1 k, ← gram_apply_self, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc E, hE, Matrix.one_mul, gram_apply_self, h.row]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (signedPermMatrix _ _)ᵀ,
      signedPermMatrix_transpose_mul, Matrix.one_mul, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (F j)ᵀ, h.frame, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hE']

lemma act_mem {W : Weights N} (P : HiddenSymmetry N) (hW : W ∈ uniformFamily N r) :
    act N P W ∈ uniformFamily N r := by
  obtain ⟨U, F, h, rfl⟩ := mem_uniformFamily.1 hW
  have hE : (1 : Matrix (Fin r) (Fin r) ℝ) * 1ᵀ = 1 := by simp
  exact mem_uniformFamily.2 ⟨_, _, h.act P hE, act_familyWeights P U F hE⟩

lemma continuous_familyWeights : Continuous fun p : Matrix (Fin N.d) (Fin r) ℝ ×
    (∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ) => familyWeights N r p.1 p.2 := by
  have h1 : ∀ m, Continuous fun p : Matrix (Fin N.d) (Fin r) ℝ ×
      (∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ) => nodeFrame p.1 p.2 m := by
    intro m
    induction m using Fin.cases with
    | zero => exact continuous_fst
    | succ j => exact (continuous_apply j).comp continuous_snd
  refine (continuous_pi fun j => ?_).prodMk ?_
  · have h2 := (h1 j.succ).matrix_mul (h1 j.castSucc).matrix_transpose
    exact h2.const_smul ((nodeMass N r j.castSucc)⁻¹)
  · have h2 := (continuous_fst (X := Matrix (Fin N.d) (Fin r) ℝ)).matrix_mul (h1 (Fin.last N.L)).matrix_transpose
    exact h2.const_smul (gain N (uniformRow N r) / nodeMass N r (Fin.last N.L))

/-! ### Completion to square matrices -/

lemma exists_square {n : ℕ} (hn : r ≤ n) {U : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 ∧ U = Q.submatrix id (Fin.castLE hn) := by
  obtain ⟨Q, l, h1, -, h2, -⟩ := exists_eigen_completion (H := (0 : Matrix (Fin n) (Fin n) ℝ)) (by simp)
    (x := fun _ => 0) hU (by simp) (Fin.castLE_injective hn)
  exact ⟨Q, h1, h2⟩

/-- The spectrum `(c, …, c, 0, …, 0)`. -/
def headList {n : ℕ} (r : ℕ) (c : ℝ) (k : Fin n) : ℝ := if k.val < r then c else 0

lemma sum_headList {n : ℕ} (hn : r ≤ n) (c : ℝ) (f : Fin n → ℝ) :
    ∑ k, f k * headList r c k = c * ∑ k, f (Fin.castLE hn k) := by
  simp only [headList, mul_ite, mul_zero]
  rw [← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun k _ => Fin.castLE hn k) (fun k _ => ?_) (fun _ _ _ _ h => Fin.castLE_injective hn h)
    (fun k hk => ?_) fun k _ => mul_comm _ _
  · simp
  · exact ⟨⟨k, (Finset.mem_filter.1 hk).2⟩, Finset.mem_univ _, rfl⟩

/-- The first `r` columns of each matrix `Q_j`, scaled by `√(n_j / r)`. -/
noncomputable def headFrames (hr : ∀ j : Fin N.L, r ≤ N.dim j.succ)
    (Q : ∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ) (j : Fin N.L) :
    Matrix (Fin (N.n j)) (Fin r) ℝ := √(uniformRow N r j) • (Q j).submatrix id (Fin.castLE (hr j))

lemma headFrame_spec {n : ℕ} (hn : r ≤ n) {c : ℝ} (hc : 0 < c) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : UnitDiag (headList r c) Q) :
    (∀ i, ∑ k, (√c • Q.submatrix id (Fin.castLE hn)) i k ^ 2 = 1) ∧
      (√c • Q.submatrix id (Fin.castLE hn))ᵀ * (√c • Q.submatrix id (Fin.castLE hn)) =
        c • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  constructor
  · intro i
    rw [← hQ.2 i, sum_headList hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (√c * Q i (Fin.castLE hn k)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt hc.le]
  · have := congrArg (fun X => X.submatrix (Fin.castLE hn) (Fin.castLE hn)) (mul_eq_one_comm.1 hQ.1)
    simp only [Matrix.submatrix_one _ (Fin.castLE_injective hn)] at this
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc.le, ← this]
    congr 1

lemma exists_headFrame {n : ℕ} (hn : r ≤ n) {c : ℝ} (hc : 0 < c) {F : Matrix (Fin n) (Fin r) ℝ}
    (h1 : ∀ i, ∑ k, F i k ^ 2 = 1) (h2 : Fᵀ * F = c • (1 : Matrix (Fin r) (Fin r) ℝ)) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, UnitDiag (headList r c) Q ∧ F = √c • Q.submatrix id (Fin.castLE hn) := by
  obtain ⟨Q, hQ, he⟩ := exists_square hn (smul_gram hc h2)
  have hF : F = √c • Q.submatrix id (Fin.castLE hn) := by
    rw [← he, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hc).ne', one_smul]
  refine ⟨Q, ⟨hQ, fun i => ?_⟩, hF⟩
  rw [sum_headList hn, ← h1 i, hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = (√c * Q i (Fin.castLE hn k)) ^ 2
  rw [mul_pow, Real.sq_sqrt hc.le]

/-- **The family is connected up to a symmetry.** -/
theorem joinedIn_uniformFamily (hr : 1 ≤ r) (hrD : r ≤ maxRank N) {W W' : Weights N}
    (hW : W ∈ uniformFamily N r) (hW' : W' ∈ uniformFamily N r) :
    ∃ P : HiddenSymmetry N, JoinedIn (uniformFamily N r) W (act N P W') := by
  obtain ⟨U, F, h, rfl⟩ := mem_uniformFamily.1 hW
  obtain ⟨U', F', h', rfl⟩ := mem_uniformFamily.1 hW'
  have hd : r ≤ N.d := le_dim_of_le_maxRank hrD 0
  have hn : ∀ j : Fin N.L, r ≤ N.dim j.succ := fun j => le_dim_of_le_maxRank hrD j.succ
  -- the matrix `U` up to signs
  obtain ⟨Q0, hQ0, hU⟩ := exists_square hd h.orth
  obtain ⟨Q0', hQ0', hU'⟩ := exists_square hd h'.orth
  have hon : ∀ {Q : Matrix (Fin N.d) (Fin N.d) ℝ}, Q * Qᵀ = 1 →
      Orthonormal ℝ fun k => (WithLp.toLp 2 fun c => Q c k : EuclideanSpace ℝ (Fin N.d)) := by
    intro Q hQ
    refine orthonormal_iff_ite.2 fun i k => ?_
    have hQ' : Qᵀ * Q = 1 := mul_eq_one_comm.1 hQ
    have := congrFun (congrFun hQ' i) k
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [toLp_inner, ← this]; rfl
  obtain ⟨s, hs⟩ := joinedIn_orthonormal (by simp) (hon hQ0) (hon hQ0')
  let ε : Fin r → ℝ := fun i => ((s (Fin.castLE hd i) : ℤ) : ℝ)
  let E : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal ε
  have hE : E * Eᵀ = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact unit_sq _
  -- the matrices `F_j` up to signed permutations
  choose Q hQ hF using fun j : Fin N.L => exists_headFrame (hn j) (uniformRow_pos (N := N) hr j) (h.row j) (h.frame j)
  choose Q' hQ' hF' using fun j : Fin N.L =>
    exists_headFrame (hn j) (uniformRow_pos (N := N) hr j) (h'.row j) (h'.frame j)
  let e : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℤˣ := fun j k =>
    if hk : k.val < r then s (Fin.castLE hd ⟨k, hk⟩) else 1
  let Q'' : ∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ := fun j =>
    Q' j * Matrix.diagonal fun k => ((e j k : ℤ) : ℝ)
  have hQ'' : ∀ j, UnitDiag (headList r (uniformRow N r j)) (Q'' j) := by
    intro j
    refine ⟨?_, fun i => ?_⟩
    · have h1 : (Matrix.diagonal fun k => ((e j k : ℤ) : ℝ)) * (Matrix.diagonal fun k => ((e j k : ℤ) : ℝ)) = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; funext k; exact unit_sq _
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _),
        h1, Matrix.one_mul, (hQ' j).1]
    · rw [← (hQ' j).2 i]
      have h1 : ∀ {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℤˣ) (i k : Fin n),
          (X * Matrix.diagonal fun k => ((e k : ℤ) : ℝ)) i k ^ 2 = X i k ^ 2 := fun X e i k => by
        rw [Matrix.mul_diagonal, mul_pow, sq ((e k : ℤ) : ℝ), unit_sq, mul_one]
      exact Finset.sum_congr rfl fun k _ => congrArg (· * _) (h1 (Q' j) (e j) i k)
  obtain ⟨(P : HiddenSymmetry N), hP⟩ := joinedIn_fiber (l := fun _ j => headList r (uniformRow N r j)) (z := 0)
    ⟨le_rfl, zero_le_one⟩ hQ hQ''
  have hFe : headFrames hn Q = F := funext fun j => (hF j).symm
  have hFe' : headFrames hn (signAct P Q'') = fun j => signedPermMatrix (P j).1 (P j).2 * (F' j * E) := by
    funext j
    have h1 : ∀ {n : ℕ} (hn : r ≤ n) (c : ℝ) (O R : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ),
        (∀ i, e (Fin.castLE hn i) = ε i) → c • (O * (R * Matrix.diagonal e)).submatrix id (Fin.castLE hn) =
          O * ((c • R.submatrix id (Fin.castLE hn)) * E) := by
      intro n hn c O R e he
      rw [Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      ext i k
      rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal, he]; rfl
    refine (h1 (hn j) _ (signedPermMatrix (P j).1 (P j).2) (Q' j) _ fun i => ?_).trans (by rw [← hF' j]; rfl)
    simp [e, ε]; rfl
  refine ⟨P, ?_⟩
  rw [act_familyWeights P U' F' hE]
  -- first the frames, then `U`
  have step1 : JoinedIn (uniformFamily N r) (familyWeights N r U F)
      (familyWeights N r U fun j => signedPermMatrix (P j).1 (P j).2 * (F' j * E)) := by
    have h1 : Continuous fun p : ℝ × (∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ) =>
        familyWeights N r U (headFrames hn p.2) := by
      refine continuous_familyWeights.comp (continuous_const.prodMk (continuous_pi fun j => ?_))
      have h2 : Continuous fun p : ℝ × (∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ) =>
          p.2 j := (continuous_apply j).comp continuous_snd
      exact (h2.matrix_submatrix id (Fin.castLE (hn j))).const_smul (√(uniformRow N r j))
    have h2 := hP.map h1.continuousOn
    rw [hFe, hFe'] at h2
    refine h2.mono ?_
    rintro _ ⟨p, hp, rfl⟩
    have h3 := fun j => headFrame_spec (hn j) (uniformRow_pos (N := N) hr j) (hp.2 j)
    exact mem_uniformFamily.2 ⟨U, _, ⟨h.orth, fun j => (h3 j).1, fun j => (h3 j).2⟩, rfl⟩
  have step2 : JoinedIn (uniformFamily N r)
      (familyWeights N r U fun j => signedPermMatrix (P j).1 (P j).2 * (F' j * E))
      (familyWeights N r (U' * E) fun j => signedPermMatrix (P j).1 (P j).2 * (F' j * E)) := by
    have h1 : Continuous fun b : Fin N.d → EuclideanSpace ℝ (Fin N.d) =>
        familyWeights N r (columns fun i : Fin r => b (Fin.castLE hd i))
          fun j => signedPermMatrix (P j).1 (P j).2 * (F' j * E) := by
      refine continuous_familyWeights.comp (Continuous.prodMk ?_ continuous_const)
      exact continuous_matrix fun c i => (PiLp.continuous_apply 2 _ c).comp (continuous_apply (Fin.castLE hd i))
    have h2 := hs.map h1.continuousOn
    have e1 : (columns fun i : Fin r => (WithLp.toLp 2 fun c => Q0 c (Fin.castLE hd i) :
        EuclideanSpace ℝ (Fin N.d))) = U := by rw [hU]; rfl
    have e2 : (columns fun i : Fin r => signFrame s (fun k => (WithLp.toLp 2 fun c => Q0' c k :
        EuclideanSpace ℝ (Fin N.d))) (Fin.castLE hd i)) = U' * E := by
      rw [hU']
      ext c i
      rw [Matrix.mul_diagonal]
      exact mul_comm _ _
    rw [e1, e2] at h2
    refine h2.mono ?_
    rintro _ ⟨b, hb, rfl⟩
    have h3 := h'.act P hE
    exact mem_uniformFamily.2 ⟨_, _, ⟨columns_orth (hb.comp _ (Fin.castLE_injective hd)), h3.row, h3.frame⟩, rfl⟩
  exact step1.trans step2

/-! ### The edge between two families -/

lemma barrier_spec {k : ℕ} (hk : 2 ≤ k) (hkD : k ≤ maxRank N) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    N.d - barrier N k ≤ edgeGain N k z := by
  obtain ⟨y, ⟨hy, hmin⟩, -⟩ := (barrier_heights N k hk hkD).2.1
  rw [barrier, sInf_image_of_isMinOn hy hmin, sub_sub_cancel]
  exact hmin hz

section loss

variable {Ω : Type u} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ}

/-- **The edge.** Some tuple of `E_k` is joined to some tuple of `E_{k-1}` at the level `H_k`. -/
theorem joinedIn_edge (hξ : IsMaskFamily N μ ξ) {k : ℕ} (hk : 2 ≤ k) (hkD : k ≤ maxRank N) :
    ∃ W ∈ uniformFamily N k, ∃ W' ∈ uniformFamily N (k - 1),
      JoinedIn {X | loss N μ ξ X ≤ barrier N k} W W' := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hk1' : 1 ≤ k - 1 := by omega
  have hkr : (0 : ℝ) < (k : ℝ) - 1 := by linarith [one_le_sub_one hk]
  obtain ⟨U, hU1, hU2⟩ := exists_uniform_tuple (N := N) hk1 hkD
  have hA := channelTuple_unit hU1 hU2
  have hc := channels_channelTuple hU1 fun _ : Fin k => fun j => (uniformRow_pos (N := N) hk1 j).le
  set A := channelTuple U fun _ => uniformRow N k
  let i0 : Fin k := ⟨k - 1, by omega⟩
  let β : Fin k → Fin N.L → ℝ := fun a _ => if a = i0 then -1 else ((k : ℝ) - 1)⁻¹
  let t : Fin N.L → ℝ → ℝ := fun j s => uniformRow N k j - (allocation N k (1 - s)).2 j
  have hsub : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hv0 : ∀ s j, uniformRow N k j + t j s * β i0 j = (allocation N k (1 - s)).2 j := fun s j => by
    simp [β, t]
  have hv1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a, a ≠ i0 → ∀ j,
      uniformRow N k j + t j s * β a j = (allocation N k (1 - s)).1 j := by
    intro s hs a ha j
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    rw [allocation_fst hk (hsub s hs)]
    simp only [β, t, ha, ite_false, uniformRow]
    field_simp
    ring
  obtain ⟨A', ⟨hA', V, hV⟩, hj⟩ := exists_channel_move hA hc (fun _ j => uniformRow_pos hk1 j) (β := β) (t := t)
    (fun j => by
      rw [sum_one_other (F := fun i => β i j) (i0 := i0) (u := -1) (v := ((k : ℝ) - 1)⁻¹) (by simp [β])
        fun a ha => by simp [β, ha]]
      field_simp; ring)
    (fun j => continuousOn_const.sub ((continuousOn_allocation_snd hk j).comp (by fun_prop) hsub))
    (fun j a ha b hb hab => sub_le_sub_left ((strictMonoOn_allocation_snd hk j).monotoneOn (hsub b hb) (hsub a ha)
      (by linarith)) _)
    (fun j => by simp only [t, sub_zero, allocation_one hk, uniformRow, sub_self])
    (fun s hs a j => by
      by_cases ha : a = i0
      · subst ha
        rw [hv0]
        rcases (hsub s hs).1.eq_or_lt with h0 | h0
        · rw [← h0, allocation_zero hk]
        · exact (allocation_snd_pos hk ⟨h0, (hsub s hs).2⟩ j).le
      · rw [hv1 s hs a ha]
        exact (allocation_fst_pos hk (hsub s hs) j).le)
  -- the end of the path has `k - 1` equal channels
  have hV' := hV.comp (Fin.castLE_injective (by omega : k - 1 ≤ k))
  have hend : (fun i : Fin (k - 1) => (fun j => uniformRow N k j + t j 1 * β (Fin.castLE (by omega) i) j)) =
      fun _ => uniformRow N (k - 1) := by
    funext i j
    have hi : (Fin.castLE (by omega : k - 1 ≤ k) i) ≠ i0 := by
      intro h; have := congrArg Fin.val h; have := i.2; simp [i0] at *; omega
    rw [hv1 1 ⟨zero_le_one, le_rfl⟩ _ hi, sub_self, allocation_zero hk, uniformRow, Nat.cast_sub hk1, Nat.cast_one]
  rw [hend] at hV'
  obtain ⟨W, hW, hWj⟩ := joinedIn_family hξ hk1 hA hc
  obtain ⟨W', hW', hWj'⟩ := joinedIn_family hξ hk1' hA' hV'
  have hgain : JoinedIn {B | UnitRowTuple N B ∧ N.d - barrier N k ≤ tupleGain N B} A A' := by
    refine hj.mono ?_
    rintro B ⟨hB, z, hz, V', hc'⟩
    refine ⟨hB, (barrier_spec hk hkD (hsub z hz)).trans (le_trans (le_of_eq ?_) hc'.sum_gain_le)⟩
    rw [sum_one_other (F := fun i => gain N fun j => uniformRow N k j + t j z * β i j) (i0 := i0)
      (by simp only [hv0]; rfl) fun a ha => by simp only [hv1 z hz a ha]; rfl]
    rfl
  have hp := joinedIn_unitWeights_of_gain hξ hgain
  rw [sub_sub_cancel] at hp
  have hb : ∀ {q : ℕ}, 1 ≤ q → ∀ {W₀ : Weights N} {T : HiddenTuple N}, W₀ ∈ uniformFamily N q →
      loss N μ ξ (unitWeights T) = rankLoss N q → loss N μ ξ (unitWeights T) ≤ barrier N k →
      JoinedIn {X | loss N μ ξ X = rankLoss N q} (unitWeights T) W₀ →
      JoinedIn {X | loss N μ ξ X ≤ barrier N k} (unitWeights T) W₀ := by
    intro q _ W₀ T _ h1 h2 h3
    exact h3.mono fun X hX => by rw [mem_ofPred_eq] at hX ⊢; rw [hX, ← h1]; exact h2
  exact ⟨W, hW, W', hW', (hb hk1 hW hWj.source_mem hp.source_mem hWj).symm.trans
    (hp.trans (hb hk1' hW' hWj'.source_mem hp.target_mem hWj'))⟩

end loss

end ExactDropoutLossBarriersBetweenArbitraryDeep
