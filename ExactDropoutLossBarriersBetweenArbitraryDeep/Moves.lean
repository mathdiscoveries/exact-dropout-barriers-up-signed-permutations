/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Channels
public import ExactDropoutLossBarriersBetweenArbitraryDeep.Lift
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Paths of tuples with prescribed spectra

Take a tuple with unit rows, some channels of it, and for each layer an eigenbasis of `A_j A_jᵀ` that contains
the channels. Let the lists of eigenvalues start a continuous path of nonnegative lists on which zero entries
stay zero, and which has the local choices of matrices of `HasLocalSections`. Then a path of tuples with unit
rows leads from the given tuple to one with channels whose values are the entries of the final lists at the
places of the given channels. Every tuple on this path has channels with the entries of the lists at some
parameter, at the same places. This step replaces the lifting argument for the
map to the spectra in Section 3 of the written proof.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open scoped Matrix InnerProductSpace

section completion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- One more eigenvector, orthogonal to the given ones. -/
lemma exists_next_eigenvector {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {ι : Type*} {s : Finset ι} {v : ι → E}
    {l : ι → ℝ} (hs : s.card < Module.finrank ℝ E) (he : ∀ i ∈ s, T (v i) = l i • v i) :
    ∃ (w : E) (m : ℝ), ⟪w, w⟫_ℝ = 1 ∧ T w = m • w ∧ ∀ i ∈ s, ⟪v i, w⟫_ℝ = 0 := by
  classical
  let K : Submodule ℝ E := Submodule.span ℝ (s.image v : Set E)
  have h1 : Module.finrank ℝ K ≤ s.card := (finrank_span_finset_le_card _).trans Finset.card_image_le
  have hinv : ∀ w ∈ Kᗮ, T w ∈ Kᗮ := by
    intro w hw
    rw [Submodule.mem_orthogonal] at hw ⊢
    intro u hu
    rw [← hT]
    refine hw _ ?_
    refine Submodule.span_induction (p := fun u _ => T u ∈ K) ?_ (by simp) ?_ ?_ hu
    · intro u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
      rw [he i hi]
      exact K.smul_mem _ (Submodule.subset_span hu)
    · intro a b _ _ ha hb; rw [map_add]; exact K.add_mem ha hb
    · intro c a _ ha; rw [map_smul]; exact K.smul_mem _ ha
  have h2 : 0 < Module.finrank ℝ Kᗮ := by
    have := K.finrank_add_finrank_orthogonal
    omega
  have : Nontrivial Kᗮ := Module.finrank_pos_iff.1 h2
  have hT' := hT.restrict_invariant hinv
  obtain ⟨w, hw⟩ := (hT'.hasEigenvalue_iSup_of_finiteDimensional).exists_hasEigenvector
  generalize (⨆ x : { x : Kᗮ // x ≠ 0 }, _ : ℝ) = m at hw
  have hw0 : (w : E) ≠ 0 := fun h => hw.2 (Subtype.ext h)
  have hTw : T w = m • (w : E) := congrArg Subtype.val hw.apply_eq_smul
  have hn : ‖(w : E)‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  refine ⟨‖(w : E)‖⁻¹ • (w : E), m, ?_, ?_, fun i hi => ?_⟩
  · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp
  · rw [map_smul, hTw, smul_comm]
  · rw [inner_smul_right, (Submodule.mem_orthogonal _ _).1 w.2 (v i)
      (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem v hi))), mul_zero]

/-- Orthonormal eigenvectors extend to an orthonormal basis of eigenvectors. -/
lemma exists_eigen_extension {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n) :
    ∀ (c : ℕ) (s : Finset (Fin n)) (v : Fin n → E) (l : Fin n → ℝ), n = s.card + c →
      (∀ i ∈ s, ∀ k ∈ s, ⟪v i, v k⟫_ℝ = if i = k then 1 else 0) → (∀ i ∈ s, T (v i) = l i • v i) →
      ∃ (v' : Fin n → E) (l' : Fin n → ℝ), (∀ i k, ⟪v' i, v' k⟫_ℝ = if i = k then 1 else 0) ∧
        (∀ i, T (v' i) = l' i • v' i) ∧ ∀ i ∈ s, v' i = v i ∧ l' i = l i := by
  classical
  intro c
  induction c with
  | zero =>
    intro s v l hs h1 h2
    have hu : s = Finset.univ := (Finset.card_eq_iff_eq_univ s).1 (by simpa using hs.symm)
    subst hu
    exact ⟨v, l, fun i k => h1 i (Finset.mem_univ _) k (Finset.mem_univ _), fun i => h2 i (Finset.mem_univ _),
      fun i _ => ⟨rfl, rfl⟩⟩
  | succ c ih =>
    intro s v l hs h1 h2
    obtain ⟨w, m, hw1, hw2, hw3⟩ := exists_next_eigenvector hT (by rw [hn]; omega) h2
    have hex : ∃ k, k ∉ s := by
      by_contra! h
      have := Finset.card_eq_iff_eq_univ s |>.2 (Finset.eq_univ_iff_forall.2 h)
      rw [Fintype.card_fin] at this
      omega
    obtain ⟨k, hk⟩ := hex
    have hne : ∀ i ∈ s, i ≠ k := fun i hi h => hk (h ▸ hi)
    obtain ⟨v', l', h3, h4, h5⟩ := ih (insert k s) (Function.update v k w) (Function.update l k m)
      (by rw [Finset.card_insert_of_notMem hk]; omega) (by
        intro i hi i' hi'
        rcases Finset.mem_insert.1 hi with rfl | hi <;> rcases Finset.mem_insert.1 hi' with rfl | hi'
        · rw [Function.update_self, hw1, ite_eq_left rfl]
        · rw [Function.update_self, Function.update_of_ne (hne i' hi'), real_inner_comm, hw3 i' hi',
            ite_eq_right (hne i' hi').symm]
        · rename_i hi0
          have hi : i ∈ s := by assumption
          rw [Function.update_self, Function.update_of_ne (hne i hi), hw3 i hi, ite_eq_right (hne i hi)]
        · rw [Function.update_of_ne (hne i hi), Function.update_of_ne (hne i' hi'), h1 i hi i' hi']) (by
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using hw2
        · rw [Function.update_of_ne (hne i hi), Function.update_of_ne (hne i hi), h2 i hi])
    refine ⟨v', l', h3, h4, fun i hi => ?_⟩
    have := h5 i (Finset.mem_insert_of_mem hi)
    rwa [Function.update_of_ne (hne i hi), Function.update_of_ne (hne i hi)] at this

end completion

section plain

variable {m n r : ℕ}

/-- The completion in terms of matrices. -/
lemma exists_eigen_completion {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) {U : Matrix (Fin n) (Fin r) ℝ}
    {x : Fin r → ℝ} (hU : Uᵀ * U = 1) (h : H * U = U * Matrix.diagonal x) {κ : Fin r → Fin n}
    (hκ : Function.Injective κ) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ), Q * Qᵀ = 1 ∧ H * Q = Q * Matrix.diagonal l ∧
      U = Q.submatrix id κ ∧ ∀ i, l (κ i) = x i := by
  classical
  have hT : (Matrix.toEuclideanLin H).IsSymmetric := by
    refine Matrix.isSymmetric_toEuclideanLin_iff.2 ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hH]
  let v : Fin n → EuclideanSpace ℝ (Fin n) := Function.extend κ (fun i => WithLp.toLp 2 fun c => U c i) 0
  have hv : ∀ i, v (κ i) = WithLp.toLp 2 fun c => U c i := fun i => hκ.extend_apply _ _ i
  have hin : ∀ a b : Fin n → ℝ, ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ = ∑ c, a c * b c := by
    intro a b; rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hap : ∀ a : Fin n → ℝ, Matrix.toEuclideanLin H (WithLp.toLp 2 a) =
      WithLp.toLp 2 (H.mulVec a) := fun a => rfl
  have hr : r ≤ n := by simpa using Fintype.card_le_of_injective κ hκ
  obtain ⟨v', l', h1, h2, h3⟩ := exists_eigen_extension hT (n := n) (by simp) (n - r)
    (Finset.univ.image κ) v (Function.extend κ x 0)
    (by rw [Finset.card_image_of_injective _ hκ, Finset.card_univ, Fintype.card_fin]; omega) (by
      intro i hi k hk
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hk
      rw [hv, hv, hin]
      have := congrFun (congrFun hU i) k
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      simp only [hκ.eq_iff]
      exact this) (by
      intro i hi
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hi
      rw [hv, hκ.extend_apply, hap]
      ext c
      have := congrFun (congrFun h c) i
      rw [Matrix.mul_apply, Matrix.mul_diagonal] at this
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [mul_comm (x i), ← this]
      rfl)
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun c k => v' k c
  have hv' : ∀ k, v' k = WithLp.toLp 2 fun c => Q c k := fun k => rfl
  refine ⟨Q, l', ?_, ?_, ?_, fun i => ?_⟩
  · rw [mul_eq_one_comm]
    ext i k
    have := h1 i k
    rw [hv', hv', hin] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact this
  · ext c k
    have := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w c) (h2 k)
    rw [hv', hap] at this
    simp only [PiLp.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply, Matrix.mul_diagonal, mul_comm, ← this]
    rfl
  · ext c i
    have := (h3 (κ i) (Finset.mem_image_of_mem κ (Finset.mem_univ i))).1
    rw [hv] at this
    exact (congrArg (fun w : EuclideanSpace ℝ (Fin n) => w c) this).symm
  · rw [(h3 (κ i) (Finset.mem_image_of_mem κ (Finset.mem_univ i))).2, hκ.extend_apply]

/-- The columns of `Q` with positive eigenvalue carry all of `A`. -/
lemma mul_diagonal_support {A : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin m) (Fin m) ℝ} {l δ : Fin m → ℝ}
    (hQ : Q * Qᵀ = 1) (h : A * Aᵀ * Q = Q * Matrix.diagonal l) (hδ : ∀ k, l k ≠ 0 → δ k = 1) :
    Q * Matrix.diagonal δ * Qᵀ * A = A := by
  have hQ' : Qᵀ * Q = 1 := mul_eq_one_comm.1 hQ
  have h1 : Matrix.diagonal δ * (Qᵀ * A) = Qᵀ * A := by
    ext k c
    rw [Matrix.diagonal_mul]
    by_cases hk : l k = 0
    · have h2 : (Qᵀ * A) * (Qᵀ * A)ᵀ = Matrix.diagonal l := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc A, h,
          ← Matrix.mul_assoc, hQ', Matrix.one_mul]
      have h3 := congrFun (congrFun h2 k) k
      rw [Matrix.mul_apply, Matrix.diagonal_apply_eq, hk] at h3
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg ((Qᵀ * A) k c)).1 h3 c
        (Finset.mem_univ c)
      rw [mul_self_eq_zero.1 h4, mul_zero]
    · rw [hδ k hk, one_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, hQ, Matrix.one_mul]

/-- The rows after a change of the spectrum. -/
lemma moved_gram {A : Matrix (Fin m) (Fin n) ℝ} {Q R : Matrix (Fin m) (Fin m) ℝ} {O : Matrix (Fin n) (Fin n) ℝ}
    {l l' δ : Fin m → ℝ} (hQ : Q * Qᵀ = 1) (hO : Oᵀ * O = 1) (h : A * Aᵀ * Q = Q * Matrix.diagonal l)
    (hδ : ∀ k, δ k * l k * δ k = l' k) :
    (R * Matrix.diagonal δ * Qᵀ * A * Oᵀ) * (R * Matrix.diagonal δ * Qᵀ * A * Oᵀ)ᵀ =
      R * Matrix.diagonal l' * Rᵀ := by
  have hQ' : Qᵀ * Q = 1 := mul_eq_one_comm.1 hQ
  have e1 : (R * Matrix.diagonal δ * Qᵀ * A * Oᵀ) * (R * Matrix.diagonal δ * Qᵀ * A * Oᵀ)ᵀ =
      R * Matrix.diagonal δ * Qᵀ * (A * (Oᵀ * O) * Aᵀ * Q) * Matrix.diagonal δ * Rᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have e2 : R * Matrix.diagonal δ * Qᵀ * (Q * Matrix.diagonal l) * Matrix.diagonal δ * Rᵀ =
      R * (Matrix.diagonal δ * (Qᵀ * Q) * Matrix.diagonal l * Matrix.diagonal δ) * Rᵀ := by
    simp only [Matrix.mul_assoc]
  rw [e1, hO, Matrix.mul_one, h, e2, hQ', Matrix.mul_one, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  simp only [hδ]

lemma unitDiag_gram_iff {R : Matrix (Fin m) (Fin m) ℝ} {l : Fin m → ℝ} (i : Fin m) :
    (R * Matrix.diagonal l * Rᵀ) i i = ∑ k, R i k ^ 2 * l k := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring

/-- The image of the channels after a change of the spectrum, on the right. -/
lemma moved_out {A : Matrix (Fin m) (Fin n) ℝ} {Q R : Matrix (Fin m) (Fin m) ℝ} {O : Matrix (Fin n) (Fin n) ℝ}
    {δ : Fin m → ℝ} {κ : Fin r → Fin m} {V : Matrix (Fin n) (Fin r) ℝ} {s s' : Fin r → ℝ}
    (hQ : Q * Qᵀ = 1) (hO : Oᵀ * O = 1) (h : A * V = Q.submatrix id κ * Matrix.diagonal s)
    (hs : ∀ i, δ (κ i) * s i = s' i) :
    (R * Matrix.diagonal δ * Qᵀ * A * Oᵀ) * (O * V) = (R * Qᵀ) * Q.submatrix id κ * Matrix.diagonal s' := by
  have hQ' : Qᵀ * Q = 1 := mul_eq_one_comm.1 hQ
  have e0 : ∀ X : Matrix (Fin m) (Fin m) ℝ, X * Q.submatrix id κ = (X * Q).submatrix id κ := fun X => by
    ext i k; simp [Matrix.mul_apply]
  have e1 : (R * Matrix.diagonal δ * Qᵀ * A * Oᵀ) * (O * V) =
      R * Matrix.diagonal δ * Qᵀ * (A * ((Oᵀ * O) * V)) := by simp only [Matrix.mul_assoc]
  rw [e1, hO, Matrix.one_mul, h, ← Matrix.mul_assoc, e0, e0, Matrix.mul_assoc _ Qᵀ, hQ', Matrix.mul_assoc R Qᵀ,
    hQ', Matrix.mul_one, Matrix.mul_one]
  ext i k
  simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, id]
  rw [mul_assoc, hs]

/-- The image of the channels after a change of the spectrum, on the left. -/
lemma moved_back {A : Matrix (Fin m) (Fin n) ℝ} {Q R : Matrix (Fin m) (Fin m) ℝ} {O : Matrix (Fin n) (Fin n) ℝ}
    {δ : Fin m → ℝ} {κ : Fin r → Fin m} {V : Matrix (Fin n) (Fin r) ℝ} {s s' : Fin r → ℝ}
    (hQ : Q * Qᵀ = 1) (hR : R * Rᵀ = 1) (h : Aᵀ * Q.submatrix id κ = V * Matrix.diagonal s)
    (hs : ∀ i, δ (κ i) * s i = s' i) :
    (R * Matrix.diagonal δ * Qᵀ * A * Oᵀ)ᵀ * ((R * Qᵀ) * Q.submatrix id κ) = (O * V) * Matrix.diagonal s' := by
  have hQ' : Qᵀ * Q = 1 := mul_eq_one_comm.1 hQ
  have hR' : Rᵀ * R = 1 := mul_eq_one_comm.1 hR
  have e0 : ∀ X : Matrix (Fin m) (Fin m) ℝ, X * Q.submatrix id κ = (X * Q).submatrix id κ := fun X => by
    ext i k; simp [Matrix.mul_apply]
  have e1 : (R * Matrix.diagonal δ * Qᵀ * A * Oᵀ)ᵀ * ((R * Qᵀ) * Q.submatrix id κ) =
      O * Aᵀ * (Q * Matrix.diagonal δ * (Rᵀ * R) * Qᵀ * Q.submatrix id κ) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have e2 : Q * Matrix.diagonal δ * Qᵀ * Q.submatrix id κ =
      Q.submatrix id κ * Matrix.diagonal fun i => δ (κ i) := by
    rw [e0, Matrix.mul_assoc _ Qᵀ, hQ', Matrix.mul_one]
    ext i k; simp
  rw [e1, hR', Matrix.mul_one, e2, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, h, Matrix.mul_assoc V,
    Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]
  congr 2; funext i; rw [mul_comm, hs]

end plain

/-! ### The path -/

variable {N : Network}

/-- The rotations of the hidden layers, with the identity at the input. -/
def nodeMatrix (O : ∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ) (m : Fin (N.L + 1)) :
    Matrix (Fin (N.dim m)) (Fin (N.dim m)) ℝ :=
  Fin.cases (motive := fun m => Matrix (Fin (N.dim m)) (Fin (N.dim m)) ℝ)
    (1 : Matrix (Fin N.d) (Fin N.d) ℝ) O m

lemma nodeMatrix_orth {O : ∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ}
    (hO : ∀ j, (O j)ᵀ * O j = 1) (m : Fin (N.L + 1)) : (nodeMatrix O m)ᵀ * nodeMatrix O m = 1 := by
  induction m using Fin.cases with
  | zero => exact (by simp : (1 : Matrix (Fin N.d) (Fin N.d) ℝ)ᵀ * 1 = 1)
  | succ j => exact hO j

lemma nodeMatrix_one (m : Fin (N.L + 1)) :
    nodeMatrix (N := N) (fun _ => 1) m = 1 := by
  induction m using Fin.cases with
  | zero => rfl
  | succ j => rfl

lemma continuous_nodeMatrix (m : Fin (N.L + 1)) :
    Continuous fun O : ∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ => nodeMatrix O m := by
  induction m using Fin.cases with
  | zero => exact continuous_const
  | succ j => exact continuous_apply j

/-- The tuple whose spectra are moved from `l` to `l'` in the bases `R` instead of `Q`. -/
noncomputable def movedTuple (A : HiddenTuple N) (Q : ∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ)
    (l l' : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ)
    (R : ∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ) : HiddenTuple N :=
  fun j => R j * (Matrix.diagonal fun k => √(l' j k / l j k)) * (Q j)ᵀ * A j *
    (nodeMatrix (fun j => R j * (Q j)ᵀ) j.castSucc)ᵀ

/-- Eigenbases of all `A_j A_jᵀ` whose columns at the positions `κ` are the channels. -/
structure EigenBases (A : HiddenTuple N) {r : ℕ} (U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ)
    (Q : ∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ)
    (l : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ) (κ : ∀ j : Fin N.L, Fin r → Fin (N.dim j.succ)) : Prop where
  orth : ∀ j, Q j * (Q j)ᵀ = 1
  eigen : ∀ j, A j * (A j)ᵀ * Q j = Q j * Matrix.diagonal (l j)
  injective : ∀ j, Function.Injective (κ j)
  column : ∀ j : Fin N.L, U j.succ = (Q j).submatrix id (κ j)

lemma EigenBases.nonneg {A : HiddenTuple N} {r : ℕ} {U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ}
    {Q : ∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ}
    {l : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ} {κ : ∀ j : Fin N.L, Fin r → Fin (N.dim j.succ)}
    (h : EigenBases A U Q l κ) (j : Fin N.L) (k : Fin (N.dim j.succ)) : 0 ≤ l j k := by
  have h1 : ((Q j)ᵀ * A j) * ((Q j)ᵀ * A j)ᵀ = Matrix.diagonal (l j) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (A j), h.eigen,
      ← Matrix.mul_assoc, mul_eq_one_comm.1 (h.orth j), Matrix.one_mul]
  have h2 := congrFun (congrFun h1 k) k
  rw [Matrix.mul_apply, Matrix.diagonal_apply_eq] at h2
  rw [← h2]
  exact Finset.sum_nonneg fun c _ => mul_self_nonneg _

lemma EigenBases.unitDiag {A : HiddenTuple N} {r : ℕ} {U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ}
    {Q : ∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ}
    {l : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ} {κ : ∀ j : Fin N.L, Fin r → Fin (N.dim j.succ)}
    (h : EigenBases A U Q l κ) (hA : UnitRowTuple N A) (j : Fin N.L) : UnitDiag (l j) (Q j) := by
  refine ⟨h.orth j, fun i => ?_⟩
  rw [← unitDiag_gram_iff, ← h.eigen, Matrix.mul_assoc, h.orth, Matrix.mul_one, Matrix.mul_apply, ← hA j i]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply, sq]

lemma EigenBases.sum_eq {A : HiddenTuple N} {r : ℕ} {U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ}
    {Q : ∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ}
    {l : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ} {κ : ∀ j : Fin N.L, Fin r → Fin (N.dim j.succ)}
    (h : EigenBases A U Q l κ) (hA : UnitRowTuple N A) (j : Fin N.L) : ∑ k, l j k = N.dim j.succ := by
  rw [← trace_gram (hA j), ← Matrix.trace_diagonal, ← Matrix.mul_one (A j * (A j)ᵀ), ← h.orth j,
    ← Matrix.mul_assoc, h.eigen, Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.1 (h.orth j),
    Matrix.one_mul]

lemma Channels.exists_eigenBases {A : HiddenTuple N} {r : ℕ}
    {U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ} {x : Fin r → Fin N.L → ℝ}
    (h : Channels A U x) (κ : ∀ j : Fin N.L, Fin r → Fin (N.dim j.succ)) (hκ : ∀ j, Function.Injective (κ j)) :
    ∃ Q l, EigenBases A U Q l κ ∧ ∀ i j, l j (κ j i) = x i j := by
  have := fun j => exists_eigen_completion (H := A j * (A j)ᵀ)
    (by rw [Matrix.transpose_mul, Matrix.transpose_transpose]) (h.orth j.succ) (h.gram_mul j) (hκ j)
  choose Q l h1 h2 h3 h4 using this
  exact ⟨Q, l, ⟨h1, h2, hκ, h3⟩, fun i j => h4 j i⟩

section move

variable {A : HiddenTuple N} {r : ℕ} {U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ}
  {x : Fin r → Fin N.L → ℝ} {Q : ∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ}
  {l l' : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ} {κ : ∀ j : Fin N.L, Fin r → Fin (N.dim j.succ)}
  {R : ∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ}

lemma rotation_orth (hQ : ∀ j, Q j * (Q j)ᵀ = 1) (hR : ∀ j, R j * (R j)ᵀ = 1) (j : Fin N.L) :
    (R j * (Q j)ᵀ)ᵀ * (R j * (Q j)ᵀ) = 1 := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (R j)ᵀ,
    mul_eq_one_comm.1 (hR j), Matrix.one_mul, hQ]

/-- The moved tuple has unit rows, and its channels carry the new eigenvalues. -/
lemma movedTuple_spec (h : EigenBases A U Q l κ) (hc : Channels A U x) (hx : ∀ i j, l j (κ j i) = x i j)
    (hR : ∀ j, UnitDiag (l' j) (R j)) (h0 : ∀ j k, 0 ≤ l' j k) (hz : ∀ j k, l j k = 0 → l' j k = 0) :
    UnitRowTuple N (movedTuple A Q l l' R) ∧
      Channels (movedTuple A Q l l' R) (fun m => nodeMatrix (fun j => R j * (Q j)ᵀ) m * U m)
        (fun i j => l' j (κ j i)) := by
  have hO := nodeMatrix_orth (rotation_orth h.orth fun j => (hR j).1)
  have hδ : ∀ j k, √(l' j k / l j k) * √(l j k) = √(l' j k) := by
    intro j k
    by_cases hk : l j k = 0
    · rw [hz j k hk, hk]; simp
    · have := lt_of_le_of_ne (h.nonneg j k) (Ne.symm hk)
      rw [← Real.sqrt_mul (div_nonneg (h0 j k) this.le), div_mul_cancel₀ _ hk]
  refine ⟨fun j i => ?_, ⟨fun m => ?_, fun i j => h0 _ _, fun j => ?_, fun j => ?_⟩⟩
  · have h1 := moved_gram (R := R j) (δ := fun k => √(l' j k / l j k)) (l' := l' j) (h.orth j) (hO j.castSucc)
      (h.eigen j) (fun k => by
        rw [mul_right_comm, Real.mul_self_sqrt (div_nonneg (h0 j k) (h.nonneg j k))]
        by_cases hk : l j k = 0
        · rw [hz j k hk, hk]; simp
        · exact div_mul_cancel₀ _ hk)
    have h2 := congrFun (congrFun h1 i) i
    rw [unitDiag_gram_iff, (hR j).2 i, Matrix.mul_apply] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply, sq]; rfl
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (U m), hO, Matrix.one_mul, hc.orth]
  · have h1 := hc.out j
    rw [h.column j] at h1
    have h2 := moved_out (R := R j) (δ := fun k => √(l' j k / l j k)) (s' := fun i => √(l' j (κ j i)))
      (h.orth j) (hO j.castSucc) h1 (fun i => by rw [← hx i j]; exact hδ j _)
    refine h2.trans ?_
    rw [← h.column j]; rfl
  · have h1 := hc.back j
    rw [h.column j] at h1
    have h2 := moved_back (R := R j) (O := nodeMatrix (fun j => R j * (Q j)ᵀ) j.castSucc)
      (δ := fun k => √(l' j k / l j k)) (s' := fun i => √(l' j (κ j i)))
      (h.orth j) (hR j).1 h1 (fun i => by rw [← hx i j]; exact hδ j _)
    refine Eq.trans ?_ h2
    rw [← h.column j]; rfl

lemma movedTuple_self (h : EigenBases A U Q l κ) : movedTuple A Q l l Q = A := by
  funext j
  have h1 : (fun j => Q j * (Q j)ᵀ) = fun _ => 1 := funext h.orth
  rw [movedTuple, h1, nodeMatrix_one, Matrix.transpose_one, Matrix.mul_one]
  refine mul_diagonal_support (h.orth j) (h.eigen j) fun k hk => ?_
  rw [div_self hk, Real.sqrt_one]

/-- **The move.** This replaces the lifting argument in Section 3 of the written proof. -/
theorem exists_move (h : EigenBases A U Q l κ) (hA : UnitRowTuple N A) (hc : Channels A U x)
    (hx : ∀ i j, l j (κ j i) = x i j) {y : ℝ → ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ}
    (hy : HasLocalSections y) (hyc : ∀ j k, ContinuousOn (fun z => y z j k) (Set.Icc 0 1)) (hy0 : y 0 = l)
    (hn : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ j k, 0 ≤ y z j k)
    (hz : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ j k, l j k = 0 → y z j k = 0) :
    ∃ A', (UnitRowTuple N A' ∧ ∃ U', Channels A' U' (fun i j => y 1 j (κ j i))) ∧
      JoinedIn {B | UnitRowTuple N B ∧ ∃ z ∈ Set.Icc (0 : ℝ) 1, ∃ U', Channels B U' (fun i j => y z j (κ j i))}
        A A' := by
  obtain ⟨R1, hj⟩ := exists_lift hy (Q0 := Q) (by rw [hy0]; exact h.unitDiag hA)
  have hspec : ∀ p ∈ LiftSpace y, UnitRowTuple N (movedTuple A Q l (y p.1) p.2) ∧
      Channels (movedTuple A Q l (y p.1) p.2) (fun m => nodeMatrix (fun j => p.2 j * (Q j)ᵀ) m * U m)
        (fun i j => y p.1 j (κ j i)) := fun p hp =>
    movedTuple_spec h hc hx hp.2 (hn p.1 hp.1) (hz p.1 hp.1)
  have hcont : ContinuousOn (fun p : ℝ × (∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ) =>
      movedTuple A Q l (y p.1) p.2) (LiftSpace y) := by
    refine continuousOn_pi.2 fun j => ?_
    have c1 : ContinuousOn (fun p : ℝ × (∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ) =>
        (Matrix.diagonal fun k => √(y p.1 j k / l j k) :
          Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ)) (LiftSpace y) := by
      refine (Continuous.matrix_diagonal continuous_id).comp_continuousOn (continuousOn_pi.2 fun k => ?_)
      refine Real.continuous_sqrt.comp_continuousOn (ContinuousOn.div_const ?_ _)
      exact (hyc j k).comp continuous_fst.continuousOn fun p hp => hp.1
    have c2 : Continuous (fun p : ℝ × (∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ) =>
        p.2 j) := (continuous_apply j).comp continuous_snd
    have c3 : Continuous (fun p : ℝ × (∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ) =>
        (nodeMatrix (fun j => p.2 j * (Q j)ᵀ) j.castSucc)ᵀ) := by
      refine Continuous.matrix_transpose ((continuous_nodeMatrix _).comp (continuous_pi fun j => ?_))
      exact ((continuous_apply j).comp continuous_snd).matrix_mul continuous_const
    have hmul : ∀ {p q r : ℕ} {X : Type} [TopologicalSpace X] {T : Set X} {f : X → Matrix (Fin p) (Fin q) ℝ}
        {g : X → Matrix (Fin q) (Fin r) ℝ}, ContinuousOn f T → ContinuousOn g T →
        ContinuousOn (fun x => f x * g x) T := by
      intro p q r X _ T f g hf hg
      exact (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hf.prodMk hg)
    exact hmul (hmul (hmul (hmul c2.continuousOn c1) continuousOn_const) continuousOn_const) c3.continuousOn
  have h1 := hj.target_mem
  refine ⟨movedTuple A Q l (y 1) R1, ⟨(hspec _ h1).1, _, (hspec _ h1).2⟩, ?_⟩
  have h2 := hj.map hcont
  have h3 : movedTuple A Q l (y 0) Q = A := by rw [hy0]; exact movedTuple_self h
  rw [show movedTuple A Q l (y ((0 : ℝ), Q).1) ((0 : ℝ), Q).2 = A from h3] at h2
  refine h2.mono ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨(hspec p hp).1, p.1, hp.1, _, (hspec p hp).2⟩

end move

end ExactDropoutLossBarriersBetweenArbitraryDeep
