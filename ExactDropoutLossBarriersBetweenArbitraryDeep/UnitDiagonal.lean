/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Defs
public import ExactDropoutLossBarriersBetweenArbitraryDeep.FramesThree

/-!
# Orthogonal matrices `Q` for which `Q H Qᵀ` has unit diagonal

The set `Q(H)` of Section 2 of the written proof for a diagonal matrix `H`, that is the orthogonal
matrices `Q` such that all diagonal entries of `Q H Qᵀ` are `1`. It is connected by paths modulo signed
permutations on the left. While the diagonal of `H` moves on a line of lists of sum zero, matrices `Q`
for which `Q H Qᵀ` has zero diagonal can be chosen continuously on a short interval from the start. `Lift.lean`
turns this into unit diagonals for lists of sum `n`.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Module
open scoped InnerProductSpace Matrix

/-- `Q` is orthogonal, and the diagonal entries of `Q diag(l) Qᵀ` are `1`. -/
def UnitDiag {n : ℕ} (l : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q * Qᵀ = 1 ∧ ∀ i, ∑ k, Q i k ^ 2 * l k = 1

lemma signedPermMatrix_mul {n m : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ)
    (Q : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (k : Fin m) :
    (signedPermMatrix σ s * Q) i k = ((s i : ℤ) : ℝ) * Q (σ i) k := by
  simp [Matrix.mul_apply, signedPermMatrix]

lemma signedPermMatrix_mul_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) :
    signedPermMatrix σ s * (signedPermMatrix σ s)ᵀ = 1 := by
  ext i k
  rw [signedPermMatrix_mul]
  simp only [Matrix.transpose_apply, signedPermMatrix, Matrix.of_apply, σ.injective.eq_iff,
    Matrix.one_apply]
  by_cases h : i = k
  · subst h; simp [unit_sq]
  · simp [h, Ne.symm h]

lemma sum_sq_row {n m : ℕ} {Q : Matrix (Fin n) (Fin m) ℝ} (h : Q * Qᵀ = 1) (i : Fin n) :
    ∑ k, Q i k ^ 2 = 1 := by
  have := congrFun (congrFun h i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
  simpa [sq] using this

/-- The quadratic form of the diagonal matrix with entries `m`. -/
noncomputable def diagForm {n : ℕ} (m : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ∑ k, m k * (x k * y k))
    (fun x y z => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by simp; ring)
    (fun c x y => by
      rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp; ring)
    (fun x y z => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by simp; ring)
    (fun c x y => by
      rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp; ring)

lemma diagForm_apply {n : ℕ} (m : Fin n → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    diagForm m x y = ∑ k, m k * (x k * y k) := rfl

/-- The rows of a matrix as vectors of the Euclidean space. -/
noncomputable def rowFrame {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Fin n → EuclideanSpace ℝ (Fin n) :=
  fun i => WithLp.toLp 2 (Q i)

/-- The matrix with the given rows. -/
def frameMatrix {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => b i k

lemma frameMatrix_rowFrame {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : frameMatrix (rowFrame Q) = Q := rfl

lemma continuous_frameMatrix {n : ℕ} : Continuous (frameMatrix (n := n)) :=
  continuous_matrix fun i k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (continuous_apply i)

lemma isoFrame_iff {n : ℕ} (m : Fin n → ℝ) (b : Fin n → EuclideanSpace ℝ (Fin n)) :
    IsoFrame (diagForm m) b ↔
      frameMatrix b * (frameMatrix b)ᵀ = 1 ∧ ∀ i, ∑ k, frameMatrix b i k ^ 2 * m k = 0 := by
  have h1 : Orthonormal ℝ b ↔ frameMatrix b * (frameMatrix b)ᵀ = 1 := by
    rw [orthonormal_iff_ite, ← Matrix.ext_iff]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply]
    simp [frameMatrix, mul_comm]
  have h2 : (∀ i, diagForm m (b i) (b i) = 0) ↔ ∀ i, ∑ k, frameMatrix b i k ^ 2 * m k = 0 := by
    refine forall_congr' fun i => ?_
    rw [diagForm_apply]
    have : ∑ k, m k * (b i k * b i k) = ∑ k, frameMatrix b i k ^ 2 * m k :=
      Finset.sum_congr rfl fun k _ => by simp only [frameMatrix, Matrix.of_apply]; ring
    rw [this]
  exact ⟨fun h => ⟨h1.1 h.orthonormal, h2.1 h.iso⟩, fun h => ⟨h1.2 h.1, h2.2 h.2⟩⟩

lemma unitDiag_iff {n : ℕ} (l : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    UnitDiag l Q ↔ Q * Qᵀ = 1 ∧ ∀ i, ∑ k, Q i k ^ 2 * (l k - 1) = 0 := by
  refine and_congr_right fun h => forall_congr' fun i => ?_
  have : ∑ k, Q i k ^ 2 * (l k - 1) = ∑ k, Q i k ^ 2 * l k - 1 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_sq_row h i]
  rw [this, sub_eq_zero]

/-- The first connectivity lemma of Section 2 of the written proof, for a diagonal matrix. -/
theorem unitDiag_joined {n : ℕ} {l : Fin n → ℝ} {Q Q' : Matrix (Fin n) (Fin n) ℝ}
    (hQ : UnitDiag l Q) (hQ' : UnitDiag l Q') :
    ∃ (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ),
      JoinedIn {R : Matrix (Fin n) (Fin n) ℝ | UnitDiag l R} Q (signedPermMatrix σ s * Q') := by
  have h1 := (isoFrame_iff (fun k => l k - 1) (rowFrame Q)).2 ((unitDiag_iff l Q).1 hQ)
  have h2 := (isoFrame_iff (fun k => l k - 1) (rowFrame Q')).2 ((unitDiag_iff l Q').1 hQ')
  obtain ⟨σ, s, h⟩ := allLinked n (EuclideanSpace ℝ (Fin n)) (diagForm fun k => l k - 1)
    (fun x y => by simp only [diagForm_apply, mul_comm]) (by simp) _ _ h1 h2
  refine ⟨σ, s, ?_⟩
  have := (h.map continuous_frameMatrix.continuousOn).mono
    (V := {R : Matrix (Fin n) (Fin n) ℝ | UnitDiag l R}) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (unitDiag_iff l _).2 ((isoFrame_iff _ _).1 hx))
  have e : frameMatrix (signFrame s (rowFrame Q' ∘ σ)) = signedPermMatrix σ s * Q' := by
    ext i k
    rw [signedPermMatrix_mul]
    simp [frameMatrix, signFrame, rowFrame]
  rwa [frameMatrix_rowFrame, e] at this

lemma UnitDiag.signedPerm {n : ℕ} {l : Fin n → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : UnitDiag l Q) (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) :
    UnitDiag l (signedPermMatrix σ s * Q) := by
  constructor
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ.1, Matrix.one_mul,
      signedPermMatrix_mul_transpose]
  · intro i
    rw [← hQ.2 (σ i)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [signedPermMatrix_mul, mul_pow, sq ((s i : ℤ) : ℝ), unit_sq, one_mul]

/-- For a list of sum zero there is an orthogonal matrix that gives a zero diagonal. -/
lemma exists_zeroDiag {n : ℕ} {m : Fin n → ℝ} (h : ∑ k, m k = 0) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 ∧ ∀ i, ∑ k, Q i k ^ 2 * m k = 0 := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have ht : TraceZero n (diagForm m) := by
    refine traceZero_of_sum hn (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal ?_
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [diagForm_apply]
  obtain ⟨b, hb⟩ := exists_isoFrame hn ht
  exact ⟨frameMatrix b, (isoFrame_iff m b).1 hb⟩

lemma exists_unitDiag {n : ℕ} {l : Fin n → ℝ} (h : ∑ k, l k = n) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, UnitDiag l Q := by
  obtain ⟨Q, hQ⟩ := exists_zeroDiag (m := fun k => l k - 1) (by simp [h])
  exact ⟨Q, (unitDiag_iff l Q).2 hQ⟩

/-! ### Continuous choices near a point of a segment -/

/-- One rotation in the first two coordinates, followed by `R` on the rest. -/
def givens {n : ℕ} (c s : ℝ) (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons c (Fin.cons s fun _ => 0))
    fun i => Fin.cons (-s * R i 0) (Fin.cons (c * R i 0) fun k => R i k.succ))

lemma continuousOn_givens {n : ℕ} {T : Set ℝ} {c s : ℝ → ℝ} {R : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hc : ContinuousOn c T) (hs : ContinuousOn s T) (hR : ContinuousOn R T) :
    ContinuousOn (fun t => givens (c t) (s t) (R t)) T := by
  have hR' : ∀ i k, ContinuousOn (fun t => R t i k) T := fun i k =>
    (continuous_id.matrix_elem i k).comp_continuousOn hR
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => ?_
  induction i using Fin.cases with
  | zero =>
    induction k using Fin.cases with
    | zero => exact hc
    | succ k =>
      induction k using Fin.cases with
      | zero => exact hs
      | succ k => exact continuousOn_const
  | succ i =>
    induction k using Fin.cases with
    | zero => exact hs.neg.mul (hR' i 0)
    | succ k =>
      induction k using Fin.cases with
      | zero => exact hc.mul (hR' i 0)
      | succ k => exact hR' i k.succ

lemma givens_spec {n : ℕ} {c s : ℝ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hR : R * Rᵀ = 1) {m : Fin (n + 2) → ℝ} (h0 : c ^ 2 * m 0 + s ^ 2 * m 1 = 0)
    (hz : ∀ i, ∑ k, R i k ^ 2 * (Fin.cons (m 0 + m 1) fun k => m k.succ.succ : Fin (n + 1) → ℝ) k = 0) :
    givens c s R * (givens c s R)ᵀ = 1 ∧ ∀ i, ∑ k, givens c s R i k ^ 2 * m k = 0 := by
  have hR' : ∀ i j, R i 0 * R j 0 + ∑ k : Fin n, R i k.succ * R j k.succ = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun hR i) j
    rwa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] at this
  have h1 : s ^ 2 * m 0 + c ^ 2 * m 1 = m 0 + m 1 := by linear_combination (m 0 + m 1) * hcs - h0
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Matrix.one_apply]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp [givens]; linarith
      | succ j => simp [givens, (Fin.succ_ne_zero j).symm]; ring
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [givens]; ring
      | succ j =>
        have := hR' i j
        simp [givens]
        linear_combination this + R i 0 * R j 0 * hcs
  · intro i
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    induction i using Fin.cases with
    | zero => simp [givens]; linarith
    | succ i =>
      have := hz i
      rw [Fin.sum_univ_succ] at this
      simp at this
      simp [givens]
      linear_combination this + R i 0 ^ 2 * h1

lemma exists_perm_zero_one {n : ℕ} {i j : Fin (n + 2)} (h : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (n + 2)), σ 0 = i ∧ σ 1 = j := by
  refine ⟨Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i j), ?_, ?_⟩
  · have h1 : Equiv.swap 0 i j ≠ 0 := by
      intro h1
      apply h
      have := congrArg (Equiv.swap 0 i) h1
      rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      exact this.symm
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp) h1.symm, Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]

/-- Continuous choices, on the right of a point of a line of lists of sum zero, of orthogonal matrices `Q` for
which `Q diag(l) Qᵀ` has zero diagonal, where `l` is the list. These replace the triangulations in the written
proof. -/
theorem exists_local_section {n : ℕ} : ∀ {α β : Fin n → ℝ}, ∑ k, α k = 0 → ∑ k, β k = 0 →
    ∃ δ > 0, ∃ Q : ℝ → Matrix (Fin n) (Fin n) ℝ, ContinuousOn Q (Set.Icc 0 δ) ∧
      ∀ s ∈ Set.Icc 0 δ, Q s * (Q s)ᵀ = 1 ∧ ∀ i, ∑ k, Q s i k ^ 2 * (α k + s * β k) = 0 := by
  induction n with
  | zero =>
    intro α β _ _
    exact ⟨1, one_pos, fun _ => 1, continuousOn_const, fun s _ => ⟨by simp, fun i => i.elim0⟩⟩
  | succ n ih =>
    intro α β hα hβ
    by_cases h0 : ∀ k, α k = 0
    · obtain ⟨Q, hQ, hQ'⟩ := exists_zeroDiag hβ
      refine ⟨1, one_pos, fun _ => Q, continuousOn_const, fun s _ => ⟨hQ, fun i => ?_⟩⟩
      have : ∑ k, Q i k ^ 2 * (α k + s * β k) = s * ∑ k, Q i k ^ 2 * β k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [h0]; ring
      rw [this, hQ', mul_zero]
    obtain ⟨i, hi⟩ : ∃ i, 0 < α i := by
      by_contra! h
      exact h0 fun k => (Finset.sum_eq_zero_iff_of_nonpos fun i _ => h i).1 hα k (Finset.mem_univ k)
    obtain ⟨j, hj⟩ : ∃ j, α j < 0 := by
      by_contra! h
      exact h0 fun k => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h i).1 hα k (Finset.mem_univ k)
    have hij : i ≠ j := by rintro rfl; linarith
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := by
      rcases n with _ | n
      · exact absurd (Fin.ext (by omega)) hij
      · exact ⟨n, rfl⟩
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_zero_one hij
    -- the lists in the new order, and the shorter lists
    have hα' : α (σ 0) + (α (σ 1) + ∑ k : Fin n, α (σ k.succ.succ)) = 0 := by
      rw [← Equiv.sum_comp σ, Fin.sum_univ_succ, Fin.sum_univ_succ] at hα
      exact hα
    have hβ' : β (σ 0) + (β (σ 1) + ∑ k : Fin n, β (σ k.succ.succ)) = 0 := by
      rw [← Equiv.sum_comp σ, Fin.sum_univ_succ, Fin.sum_univ_succ] at hβ
      exact hβ
    obtain ⟨δ, hδ, R, hRc, hR⟩ := ih
      (α := Fin.cons (α (σ 0) + α (σ 1)) fun k => α (σ k.succ.succ))
      (β := Fin.cons (β (σ 0) + β (σ 1)) fun k => β (σ k.succ.succ))
      (by rw [Fin.sum_univ_succ]; simp; linarith) (by rw [Fin.sum_univ_succ]; simp; linarith)
    let p : ℝ → ℝ := fun s => α (σ 0) + s * β (σ 0)
    let q : ℝ → ℝ := fun s => α (σ 1) + s * β (σ 1)
    have hp : Continuous p := by fun_prop
    have hq : Continuous q := by fun_prop
    have e1 : ∀ᶠ s in nhds (0 : ℝ), 0 < p s :=
      hp.continuousAt.eventually_const_lt (by simpa [p, hσ0] using hi)
    have e2 : ∀ᶠ s in nhds (0 : ℝ), q s < 0 :=
      hq.continuousAt.eventually_lt_const (by simpa [q, hσ1] using hj)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and e2)
    have hpq : ∀ s ∈ Set.Icc 0 (min δ (ε / 2)), 0 < p s ∧ q s < 0 := fun s hs => by
      refine hball s ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2.trans (min_le_right _ _)]
    have hsub : Set.Icc 0 (min δ (ε / 2)) ⊆ Set.Icc 0 δ := Set.Icc_subset_Icc_right (min_le_left _ _)
    refine ⟨min δ (ε / 2), lt_min hδ (by linarith),
      fun s => (givens (√(-q s / (p s - q s))) (√(p s / (p s - q s))) (R s)).submatrix id σ.symm, ?_, ?_⟩
    · have hne : ∀ s ∈ Set.Icc 0 (min δ (ε / 2)), p s - q s ≠ 0 := fun s hs => by
        have := hpq s hs
        exact (by linarith : (0 : ℝ) < _).ne'
      have := continuousOn_givens
        (Real.continuous_sqrt.comp_continuousOn
          (hq.neg.continuousOn.div (hp.sub hq).continuousOn hne))
        (Real.continuous_sqrt.comp_continuousOn
          (hp.continuousOn.div (hp.sub hq).continuousOn hne)) (hRc.mono hsub)
      exact (continuous_id.matrix_submatrix id σ.symm).comp_continuousOn this
    · intro s hs
      obtain ⟨h1, h2⟩ := hpq s hs
      obtain ⟨hR1, hR2⟩ := hR s (hsub hs)
      have h3 : 0 < p s - q s := by linarith
      have g1 := Real.sq_sqrt (div_nonneg (neg_nonneg.2 h2.le) h3.le)
      have g2 := Real.sq_sqrt (div_nonneg h1.le h3.le)
      obtain ⟨k1, k2⟩ := givens_spec (m := fun k => α (σ k) + s * β (σ k)) (R := R s)
        (c := √(-q s / (p s - q s))) (s := √(p s / (p s - q s)))
        (by rw [g1, g2]; field_simp; ring)
        hR1 (by
          rw [g1, g2]
          show -q s / (p s - q s) * p s + p s / (p s - q s) * q s = 0
          ring) (fun i => by
          rw [← hR2 i]
          refine Finset.sum_congr rfl fun k _ => ?_
          induction k using Fin.cases with
          | zero =>
            show R s i 0 ^ 2 * ((α (σ 0) + s * β (σ 0)) + (α (σ 1) + s * β (σ 1))) =
              R s i 0 ^ 2 * ((α (σ 0) + α (σ 1)) + s * (β (σ 0) + β (σ 1)))
            ring
          | succ k => simp)
      constructor
      · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, k1, Matrix.submatrix_id_id]
      · intro i
        rw [← k2 i, ← Equiv.sum_comp σ]
        simp

end ExactDropoutLossBarriersBetweenArbitraryDeep
