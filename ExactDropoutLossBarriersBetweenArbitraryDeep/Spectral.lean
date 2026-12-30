/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.KyFan

/-!
# The gain and the ordered spectra

The partial sums of the ordered spectra are continuous and do not change under rotations. The bound (4)
of the written proof follows from Ky Fan's inequality by induction over the layers.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set Filter Topology
open scoped Matrix

section plain

variable {m n p q : ℕ}

lemma trace_self_transpose (X : Matrix (Fin m) (Fin n) ℝ) : (X * Xᵀ).trace = ∑ k, ∑ i, X k i ^ 2 :=
  Finset.sum_congr rfl fun k _ => by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, sq]

/-- The sum of the `q` largest squared singular values. -/
noncomputable def topSum (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) : ℝ :=
  ∑ i ∈ Finset.range q, squaredSingular A i

lemma squaredSingular_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) : 0 ≤ squaredSingular A i := sq_nonneg _

lemma squaredSingular_antitone (A : Matrix (Fin m) (Fin n) ℝ) : Antitone (squaredSingular A) := by
  obtain ⟨V, h⟩ := exists_isSpectrum A; exact h.anti

lemma squaredSingular_zero (A : Matrix (Fin m) (Fin n) ℝ) {i : ℕ} (hi : n ≤ i) : squaredSingular A i = 0 := by
  obtain ⟨V, h⟩ := exists_isSpectrum A; exact h.zero i hi

lemma squaredSingular_eq (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    squaredSingular A i = topSum A (i + 1) - topSum A i := by
  rw [topSum, topSum, Finset.sum_range_succ, add_sub_cancel_left]

lemma topSum_mono (A : Matrix (Fin m) (Fin n) ℝ) : Monotone (topSum A) := fun _ _ hab =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun i _ _ => squaredSingular_nonneg A i

lemma topSum_eq_min (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) : topSum A q = topSum A (min q n) := by
  refine (Finset.sum_subset (Finset.range_mono (min_le_left q n)) fun i hi hi' => ?_).symm
  refine squaredSingular_zero A ?_
  simp only [Finset.mem_range, lt_min_iff, not_and, not_lt] at hi hi'
  exact hi' hi

/-- A comparison of two matrices on all orthonormal families compares the partial sums. -/
lemma topSum_le_of {m' : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m') (Fin n) ℝ} {q : ℕ} {c : ℝ}
    (h : ∀ E : Matrix (Fin n) (Fin (min q n)) ℝ, Eᵀ * E = 1 → ∃ E' : Matrix (Fin n) (Fin (min q n)) ℝ,
      E'ᵀ * E' = 1 ∧ (Eᵀ * (Aᵀ * A) * E).trace ≤ (E'ᵀ * (Bᵀ * B) * E').trace + c) :
    topSum A q ≤ topSum B q + c := by
  obtain ⟨V, hV⟩ := exists_isSpectrum A
  obtain ⟨V', hV'⟩ := exists_isSpectrum B
  obtain ⟨E, hE, h1⟩ := hV.exists_trace_eq (min_le_right q n)
  obtain ⟨E', hE', h2⟩ := h E hE
  have h3 := hV'.trace_le hE'
  rw [topSum_eq_min A, topSum_eq_min B, topSum, topSum, ← h1]
  linarith

lemma squaredSingular_mul_orth {A : Matrix (Fin m) (Fin n) ℝ} {O : Matrix (Fin m) (Fin m) ℝ}
    {O' : Matrix (Fin n) (Fin n) ℝ} (hO : Oᵀ * O = 1) (hO' : O' * O'ᵀ = 1) :
    squaredSingular (O * A * O') = squaredSingular A := by
  have hO1 : O'ᵀ * O' = 1 := mul_eq_one_comm.1 hO'
  have e : (O * A * O')ᵀ * (O * A * O') = O'ᵀ * (Aᵀ * A) * O' := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul,
      show O'ᵀ * (Aᵀ * Oᵀ) * (O * A * O') = O'ᵀ * (Aᵀ * (Oᵀ * O) * A) * O' by simp only [Matrix.mul_assoc], hO,
      Matrix.mul_one]
  have h : ∀ q, topSum (O * A * O') q = topSum A q := by
    intro q
    refine le_antisymm ?_ ?_
    · refine (topSum_le_of (c := 0) fun E hE => ⟨O' * E, ?_, ?_⟩).trans (add_zero _).le
      · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O'ᵀ, hO1, Matrix.one_mul, hE]
      · rw [e, Matrix.transpose_mul, add_zero]; simp only [Matrix.mul_assoc]; rfl
    · refine (topSum_le_of (c := 0) fun E hE => ⟨O'ᵀ * E, ?_, ?_⟩).trans (add_zero _).le
      · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O'ᵀᵀ, Matrix.transpose_transpose, hO',
          Matrix.one_mul, hE]
      · rw [e, Matrix.transpose_mul, add_zero, Matrix.transpose_transpose,
          show Eᵀ * O' * (O'ᵀ * (Aᵀ * A) * O') * (O'ᵀ * E) = Eᵀ * (O' * O'ᵀ) * (Aᵀ * A) * (O' * O'ᵀ) * E by
            simp only [Matrix.mul_assoc], hO', Matrix.mul_one, Matrix.mul_one]
  funext i
  rw [squaredSingular_eq, squaredSingular_eq, h, h]

lemma entry_le_one {E : Matrix (Fin n) (Fin q) ℝ} (hE : Eᵀ * E = 1) (c : Fin n) (k : Fin q) : |E c k| ≤ 1 := by
  have h1 := congrFun (congrFun hE k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h2 : E c k * E c k ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun c => Eᵀ k c * E c k) (fun c _ => mul_self_nonneg (E c k))
      (Finset.mem_univ c)
  exact abs_le_one_iff_mul_self_le_one.2 h2

lemma trace_form_le {E : Matrix (Fin n) (Fin q) ℝ} (hE : Eᵀ * E = 1) (K : Matrix (Fin n) (Fin n) ℝ) :
    (Eᵀ * K * E).trace ≤ q * ∑ c, ∑ c', |K c c'| := by
  have h1 : ∀ k, (Eᵀ * K * E) k k ≤ ∑ c, ∑ c', |K c c'| := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_le_sum fun c' _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Matrix.transpose_apply]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    calc |E c k| * |K c c'| * |E c' k| ≤ 1 * |K c c'| * 1 := by
          gcongr
          · exact entry_le_one hE c k
          · exact entry_le_one hE c' k
      _ = |K c c'| := by ring
  calc (Eᵀ * K * E).trace ≤ ∑ _k : Fin q, ∑ c, ∑ c', |K c c'| := Finset.sum_le_sum fun k _ => h1 k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma topSum_le_add (A B : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) :
    topSum A q ≤ topSum B q + (min q n : ℕ) * ∑ c, ∑ c', |(Aᵀ * A - Bᵀ * B) c c'| := by
  refine topSum_le_of fun E hE => ⟨E, hE, ?_⟩
  have := trace_form_le hE (Aᵀ * A - Bᵀ * B)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub] at this
  linarith

lemma continuous_topSum (q : ℕ) : Continuous fun A : Matrix (Fin m) (Fin n) ℝ => topSum A q := by
  refine continuous_iff_continuousAt.2 fun B => ?_
  let g : Matrix (Fin m) (Fin n) ℝ → ℝ := fun A => (min q n : ℕ) * ∑ c, ∑ c', |(Aᵀ * A - Bᵀ * B) c c'|
  have hg : Continuous g := by
    refine continuous_const.mul (continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun c' _ => ?_)
    refine continuous_abs.comp (Continuous.matrix_elem ?_ c c')
    exact (continuous_id.matrix_transpose.matrix_mul continuous_id).sub continuous_const
  have hg0 : Tendsto g (𝓝 B) (𝓝 0) := by
    have := hg.tendsto B
    rwa [show g B = 0 by simp [g]] at this
  have h1 : ∀ A, |topSum A q - topSum B q| ≤ g A := by
    intro A
    rw [abs_le]
    have h2 := topSum_le_add A B q
    have h3 := topSum_le_add B A q
    have h4 : ∑ c, ∑ c', |(Bᵀ * B - Aᵀ * A) c c'| = ∑ c, ∑ c', |(Aᵀ * A - Bᵀ * B) c c'| :=
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by
        rw [Matrix.sub_apply, Matrix.sub_apply, abs_sub_comm]
    rw [h4] at h3
    constructor <;> simp only [g] <;> linarith
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun A => norm_nonneg _) (fun A => ?_) hg0)
  exact h1 A

/-- The ordered squared singular values are continuous. -/
lemma continuous_squaredSingular (i : ℕ) :
    Continuous fun A : Matrix (Fin m) (Fin n) ℝ => squaredSingular A i := by
  simp only [squaredSingular_eq]
  exact (continuous_topSum _).sub (continuous_topSum _)

lemma topSum_le_trace (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) : topSum A q ≤ (A * Aᵀ).trace := by
  obtain ⟨V, h⟩ := exists_isSpectrum A
  have h1 : (Aᵀ * A).trace = topSum A n := by
    rw [← Matrix.mul_one (Aᵀ * A), ← mul_eq_one_comm.1 h.orth, ← Matrix.mul_assoc, h.eigen, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, h.orth, Matrix.one_mul, Matrix.trace_diagonal, topSum, Finset.sum_range]
  rw [Matrix.trace_mul_comm, h1, topSum_eq_min]
  exact topSum_mono A (min_le_right q n)

/-! ### One layer -/

/-- The spectrum of the factor `T = J⁻¹ A`. -/
lemma IsSpectrum.transfer {a : ℝ} (ha : 0 < a) {A : Matrix (Fin m) (Fin n) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    {l : ℕ → ℝ} (h : IsSpectrum (Aᵀ * A) V l) :
    IsSpectrum ((transfer a A)ᵀ * transfer a A) V fun i => l i / (l i + a) := by
  have hp : ∀ i, 0 < l i + a := fun i => by linarith [h.nonneg i]
  refine ⟨h.orth, ?_, fun i k hik => ?_, fun i => div_nonneg (h.nonneg i) (hp i).le, fun i hi => by
    simp [h.zero i hi]⟩
  · set J := gramRoot a A
    have hJ : IsUnit J.det := isUnit_gramRoot_det ha A
    have hJT : Jᵀ = J := gramRoot_transpose a A
    have h1 : J * J * (A * V) = A * V * Matrix.diagonal fun i : Fin n => l i + a := by
      rw [gramRoot_mul_self ha, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
        show A * Aᵀ * (A * V) = A * (Aᵀ * A * V) by simp only [Matrix.mul_assoc], h.eigen, ← Matrix.mul_assoc]
      ext c i
      simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; ring
    have h2 : J⁻¹ * J⁻¹ * (A * V) = A * V * Matrix.diagonal fun i : Fin n => (l i + a)⁻¹ := by
      have e1 : J⁻¹ * J⁻¹ * (J * J * (A * V)) = A * V := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc J⁻¹, ← Matrix.mul_assoc J⁻¹ J, Matrix.nonsing_inv_mul _ hJ,
          Matrix.one_mul, Matrix.nonsing_inv_mul _ hJ, Matrix.one_mul]
      rw [h1, ← Matrix.mul_assoc] at e1
      have e2 := congrArg (fun X => X * Matrix.diagonal fun i : Fin n => (l i + a)⁻¹) e1
      simp only [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal] at e2
      have e3 : (Matrix.diagonal fun i : Fin n => (l i + a) * (l i + a)⁻¹) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [← Matrix.diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hp i).ne'
      rw [e3, Matrix.mul_one] at e2
      simp only [Matrix.mul_assoc]
      exact e2
    have e : (ExactDropoutLossBarriersBetweenArbitraryDeep.transfer a A)ᵀ *
        ExactDropoutLossBarriersBetweenArbitraryDeep.transfer a A * V = Aᵀ * (J⁻¹ * J⁻¹ * (A * V)) := by
      rw [ExactDropoutLossBarriersBetweenArbitraryDeep.transfer, Matrix.transpose_mul,
        Matrix.transpose_nonsing_inv, hJT]
      simp only [Matrix.mul_assoc]; rfl
    rw [e, h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.eigen, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    simp only [div_eq_mul_inv]
  · have h1 := h.anti hik
    change l k / (l k + a) ≤ l i / (l i + a)
    rw [div_le_div_iff₀ (hp k) (hp i)]
    nlinarith

/-- The upper bounds of Ky Fan's inequality with the numbers `w`. -/
def KyFanBound (C : Matrix (Fin n) (Fin n) ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ (q : ℕ) (E : Matrix (Fin n) (Fin q) ℝ), Eᵀ * E = 1 → (Eᵀ * C * E).trace ≤ ∑ i ∈ Finset.range q, w i

/-- Bessel's inequality for a system of orthogonal vectors of norm at most one. -/
lemma sum_sq_row_le_of_diagonal {Y : Matrix (Fin m) (Fin n) ℝ} {ε : Fin n → ℝ}
    (hY : Yᵀ * Y = Matrix.diagonal ε) (hε : ∀ i, ε i ≤ 1) {E : Matrix (Fin m) (Fin q) ℝ} (hE : Eᵀ * E = 1)
    (k : Fin q) : ∑ i, (Eᵀ * Y) k i ^ 2 ≤ 1 := by
  set z : Fin n → ℝ := fun i => (Eᵀ * Y) k i
  set s := ∑ i, z i ^ 2
  have h1 : ∑ c, E c k ^ 2 = 1 := by
    have := congrFun (congrFun hE k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [← this]; exact Finset.sum_congr rfl fun c _ => by rw [Matrix.transpose_apply, sq]
  have h2 : ∑ c, E c k * Y.mulVec z c = s := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq]
    conv_rhs => rw [show z i = ∑ c, E c k * Y c i from by
      simp only [z]; rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun c _ => rfl]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : z i = ∑ c, E c k * Y c i := by
      simp only [z]; rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun c _ => rfl
    rw [← this]; ring
  have h3 : ∑ c, Y.mulVec z c ^ 2 = ∑ i, ε i * z i ^ 2 := by
    have e1 : ∑ c, Y.mulVec z c ^ 2 = z ⬝ᵥ (Yᵀ * Y).mulVec z := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact Finset.sum_congr rfl fun c _ => sq _
    rw [e1, hY, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_diagonal]; ring
  have h4 : s ^ 2 ≤ s := by
    have h5 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => E c k) (Y.mulVec z)
    rw [h2, h1, h3, one_mul] at h5
    exact h5.trans (Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (hε i))
  have h6 : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_contra! hs
  nlinarith

/-- Ky Fan's inequality for `T Tᵀ` in terms of the spectrum of `Tᵀ T`. -/
lemma IsSpectrum.trace_transpose_le {T : Matrix (Fin m) (Fin n) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {h : ℕ → ℝ}
    (hT : IsSpectrum (Tᵀ * T) V h) {E : Matrix (Fin m) (Fin q) ℝ} (hE : Eᵀ * E = 1) :
    ((Eᵀ * T) * (Eᵀ * T)ᵀ).trace ≤ ∑ i ∈ Finset.range q, h i := by
  let Y : Matrix (Fin m) (Fin n) ℝ := T * V * Matrix.diagonal fun i : Fin n => (√(h i))⁻¹
  let ε : Fin n → ℝ := fun i => if h i = 0 then 0 else 1
  have hTV : (T * V)ᵀ * (T * V) = Matrix.diagonal fun i : Fin n => h i := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᵀ, hT.eigen, ← Matrix.mul_assoc, hT.orth,
      Matrix.one_mul]
  have hY : Yᵀ * Y = Matrix.diagonal ε := by
    have e : Yᵀ * Y = Matrix.diagonal (fun i : Fin n => (√(h i))⁻¹) * ((T * V)ᵀ * (T * V)) *
        Matrix.diagonal (fun i : Fin n => (√(h i))⁻¹) := by
      simp only [Y]
      rw [Matrix.transpose_mul (T * V), Matrix.diagonal_transpose]; simp only [Matrix.mul_assoc]
    rw [e, hTV, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    simp only [ε]
    split_ifs with h0
    · rw [h0]; simp
    · have h1 := Real.mul_self_sqrt (hT.nonneg i)
      have h2 : √(h i) ≠ 0 := fun h3 => h0 (by rw [← h1, h3, mul_zero])
      rw [mul_right_comm, ← mul_inv, h1, inv_mul_cancel₀ h0]
  have hε : ∀ i, ε i ≤ 1 := fun i => by simp only [ε]; split_ifs <;> norm_num
  have hcol : ∀ k (i : Fin n), (Eᵀ * (T * V)) k i ^ 2 = (Eᵀ * Y) k i ^ 2 * h i := by
    intro k i
    have e : (Eᵀ * Y) k i = (Eᵀ * (T * V)) k i * (√(h i))⁻¹ := by
      simp only [Y]
      rw [← Matrix.mul_assoc Eᵀ (T * V), Matrix.mul_diagonal]
    by_cases h0 : h i = 0
    · have h1 := congrFun (congrFun hTV i) i
      rw [Matrix.mul_apply, Matrix.diagonal_apply_eq, h0] at h1
      have h2 : ∀ c, (T * V) c i = 0 := fun c =>
        mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg _).1 h1 c
          (Finset.mem_univ c))
      rw [h0, mul_zero, Matrix.mul_apply, Finset.sum_eq_zero fun c _ => by rw [h2 c, mul_zero]]
      simp
    · have h1 := Real.mul_self_sqrt (hT.nonneg i)
      rw [e, mul_pow, inv_pow, Real.sq_sqrt (hT.nonneg i), mul_assoc, inv_mul_cancel₀ h0, mul_one]
  have h1 : ((Eᵀ * T) * (Eᵀ * T)ᵀ).trace = ∑ i : Fin n, (∑ k, (Eᵀ * Y) k i ^ 2) * h i := by
    have e : (Eᵀ * T) * (Eᵀ * T)ᵀ = (Eᵀ * (T * V)) * (Eᵀ * (T * V))ᵀ := by
      rw [← Matrix.mul_assoc Eᵀ T V, Matrix.transpose_mul (Eᵀ * T) V, Matrix.mul_assoc _ V, ← Matrix.mul_assoc V,
        mul_eq_one_comm.1 hT.orth, Matrix.one_mul]
    rw [e, trace_self_transpose, Finset.sum_comm]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hcol k i
  rw [h1]
  let c : ℕ → ℝ := fun i => if hi : i < n then ∑ k, (Eᵀ * Y) k ⟨i, hi⟩ ^ 2 else 0
  have hc : ∀ i : Fin n, c i = ∑ k, (Eᵀ * Y) k i ^ 2 := fun i => by simp [c, i.2]
  have h2 : ∑ i : Fin n, (∑ k, (Eᵀ * Y) k i ^ 2) * h i = ∑ i ∈ Finset.range n, c i * h i := by
    rw [Finset.sum_range]; exact Finset.sum_congr rfl fun i _ => by rw [hc]
  rw [h2]
  refine sum_mul_le_sum_range hT.anti hT.nonneg (fun i hi => ?_) (fun i hi => ?_) ?_
  · rw [hc ⟨i, hi⟩]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
  · rw [hc ⟨i, hi⟩]
    -- the column of `Y` has norm at most one
    have h3 := trace_projection (Z := Yᵀ.submatrix (fun _ : Fin 1 => (⟨i, hi⟩ : Fin n)) id) hE
    have h4 := Factors.trace_mul_transpose_nonneg (Yᵀ.submatrix (fun _ : Fin 1 => (⟨i, hi⟩ : Fin n)) id -
      Yᵀ.submatrix (fun _ : Fin 1 => (⟨i, hi⟩ : Fin n)) id * E * Eᵀ)
    have h5 : ((Yᵀ.submatrix (fun _ : Fin 1 => (⟨i, hi⟩ : Fin n)) id) *
        (Yᵀ.submatrix (fun _ : Fin 1 => (⟨i, hi⟩ : Fin n)) id)ᵀ).trace = ε ⟨i, hi⟩ := by
      have := congrFun (congrFun hY ⟨i, hi⟩) ⟨i, hi⟩
      rw [Matrix.diagonal_apply_eq, Matrix.mul_apply] at this
      rw [Matrix.trace_fin_one, Matrix.mul_apply, ← this]; rfl
    have h6 : ((Yᵀ.submatrix (fun _ : Fin 1 => (⟨i, hi⟩ : Fin n)) id * E) *
        (Yᵀ.submatrix (fun _ : Fin 1 => (⟨i, hi⟩ : Fin n)) id * E)ᵀ).trace = ∑ k, (Eᵀ * Y) k ⟨i, hi⟩ ^ 2 := by
      rw [Matrix.trace_fin_one, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.transpose_apply, ← sq]
      congr 1
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [h5, h6] at h3
    linarith [hε ⟨i, hi⟩]
  · rw [Finset.sum_range, Finset.sum_congr rfl fun i _ => hc i, Finset.sum_comm]
    refine (Finset.sum_le_sum fun k _ => sum_sq_row_le_of_diagonal hY hε hE k).trans ?_
    simp

/-- One layer of the bound (4). -/
lemma KyFanBound.step {T : Matrix (Fin m) (Fin n) ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {h w : ℕ → ℝ}
    (hT : IsSpectrum (Tᵀ * T) V h) {R : Matrix (Fin n) (Fin p) ℝ} (hC : KyFanBound (R * Rᵀ) w)
    (hw : ∀ i, 0 ≤ w i) : KyFanBound ((T * R) * (T * R)ᵀ) fun i => h i * w i := by
  intro q E hE
  obtain ⟨V', hV'⟩ := exists_isSpectrum Rᵀ
  rw [Matrix.transpose_transpose] at hV'
  set γ := squaredSingular Rᵀ
  have e1 : Eᵀ * ((T * R) * (T * R)ᵀ) * E = (Tᵀ * E)ᵀ * (R * Rᵀ) * (Tᵀ * E) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
  let M : ℕ → ℝ := fun i => if hi : i < n then ∑ k, ((Tᵀ * E)ᵀ * V') k ⟨i, hi⟩ ^ 2 else 0
  let M' : ℕ → ℝ := fun i => if i < q then h i else 0
  have hM : ∀ i : Fin n, M i = ∑ k, ((Tᵀ * E)ᵀ * V') k i ^ 2 := fun i => by simp [M, i.2]
  have hM0 : ∀ i, 0 ≤ M i := fun i => by
    simp only [M]; split_ifs
    · exact Finset.sum_nonneg fun k _ => sq_nonneg _
    · exact le_rfl
  have hM'0 : ∀ i, 0 ≤ M' i := fun i => by simp only [M']; split_ifs; exacts [hT.nonneg i, le_rfl]
  have hM'anti : Antitone M' := by
    intro i k hik
    simp only [M']
    split_ifs with h1 h2 h2
    · exact hT.anti hik
    · exact absurd (hik.trans_lt h1) h2
    · exact hT.nonneg i
    · exact le_rfl
  have hM'sum : ∀ p, ∑ i ∈ Finset.range p, M' i = ∑ i ∈ Finset.range (min p q), h i := by
    intro p
    simp only [M']
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp
  have hET : (Tᵀ * E)ᵀ = Eᵀ * T := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  -- the partial sums of the weights for at most `n` indices
  have hpart : ∀ p ≤ n, ∑ i ∈ Finset.range p, M i ≤ ∑ i ∈ Finset.range p, M' i := by
    intro p hp
    let W : Matrix (Fin n) (Fin p) ℝ := V'.submatrix id (Fin.castLE hp)
    have hW : Wᵀ * W = 1 := by
      have := congrArg (fun X => X.submatrix (Fin.castLE hp) (Fin.castLE hp)) hV'.orth
      simp only [Matrix.submatrix_one _ (Fin.castLE_injective hp)] at this
      rw [← this]; ext i k; simp [W, Matrix.mul_apply]
    have h1 : ∑ i ∈ Finset.range p, M i = ((Eᵀ * T * W) * (Eᵀ * T * W)ᵀ).trace := by
      rw [trace_self_transpose, Finset.sum_comm, Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show M i = M (Fin.castLE hp i) from rfl, hM, hET]
      exact Finset.sum_congr rfl fun k _ => rfl
    rw [h1, hM'sum]
    rcases le_total p q with hpq | hpq
    · rw [min_eq_left hpq]
      have h2 := trace_projection (Z := (T * W)ᵀ) hE
      have h3 := Factors.trace_mul_transpose_nonneg ((T * W)ᵀ - (T * W)ᵀ * E * Eᵀ)
      have h4 := hT.trace_le hW
      have h5 : ((T * W)ᵀ * (T * W)ᵀᵀ).trace = (Wᵀ * (Tᵀ * T) * W).trace := by
        rw [Matrix.transpose_transpose, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      have h6 : (((T * W)ᵀ * E) * ((T * W)ᵀ * E)ᵀ).trace = ((Eᵀ * T * W) * (Eᵀ * T * W)ᵀ).trace := by
        have : ((T * W)ᵀ * E) = (Eᵀ * T * W)ᵀ := by
          rw [Matrix.mul_assoc Eᵀ, Matrix.transpose_mul Eᵀ, Matrix.transpose_transpose]
        rw [this, Matrix.transpose_transpose, Matrix.trace_mul_comm]
      rw [h5, h6] at h2
      linarith
    · rw [min_eq_right hpq]
      have h2 := trace_projection (Z := Eᵀ * T) hW
      have h3 := Factors.trace_mul_transpose_nonneg (Eᵀ * T - Eᵀ * T * W * Wᵀ)
      have h4 := hT.trace_transpose_le hE
      linarith
  have hpart' : ∀ p, ∑ i ∈ Finset.range p, M i ≤ ∑ i ∈ Finset.range p, M' i := by
    intro p
    rcases le_total p n with hp | hp
    · exact hpart p hp
    · have h1 : ∑ i ∈ Finset.range p, M i = ∑ i ∈ Finset.range n, M i := by
        refine (Finset.sum_subset (Finset.range_mono hp) fun i _ hi => ?_).symm
        simp only [Finset.mem_range] at hi
        simp [M, hi]
      rw [h1]
      exact (hpart n le_rfl).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hp) fun i _ _ => hM'0 i)
  have hγw : ∀ p, ∑ i ∈ Finset.range p, γ i ≤ ∑ i ∈ Finset.range p, w i := by
    have h1 : ∀ p ≤ n, ∑ i ∈ Finset.range p, γ i ≤ ∑ i ∈ Finset.range p, w i := by
      intro p hp
      obtain ⟨E', hE', h2⟩ := hV'.exists_trace_eq hp
      rw [← h2]; exact hC p E' hE'
    intro p
    rcases le_total p n with hp | hp
    · exact h1 p hp
    · have h2 : ∑ i ∈ Finset.range p, γ i = ∑ i ∈ Finset.range n, γ i := by
        refine (Finset.sum_subset (Finset.range_mono hp) fun i _ hi => ?_).symm
        simp only [Finset.mem_range, not_lt] at hi
        exact hV'.zero i hi
      rw [h2]
      exact (h1 n le_rfl).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hp) fun i _ _ => hw i)
  calc (Eᵀ * ((T * R) * (T * R)ᵀ) * E).trace = ∑ i ∈ Finset.range n, γ i * M i := by
        rw [e1, hV'.trace_eq, Finset.sum_range]
        exact Finset.sum_congr rfl fun i _ => by rw [hM, mul_comm]
    _ ≤ ∑ i ∈ Finset.range n, γ i * M' i := sum_mul_le_of_partial hV'.anti hV'.nonneg hpart' n
    _ = ∑ i ∈ Finset.range n, M' i * γ i := Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ ∑ i ∈ Finset.range n, M' i * w i := sum_mul_le_of_partial hM'anti hM'0 hγw n
    _ = ∑ i ∈ (Finset.range n).filter (· < q), h i * w i := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ => by simp only [M', ite_mul, zero_mul]
    _ ≤ ∑ i ∈ Finset.range q, h i * w i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ =>
          mul_nonneg (hT.nonneg i) (hw i)
        exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2

end plain

variable {N : Network}

/-- The list of the entries `i` of the ordered spectra of all layers. -/
noncomputable def spectrumRow (A : HiddenTuple N) (i : ℕ) (j : Fin N.L) : ℝ := squaredSingular (A j) i

lemma kyFanBound_prefix (A : HiddenTuple N) (m : Fin (N.L + 1)) :
    KyFanBound (transferPrefix N A m * (transferPrefix N A m)ᵀ) fun i =>
      ∏ j : Fin N.L, if j.val < m.val then spectrumRow A i j / (spectrumRow A i j + N.a j) else 1 := by
  induction m using Fin.induction with
  | zero =>
    intro q E hE
    have h1 : ∀ {n : ℕ} {E : Matrix (Fin n) (Fin q) ℝ}, Eᵀ * E = 1 →
        (Eᵀ * ((1 : Matrix (Fin n) (Fin n) ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ) * E).trace = q := by
      intro n E hE
      rw [Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one, hE, Matrix.trace_one, Fintype.card_fin]
    refine (le_of_eq (h1 hE)).trans ?_
    simp
  | succ l ih =>
    obtain ⟨V, hV⟩ := exists_isSpectrum (A l)
    have h1 := KyFanBound.step (hV.transfer (N.a_pos l)) ih fun i => Finset.prod_nonneg fun j _ => by
      split_ifs
      · exact div_nonneg (squaredSingular_nonneg _ _) (add_nonneg (squaredSingular_nonneg _ _) (N.a_pos j).le)
      · exact zero_le_one
    rw [transferPrefix_succ]
    intro q E hE
    refine (h1 q E hE).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    exact (prod_lt_succ (fun j => spectrumRow A i j / (spectrumRow A i j + N.a j)) l).symm

/-- **The bound (4).** The gain is at most the sum of the gains of the ordered spectra. -/
theorem tupleGain_le_sum (A : HiddenTuple N) :
    tupleGain N A ≤ ∑ i ∈ Finset.range (N.dim (Fin.last N.L)), gain N (spectrumRow A i) := by
  have h1 := kyFanBound_prefix A (Fin.last N.L) _ (1 : Matrix (Fin (N.dim (Fin.last N.L))) _ ℝ)
    (by rw [Matrix.transpose_one, Matrix.mul_one])
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h1
  rw [tupleGain, Matrix.trace_mul_comm]
  refine h1.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  exact Finset.prod_congr rfl fun j _ => by simp

lemma spectrumRow_nonneg (A : HiddenTuple N) (i : ℕ) (j : Fin N.L) : 0 ≤ spectrumRow A i j :=
  squaredSingular_nonneg _ _

lemma spectrumRow_antitone (A : HiddenTuple N) (j : Fin N.L) : Antitone fun i => spectrumRow A i j :=
  squaredSingular_antitone _

lemma sum_spectrumRow_le {A : HiddenTuple N} (hA : UnitRowTuple N A) (j : Fin N.L) (q : ℕ) :
    ∑ i ∈ Finset.range q, spectrumRow A i j ≤ N.n j :=
  (topSum_le_trace (A j) q).trans (le_of_eq (trace_gram (hA j)))

lemma spectralVector_eq (k : ℕ) (W : Weights N) :
    spectralVector N k W = spectrumRow (normalizedWeight N W) (k - 1) := rfl

end ExactDropoutLossBarriersBetweenArbitraryDeep
