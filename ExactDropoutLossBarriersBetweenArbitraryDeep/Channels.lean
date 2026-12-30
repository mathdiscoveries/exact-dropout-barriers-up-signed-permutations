/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Normal
public import ExactDropoutLossBarriersBetweenArbitraryDeep.Scalar

/-!
# Channels of a tuple with unit rows

A channel is a singular vector of every `A_j` at once: the left singular vector of one layer is the right
singular vector of the next. The gain is at least the sum of the gains `f(x)` of any orthonormal family
of channels, by Bessel's inequality, and it equals the sum if nothing else is present.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open scoped Matrix

section plain

variable {m n r : ℕ}

lemma eq_zero_of_trace_mul_transpose {X : Matrix (Fin m) (Fin n) ℝ} (h : (X * Xᵀ).trace = 0) : X = 0 := by
  have h1 : ∀ i, (X * Xᵀ) i i = ∑ k, X i k ^ 2 := fun i => by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply, sq]
  have h2 : ∑ i, ∑ k, X i k ^ 2 = 0 := by rw [← h]; exact Finset.sum_congr rfl fun i _ => (h1 i).symm
  ext i k
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg (X i k)).1 h2
    i (Finset.mem_univ i)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (X i k)).1 h3 k (Finset.mem_univ k)
  exact pow_eq_zero_iff two_ne_zero |>.1 h4

/-- The root `J` acts on an eigenvector of `A Aᵀ` by the root of the shifted eigenvalue. -/
lemma gramRoot_mul_of_eigen {a : ℝ} (ha : 0 < a) {A : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ}
    {x : Fin r → ℝ} (hx : ∀ i, 0 ≤ x i) (h : A * Aᵀ * U = U * Matrix.diagonal x) :
    gramRoot a A * U = U * Matrix.diagonal fun i => √(x i + a) := by
  set K := gramRoot a A
  set s : Fin r → ℝ := fun i => √(x i + a)
  have hs : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (by linarith [hx i])
  have h1 : K * (K * U - U * Matrix.diagonal s) = -((K * U - U * Matrix.diagonal s) * Matrix.diagonal s) := by
    have e1 : K * (K * U) = U * (Matrix.diagonal s * Matrix.diagonal s) := by
      rw [← Matrix.mul_assoc, gramRoot_mul_self ha, Matrix.add_mul, h, Matrix.diagonal_mul_diagonal,
        Matrix.smul_mul, Matrix.one_mul]
      ext i k
      simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, s,
        Real.mul_self_sqrt (by linarith [hx k] : 0 ≤ x k + a)]
      ring
    rw [Matrix.mul_sub, e1, Matrix.sub_mul, ← Matrix.mul_assoc K, Matrix.mul_assoc U]
    abel
  set E := K * U - U * Matrix.diagonal s
  have h2 : E = 0 := by
    have hE : ∀ k, (fun i => E i k) = 0 := by
      intro k
      have h3 := (gramRoot_posSemidef a A).dotProduct_mulVec_nonneg fun i => E i k
      have h4 : (gramRoot a A).mulVec (fun i => E i k) = fun i => -(E i k * s k) := by
        funext i
        have := congrFun (congrFun h1 i) k
        rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.mul_diagonal] at this
        exact this
      rw [h4] at h3
      simp only [dotProduct, Pi.star_apply, star_trivial] at h3
      have h5 : ∑ i, E i k ^ 2 * s k ≤ 0 := by
        have : ∑ i, E i k * -(E i k * s k) = -∑ i, E i k ^ 2 * s k := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        linarith
      funext i
      have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (sq_nonneg (E i k)) (hs k).le).1
        (le_antisymm h5 (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg (E i k)) (hs k).le)) i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h6).resolve_right (hs k).ne')
    ext i k
    exact congrFun (hE k) i
  exact sub_eq_zero.1 h2

lemma transfer_mul_of_eigen {a : ℝ} (ha : 0 < a) {A : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ} {x : Fin r → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h1 : A * V = U * Matrix.diagonal fun i => √(x i)) (h2 : Aᵀ * U = V * Matrix.diagonal fun i => √(x i)) :
    transfer a A * V = U * Matrix.diagonal fun i => √(x i / (x i + a)) := by
  have h3 : A * Aᵀ * U = U * Matrix.diagonal x := by
    rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 2; funext i; exact Real.mul_self_sqrt (hx i)
  have h4 := gramRoot_mul_of_eigen ha hx h3
  have h5 : gramRoot a A * (transfer a A * V) =
      gramRoot a A * (U * Matrix.diagonal fun i => √(x i / (x i + a))) := by
    rw [← Matrix.mul_assoc, gramRoot_mul_transfer ha, h1, ← Matrix.mul_assoc, h4, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal]
    congr 2; funext i
    have : 0 < x i + a := by linarith [hx i]
    rw [← Real.sqrt_mul this.le, mul_div_cancel₀ _ this.ne']
  have hu := isUnit_gramRoot_det ha A
  have := congrArg (fun X => (gramRoot a A)⁻¹ * X) h5
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul] using this

/-- Pythagoras for the projection to the span of the orthonormal columns of `V`. -/
lemma trace_projection {Z : Matrix (Fin m) (Fin n) ℝ} {V : Matrix (Fin n) (Fin r) ℝ} (h0 : Vᵀ * V = 1) :
    (Z * Zᵀ).trace = ((Z * V) * (Z * V)ᵀ).trace + ((Z - Z * V * Vᵀ) * (Z - Z * V * Vᵀ)ᵀ).trace := by
  have e1 : (Z * V * Vᵀ) * (Z * V * Vᵀ)ᵀ = (Z * V) * (Z * V)ᵀ := by
    rw [Matrix.transpose_mul (Z * V), Matrix.transpose_transpose, Matrix.mul_assoc (Z * V),
      ← Matrix.mul_assoc Vᵀ, h0, Matrix.one_mul]
  have e2 : (Z * V * Vᵀ) * Zᵀ = (Z * V) * (Z * V)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc]
  have e3 : Z * (Z * V * Vᵀ)ᵀ = (Z * V) * (Z * V)ᵀ := by
    rw [Matrix.transpose_mul (Z * V), Matrix.transpose_transpose, ← Matrix.mul_assoc]
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e1, e2, e3, sub_self, sub_zero,
    Matrix.trace_sub]
  ring

lemma trace_image_eq {Z : Matrix (Fin m) (Fin n) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    {V' : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ} (h0 : V'ᵀ * V' = 1) (h : Z * V = V' * Matrix.diagonal s) :
    ((Z * V) * (Z * V)ᵀ).trace = ∑ i, s i * s i := by
  rw [Matrix.trace_mul_comm, h, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc V'ᵀ, h0, Matrix.one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

lemma rest_eq_zero (G : Matrix (Fin m) (Fin m) ℝ) {B : Matrix (Fin m) (Fin n) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    (h : B * V * Vᵀ = B) :
    G * B * (1 : Matrix (Fin n) (Fin n) ℝ) - G * B * (1 : Matrix (Fin n) (Fin n) ℝ) * V * Vᵀ = 0 := by
  rw [Matrix.mul_one, Matrix.mul_assoc G, Matrix.mul_assoc G, h, sub_self]

lemma trace_gram {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i, ∑ k, A i k ^ 2 = 1) : (A * Aᵀ).trace = m := by
  have : ∀ i, (A * Aᵀ).diag i = 1 := fun i => by
    rw [Matrix.diag_apply, Matrix.mul_apply, ← hA i]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply, sq]
  rw [Matrix.trace, Finset.sum_congr rfl fun i _ => this i]; simp

end plain

variable {N : Network}

/-- The columns of `U` are orthonormal channels of `A`: the matrix `A_j` maps the column `i` of `U_{j-1}`
to `√x_{ij}` times the column `i` of `U_j`, and its transpose maps it back. -/
structure Channels (A : HiddenTuple N) {r : ℕ} (U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ)
    (x : Fin r → Fin N.L → ℝ) : Prop where
  orth : ∀ m, (U m)ᵀ * U m = 1
  nonneg : ∀ i j, 0 ≤ x i j
  out : ∀ j, A j * U j.castSucc = U j.succ * Matrix.diagonal fun i => √(x i j)
  back : ∀ j, (A j)ᵀ * U j.succ = U j.castSucc * Matrix.diagonal fun i => √(x i j)

/-- The channels at the input, as a matrix with `d` rows. -/
def atInput {r : ℕ} (U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ) :
    Matrix (Fin N.d) (Fin r) ℝ := U 0

lemma prod_lt_succ (h : Fin N.L → ℝ) (l : Fin N.L) :
    (∏ j : Fin N.L, if j.val < l.val + 1 then h j else 1) =
      h l * ∏ j : Fin N.L, if j.val < l.val then h j else 1 := by
  have e : ∀ j : Fin N.L, (if j.val < l.val + 1 then h j else 1) =
      (if j = l then h j else 1) * if j.val < l.val then h j else 1 := by
    intro j
    by_cases h1 : j = l
    · subst h1; simp
    · have : j.val ≠ l.val := fun h => h1 (Fin.ext h)
      by_cases h2 : j.val < l.val
      · simp [h1, h2, Nat.lt_succ_of_lt h2]
      · have h3 : ¬ j.val < l.val + 1 := by omega
        simp only [h1, h2, h3, ite_false, mul_one]
  rw [Finset.prod_congr rfl fun j _ => e j, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

namespace Channels

variable {A : HiddenTuple N} {r : ℕ} {U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ}
  {x : Fin r → Fin N.L → ℝ}

lemma transfer_mul (h : Channels A U x) (j : Fin N.L) :
    transfer (N.a j) (A j) * U j.castSucc =
      U j.succ * Matrix.diagonal fun i => √(x i j / (x i j + N.a j)) :=
  transfer_mul_of_eigen (N.a_pos j) (fun i => h.nonneg i j) (h.out j) (h.back j)

lemma prefix_mul (h : Channels A U x) (m : Fin (N.L + 1)) :
    transferPrefix N A m * atInput U = U m * Matrix.diagonal fun i =>
      ∏ j : Fin N.L, if j.val < m.val then √(x i j / (x i j + N.a j)) else 1 := by
  induction m using Fin.induction with
  | zero =>
    have : (1 : Matrix (Fin N.d) (Fin N.d) ℝ) * atInput U = atInput U * Matrix.diagonal fun _ : Fin r => (1 : ℝ) := by
      rw [Matrix.one_mul, Matrix.diagonal_one, Matrix.mul_one]
    refine this.trans ?_
    change atInput U * _ = atInput U * _
    congr 2; funext i
    exact (Finset.prod_eq_one fun j _ => ite_eq_right (Nat.not_lt_zero _)).symm
  | succ l ih =>
    rw [transferPrefix_succ, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h.transfer_mul, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal]
    congr 2; funext i
    exact (prod_lt_succ (fun j => √(x i j / (x i j + N.a j))) l).symm

lemma prod_sqrt (h : Channels A U x) (i : Fin r) :
    (∏ j, √(x i j / (x i j + N.a j))) * (∏ j, √(x i j / (x i j + N.a j))) = gain N (x i) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => Real.mul_self_sqrt
    (div_nonneg (h.nonneg i j) (add_nonneg (h.nonneg i j) (N.a_pos j).le))

lemma full_mul (h : Channels A U x) :
    fullTransfer N A * atInput U = U (Fin.last N.L) * Matrix.diagonal fun i => ∏ j, √(x i j / (x i j + N.a j)) := by
  refine (h.prefix_mul (Fin.last N.L)).trans ?_
  congr 2; funext i
  exact Finset.prod_congr rfl fun j _ => by simp

lemma trace_image (h : Channels A U x) :
    ((fullTransfer N A * atInput U) * (fullTransfer N A * atInput U)ᵀ).trace = ∑ i, gain N (x i) :=
  (trace_image_eq (h.orth _) h.full_mul).trans (Finset.sum_congr rfl fun i _ => h.prod_sqrt i)

/-- The part of the gain outside the channels. -/
lemma gain_eq (h : Channels A U x) : tupleGain N A = ∑ i, gain N (x i) +
    ((fullTransfer N A - fullTransfer N A * atInput U * (atInput U)ᵀ) *
      (fullTransfer N A - fullTransfer N A * atInput U * (atInput U)ᵀ)ᵀ).trace := by
  rw [← h.trace_image, tupleGain, Matrix.trace_mul_comm]
  exact trace_projection (h.orth 0)

/-- The gain is at least the gain of the channels. -/
theorem sum_gain_le (h : Channels A U x) : ∑ i, gain N (x i) ≤ tupleGain N A := by
  rw [h.gain_eq]
  exact le_add_of_nonneg_right (Factors.trace_mul_transpose_nonneg _)

lemma gram_mul (h : Channels A U x) (j : Fin N.L) :
    A j * (A j)ᵀ * U j.succ = U j.succ * Matrix.diagonal fun i => x i j := by
  rw [Matrix.mul_assoc, h.back, ← Matrix.mul_assoc, h.out, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  congr 2; funext i; exact Real.mul_self_sqrt (h.nonneg i j)

/-- Without a remainder in a layer the matrix is determined by its channels. -/
lemma eq_of_sum (h : Channels A U x) (hA : UnitRowTuple N A) {j : Fin N.L} (hs : ∑ i, x i j = N.n j) :
    A j = U j.succ * (Matrix.diagonal fun i => √(x i j)) * (U j.castSucc)ᵀ := by
  rw [← h.out]
  refine sub_eq_zero.1 (eq_zero_of_trace_mul_transpose ?_)
  have h1 := trace_projection (Z := A j) (h.orth j.castSucc)
  rw [trace_gram (hA j), trace_image_eq (h.orth j.succ) (h.out j),
    Finset.sum_congr rfl fun i _ => Real.mul_self_sqrt (h.nonneg i j), hs] at h1
  exact left_eq_add.1 h1

/-- Without remainders the product `T_L ⋯ T_1` is carried by the channels. -/
lemma full_eq (h : Channels A U x) (hA : UnitRowTuple N A) (hs : ∀ j, ∑ i, x i j = N.n j) :
    fullTransfer N A - fullTransfer N A * atInput U * (atInput U)ᵀ = 0 := by
  have key : ∀ m : Fin (N.L + 1), m ≠ 0 →
      transferPrefix N A m - transferPrefix N A m * atInput U * (atInput U)ᵀ = 0 := by
    intro m
    induction m using Fin.induction with
    | zero => exact fun h => (h rfl).elim
    | succ l ih =>
      intro _
      rw [transferPrefix_succ]
      by_cases hl : l.castSucc = 0
      · obtain ⟨l, hl'⟩ := l
        have : l = 0 := by simpa using hl
        subst this
        have e : A ⟨0, hl'⟩ * U (Fin.castSucc ⟨0, hl'⟩) * (U (Fin.castSucc ⟨0, hl'⟩))ᵀ = A ⟨0, hl'⟩ := by
          rw [h.out]; exact (h.eq_of_sum hA (hs ⟨0, hl'⟩)).symm
        exact rest_eq_zero (gramRoot (N.a ⟨0, hl'⟩) (A ⟨0, hl'⟩))⁻¹ e
      · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_sub, ← Matrix.mul_assoc, ih hl, Matrix.mul_zero]
  exact key (Fin.last N.L) (by
      intro h; have h1 := congrArg Fin.val h; have h2 := N.two_le_L; simp at h1; omega)

lemma gain_eq_sum (h : Channels A U x) (hA : UnitRowTuple N A) (hs : ∀ j, ∑ i, x i j = N.n j) :
    tupleGain N A = ∑ i, gain N (x i) := by
  rw [h.gain_eq, h.full_eq hA hs]
  simp

lemma le_dim (h : Channels A U x) (m : Fin (N.L + 1)) : r ≤ N.dim m := by
  have h2 : (U m).rank = r := by
    have := Matrix.rank_transpose_mul_self (U m)
    rw [h.orth, Matrix.rank_one, Fintype.card_fin] at this
    exact this.symm
  have := (U m).rank_le_card_height
  rw [h2, Fintype.card_fin] at this
  exact this

lemma rank_le (h : Channels A U x) : r ≤ maxRank N := by
  refine le_csInf ⟨_, Set.mem_insert _ _⟩ ?_
  rintro _ (rfl | ⟨j, rfl⟩)
  · exact h.le_dim 0
  · exact h.le_dim j.succ

/-- A part of the channels. -/
lemma comp (h : Channels A U x) {q : ℕ} {e : Fin q → Fin r} (he : Function.Injective e) :
    Channels A (fun m => (U m).submatrix id e) (fun i => x (e i)) := by
  have hd : ∀ (m : Fin (N.L + 1)) (s : Fin r → ℝ), ((U m) * Matrix.diagonal s).submatrix id e =
      (U m).submatrix id e * Matrix.diagonal fun i => s (e i) := by
    intro m s; ext i k; simp
  refine ⟨fun m => ?_, fun i j => h.nonneg _ j, fun j => ?_, fun j => ?_⟩
  · have := congrArg (fun X => X.submatrix e e) (h.orth m)
    simp only [Matrix.submatrix_one e he] at this
    rw [← this]
    ext i k; simp [Matrix.mul_apply]
  · refine Eq.trans ?_ (hd _ fun i => √(x i j))
    rw [← h.out]; ext i k; simp [Matrix.mul_apply]
  · refine Eq.trans ?_ (hd _ fun i => √(x i j))
    rw [← h.back]; ext i k; simp [Matrix.mul_apply]

end Channels

/-- The tuple with given channels and nothing else. -/
noncomputable def channelTuple {r : ℕ} (U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ)
    (x : Fin r → Fin N.L → ℝ) : HiddenTuple N :=
  fun j => U j.succ * (Matrix.diagonal fun i => √(x i j)) * (U j.castSucc)ᵀ

lemma channels_channelTuple {r : ℕ} {U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ}
    {x : Fin r → Fin N.L → ℝ} (hU : ∀ m, (U m)ᵀ * U m = 1) (hx : ∀ i j, 0 ≤ x i j) :
    Channels (channelTuple U x) U x := by
  refine ⟨hU, hx, fun j => ?_, fun j => ?_⟩
  · rw [channelTuple, Matrix.mul_assoc, hU, Matrix.mul_one]
  · rw [channelTuple, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]

end ExactDropoutLossBarriersBetweenArbitraryDeep
