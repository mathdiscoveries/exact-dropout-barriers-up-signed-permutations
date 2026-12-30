/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Stuck
public import ExactDropoutLossBarriersBetweenArbitraryDeep.Moves
public import ExactDropoutLossBarriersBetweenArbitraryDeep.Edge

/-!
# Tuples with unit rows that no path improves are uniform

If `r ≥ 1` channels with positive values make up the whole gain of such a tuple, then each of them has the
value `n_j / r` in every layer `j`. As in Section 5 of the written proof, any other
list can be improved: by moving a remainder into a channel, by a transfer between two channels, by
splitting two equal small channels, or along the curve of allocations.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set
open scoped Matrix

variable {N : Network}

lemma le_dim_of_le_maxRank {r : ℕ} (h : r ≤ maxRank N) (m : Fin (N.L + 1)) : r ≤ N.dim m := by
  refine h.trans (Nat.sInf_le ?_)
  induction m using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j => exact Or.inr ⟨j, rfl⟩

/-- Tuples with `r` equal channels exist. -/
lemma exists_uniform_tuple {r : ℕ} (hr : 1 ≤ r) (hrD : r ≤ maxRank N) :
    ∃ U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ, (∀ m, (U m)ᵀ * U m = 1) ∧
      ∀ j : Fin N.L, ∀ i, ((N.n j : ℝ) / r) * ∑ k, U j.succ i k ^ 2 = 1 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have key : ∀ {n : ℕ} (hn : r ≤ n), ∃ U : Matrix (Fin n) (Fin r) ℝ, Uᵀ * U = 1 ∧
      ∀ i, ((n : ℝ) / r) * ∑ k, U i k ^ 2 = 1 := by
    intro n hn
    let l : Fin n → ℝ := fun k => if k.val < r then (n : ℝ) / r else 0
    have hcast : ∀ f : Fin n → ℝ, ∑ k, f k * l k = ((n : ℝ) / r) * ∑ k, f (Fin.castLE hn k) := by
      intro f
      simp only [l, mul_ite, mul_zero]
      rw [← Finset.sum_filter, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun k _ => Fin.castLE hn k) (fun k _ => ?_) (fun _ _ _ _ h => Fin.castLE_injective hn h)
        (fun k hk => ?_) fun k _ => mul_comm _ _
      · simp
      · exact ⟨⟨k, (Finset.mem_filter.1 hk).2⟩, Finset.mem_univ _, rfl⟩
    have hsum : ∑ k, l k = n := by
      have := hcast fun _ => 1
      simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
      rw [this]; field_simp
    obtain ⟨Q, hQ1, hQ2⟩ := exists_unitDiag hsum
    refine ⟨Q.submatrix id (Fin.castLE hn), ?_, fun i => ?_⟩
    · have := congrArg (fun X => X.submatrix (Fin.castLE hn) (Fin.castLE hn)) (mul_eq_one_comm.1 hQ1)
      simp only [Matrix.submatrix_one _ (Fin.castLE_injective hn)] at this
      rw [← this]; ext i k; simp [Matrix.mul_apply]
    · rw [← hQ2 i, hcast]; rfl
  choose U hU1 hU2 using fun m : Fin (N.L + 1) => key (le_dim_of_le_maxRank hrD m)
  exact ⟨U, hU1, fun j i => hU2 j.succ i⟩

/-- The list `n / r` of a uniform tuple. -/
noncomputable def uniformRow (N : Network) (r : ℕ) (j : Fin N.L) : ℝ := (N.n j : ℝ) / r

lemma uniformRow_pos {r : ℕ} (hr : 1 ≤ r) (j : Fin N.L) : 0 < uniformRow N r j :=
  div_pos (width_pos N j) (by exact_mod_cast hr)

lemma channelTuple_unit {r : ℕ} {U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ}
    (hU : ∀ m, (U m)ᵀ * U m = 1) (h : ∀ j : Fin N.L, ∀ i, ((N.n j : ℝ) / r) * ∑ k, U j.succ i k ^ 2 = 1) :
    UnitRowTuple N (channelTuple U fun _ => uniformRow N r) := by
  intro j i
  have h1 : channelTuple U (fun _ => uniformRow N r) j * (channelTuple U (fun _ => uniformRow N r) j)ᵀ =
      U j.succ * (Matrix.diagonal fun _ => (N.n j : ℝ) / r) * (U j.succ)ᵀ := by
    rw [channelTuple, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc _ (U j.castSucc), hU, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc (U j.succ), Matrix.diagonal_mul_diagonal]
    congr 3; funext k
    exact Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have h2 := congrFun (congrFun h1 i) i
  rw [Matrix.mul_apply] at h2
  simp only [Matrix.transpose_apply, ← sq] at h2
  rw [h2, Matrix.mul_apply, ← h j i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring

/-! ### Moves of the channels alone -/

/-- The spectra of the channels move along a list, and the remainder stays. -/
theorem exists_channel_move {A : HiddenTuple N} (hA : UnitRowTuple N A) {r : ℕ}
    {U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ} {x : Fin r → Fin N.L → ℝ}
    (hc : Channels A U x) (hx : ∀ i j, 0 < x i j) {β : Fin r → Fin N.L → ℝ} (hβ : ∀ j, ∑ i, β i j = 0)
    {t : Fin N.L → ℝ → ℝ} (ht : ∀ j, ContinuousOn (t j) (Icc 0 1)) (hm : ∀ j, MonotoneOn (t j) (Icc 0 1))
    (h0 : ∀ j, t j 0 = 0) (hn : ∀ z ∈ Icc (0 : ℝ) 1, ∀ i j, 0 ≤ x i j + t j z * β i j) :
    ∃ A', (UnitRowTuple N A' ∧ ∃ U', Channels A' U' (fun i j => x i j + t j 1 * β i j)) ∧
      JoinedIn {B | UnitRowTuple N B ∧ ∃ z ∈ Icc (0 : ℝ) 1, ∃ U', Channels B U' (fun i j => x i j + t j z * β i j)}
        A A' := by
  classical
  let κ : ∀ j : Fin N.L, Fin r → Fin (N.dim j.succ) := fun j => Fin.castLE (hc.le_dim j.succ)
  have hκ : ∀ j, Function.Injective (κ j) := fun j => Fin.castLE_injective _
  obtain ⟨Q, l, hE, hl⟩ := hc.exists_eigenBases κ hκ
  let β' : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ := fun j k => ∑ i, if κ j i = k then β i j else 0
  have hβ1 : ∀ j i, β' j (κ j i) = β i j := by
    intro j i
    simp only [β', (hκ j).eq_iff]
    rw [Finset.sum_ite_eq' Finset.univ i fun i => β i j]; simp
  have hβ2 : ∀ j k, (∀ i, κ j i ≠ k) → β' j k = 0 := fun j k h =>
    Finset.sum_eq_zero fun i _ => ite_eq_right (h i)
  have hβ3 : ∀ j, ∑ k, β' j k = 0 := by
    intro j
    simp only [β']
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hβ j)
    rw [Finset.sum_ite_eq]; simp
  have hnn : ∀ z ∈ Icc (0 : ℝ) 1, ∀ j k, 0 ≤ l j k + t j z * β' j k := by
    intro z hz j k
    by_cases hk : ∃ i, κ j i = k
    · obtain ⟨i, rfl⟩ := hk
      simp only [hl, hβ1]; exact hn z hz i j
    · push Not at hk
      simp only [hβ2 j k hk, mul_zero, add_zero]; exact hE.nonneg j k
  have hzz : ∀ z ∈ Icc (0 : ℝ) 1, ∀ j k, l j k = 0 → l j k + t j z * β' j k = 0 := by
    intro z _ j k hk
    have : ∀ i, κ j i ≠ k := by
      rintro i rfl
      rw [hl] at hk
      exact (hx i j).ne' hk
    simp only [hβ2 j k this, mul_zero, add_zero]; exact hk
  obtain ⟨A', hA', hj⟩ := exists_move hE hA hc hl
    (y := fun z j k => l j k + t j z * β' j k)
    (hasLocalSections_of_monotone (fun j => hE.sum_eq hA j) hβ3 ht hm)
    (fun j k => continuousOn_const.add ((ht j).mul continuousOn_const))
    (by funext j k; simp [h0]) hnn hzz
  simp only [hl, hβ1] at hA' hj
  exact ⟨A', hA', hj⟩

/-- An increase of the sum of the gains of the channels improves the tuple. -/
lemma improvable_of_channel_move {A : HiddenTuple N} (hA : UnitRowTuple N A) {r : ℕ}
    {U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ} {x : Fin r → Fin N.L → ℝ}
    (hc : Channels A U x) (hg : tupleGain N A = ∑ i, gain N (x i)) (hx : ∀ i j, 0 < x i j)
    {β : Fin r → Fin N.L → ℝ} (hβ : ∀ j, ∑ i, β i j = 0)
    {t : Fin N.L → ℝ → ℝ} (ht : ∀ j, ContinuousOn (t j) (Icc 0 1)) (hm : ∀ j, MonotoneOn (t j) (Icc 0 1))
    (h0 : ∀ j, t j 0 = 0) (hn : ∀ z ∈ Icc (0 : ℝ) 1, ∀ i j, 0 ≤ x i j + t j z * β i j)
    (hlt : ∀ z ∈ Ioc (0 : ℝ) 1, ∑ i, gain N (x i) < ∑ i, gain N (fun j => x i j + t j z * β i j)) :
    Improvable A := by
  obtain ⟨A', ⟨-, U', hU'⟩, hj⟩ := exists_channel_move hA hc hx hβ ht hm h0 hn
  refine ⟨A', ?_, hj.mono ?_⟩
  · rw [hg]
    exact (hlt 1 ⟨one_pos, le_rfl⟩).trans_le hU'.sum_gain_le
  · rintro B ⟨hB, z, hz, V, hV⟩
    refine ⟨hB, ?_⟩
    rw [hg]
    refine le_trans ?_ hV.sum_gain_le
    rcases hz.1.eq_or_lt with h | h
    · rw [← h]; simp [h0]
    · exact (hlt z ⟨h, hz.2⟩).le

lemma sum_two_lt {r : ℕ} {F G : Fin r → ℝ} {i i' : Fin r} (hi : i ≠ i') (h : ∀ a, a ≠ i → a ≠ i' → F a = G a)
    (hlt : F i + F i' < G i + G i') : ∑ a, F a < ∑ a, G a := by
  classical
  rw [← Finset.add_sum_erase _ F (Finset.mem_univ i), ← Finset.add_sum_erase _ G (Finset.mem_univ i),
    ← Finset.add_sum_erase _ F (Finset.mem_erase.2 ⟨hi.symm, Finset.mem_univ i'⟩),
    ← Finset.add_sum_erase _ G (Finset.mem_erase.2 ⟨hi.symm, Finset.mem_univ i'⟩),
    Finset.sum_congr rfl fun a ha => h a (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
      (Finset.mem_erase.1 ha).1]
  linarith

lemma sum_one_other {r : ℕ} {F : Fin r → ℝ} {i0 : Fin r} {u v : ℝ} (h0 : F i0 = u) (h : ∀ i, i ≠ i0 → F i = v) :
    ∑ i, F i = ((r : ℝ) - 1) * v + u := by
  classical
  rw [← Finset.add_sum_erase _ F (Finset.mem_univ i0), h0,
    Finset.sum_congr rfl fun a ha => h a (Finset.mem_erase.1 ha).1, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact i0.elim0)), Nat.cast_one]
  ring

lemma gain_lt_of_lt {x y : Fin N.L → ℝ} (hx : ∀ j, 0 < x j) (hxy : ∀ j, x j ≤ y j) {j0 : Fin N.L}
    (h : x j0 < y j0) : gain N x < gain N y := by
  have h1 : ∀ j, x j / (x j + N.a j) ≤ y j / (y j + N.a j) := fun j => by
    have h2 := N.a_pos j
    have h3 := hx j
    have h4 := hxy j
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  refine Finset.prod_lt_prod₀ (fun j _ => div_pos (hx j) (add_pos (hx j) (N.a_pos j))) (fun j _ => h1 j)
    ⟨j0, Finset.mem_univ _, ?_⟩
  have h2 := N.a_pos j0
  have h3 := hx j0
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-! ### The moves that exclude other lists -/

section stuck

variable {A : HiddenTuple N} {r : ℕ} {U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ}
  {x : Fin r → Fin N.L → ℝ}

/-- No layer has a remainder. -/
lemma sum_eq_of_not_improvable (hA : UnitRowTuple N A) (h : ¬ Improvable A) (hc : Channels A U x)
    (hg : tupleGain N A = ∑ i, gain N (x i)) (hx : ∀ i j, 0 < x i j) (hr : 0 < r) (j0 : Fin N.L) :
    ∑ i, x i j0 = N.n j0 := by
  classical
  let κ : ∀ j : Fin N.L, Fin r → Fin (N.dim j.succ) := fun j => Fin.castLE (hc.le_dim j.succ)
  have hκ : ∀ j, Function.Injective (κ j) := fun j => Fin.castLE_injective _
  obtain ⟨Q, l, hE, hl⟩ := hc.exists_eigenBases κ hκ
  by_contra hne
  have hex : ∃ k, (∀ i, κ j0 i ≠ k) ∧ l j0 k ≠ 0 := by
    by_contra! h1
    apply hne
    have h2 : ∑ k, l j0 k = ∑ i, x i j0 := by
      have h3 : ∑ k ∈ Finset.univ.image (κ j0), l j0 k = ∑ k, l j0 k := by
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => h1 k fun i hi => hk ?_
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩
      rw [← h3, Finset.sum_image fun a _ b _ hab => hκ j0 hab]
      exact Finset.sum_congr rfl fun i _ => hl i j0
    rw [← h2]; exact hE.sum_eq hA j0
  obtain ⟨k0, hk0, hlk⟩ := hex
  let i0 : Fin r := ⟨0, hr⟩
  have hpos : 0 < l j0 k0 := lt_of_le_of_ne (hE.nonneg j0 k0) (Ne.symm hlk)
  let β : ∀ j : Fin N.L, Fin (N.dim j.succ) → ℝ :=
    Function.update (fun _ _ => 0) j0 (Pi.single (κ j0 i0) (l j0 k0) - Pi.single k0 (l j0 k0))
  have hβ0 : β j0 = Pi.single (κ j0 i0) (l j0 k0) - Pi.single k0 (l j0 k0) := Function.update_self _ _ _
  have hβn : ∀ j, j ≠ j0 → β j = 0 := fun j hj => Function.update_of_ne hj _ _
  have hβκ : ∀ i, β j0 (κ j0 i) = if i = i0 then l j0 k0 else 0 := by
    intro i
    rw [hβ0, Pi.sub_apply, Pi.single_apply, Pi.single_apply, ite_eq_right (hk0 i), sub_zero]
    simp only [(hκ j0).eq_iff]
  have hβk : β j0 k0 = -l j0 k0 := by
    rw [hβ0, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (hk0 i0).symm, zero_sub]
  have hβo : ∀ k, (∀ i, κ j0 i ≠ k) → k ≠ k0 → β j0 k = 0 := by
    intro k hk hkk
    rw [hβ0, Pi.sub_apply, Pi.single_eq_of_ne (hk i0).symm, Pi.single_eq_of_ne hkk, sub_zero]
  -- the values on the channels
  have hval : ∀ z i j, l j (κ j i) + z * β j (κ j i) = x i j + z * (if j = j0 ∧ i = i0 then l j0 k0 else 0) := by
    intro z i j
    rw [hl]
    by_cases hj : j = j0
    · subst hj; rw [hβκ]; simp
    · rw [hβn j hj]; simp [hj]
  have hgain : ∀ z ∈ Ioc (0 : ℝ) 1, ∑ i, gain N (x i) < ∑ i, gain N (fun j => l j (κ j i) + z * β j (κ j i)) := by
    intro z hz
    simp only [hval]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i0, Finset.mem_univ _, ?_⟩
    · by_cases hi : i = i0
      · subst hi
        refine (gain_lt_of_lt (hx _) (fun j => ?_) (j0 := j0) ?_).le
        · split_ifs
          · exact le_add_of_nonneg_right (mul_nonneg hz.1.le hpos.le)
          · simp
        · simp only [and_self, ite_true]; exact lt_add_of_pos_right _ (mul_pos hz.1 hpos)
      · simp [hi]
    · refine gain_lt_of_lt (hx _) (fun j => ?_) (j0 := j0) ?_
      · split_ifs
        · exact le_add_of_nonneg_right (mul_nonneg hz.1.le hpos.le)
        · simp
      · simp only [and_self, ite_true]; exact lt_add_of_pos_right _ (mul_pos hz.1 hpos)
  obtain ⟨A', ⟨-, U', hU'⟩, hj⟩ := exists_move hE hA hc hl (y := fun z j k => l j k + z * β j k)
    (hasLocalSections_of_monotone (t := fun _ z => z) (fun j => hE.sum_eq hA j) (fun j => by
      by_cases hj : j = j0
      · subst hj; rw [hβ0]; simp
      · rw [hβn j hj]; simp) (fun _ => continuousOn_id) fun _ => monotoneOn_id)
    (fun j k => by fun_prop) (by funext j k; simp) (fun z hz j k => by
      by_cases hj : j = j0
      · subst hj
        by_cases hk : ∃ i, κ j i = k
        · obtain ⟨i, rfl⟩ := hk
          rw [hβκ, hl]
          split_ifs
          · exact add_nonneg (hx i j).le (mul_nonneg hz.1 hpos.le)
          · simpa using (hx i j).le
        · push Not at hk
          by_cases hkk : k = k0
          · subst hkk; rw [hβk]; nlinarith [hz.2]
          · rw [hβo k hk hkk]; simpa using hE.nonneg j k
      · rw [hβn j hj]; simpa using hE.nonneg j k) (fun z _ j k hk => by
      by_cases hj : j = j0
      · subst hj
        by_cases hk' : ∃ i, κ j i = k
        · obtain ⟨i, rfl⟩ := hk'
          rw [hl] at hk; exact absurd hk (hx i j).ne'
        · push Not at hk'
          have hkk : k ≠ k0 := by rintro rfl; exact hlk hk
          rw [hβo k hk' hkk, hk]; simp
      · rw [hβn j hj, hk]; simp)
  refine h ⟨A', ?_, hj.mono ?_⟩
  · rw [hg]; exact (hgain 1 ⟨one_pos, le_rfl⟩).trans_le hU'.sum_gain_le
  · rintro B ⟨hB, z, hz, V, hV⟩
    refine ⟨hB, ?_⟩
    rw [hg]
    refine le_trans ?_ hV.sum_gain_le
    rcases hz.1.eq_or_lt with h' | h'
    · rw [← h']; simp [hl]
    · exact (hgain z ⟨h', hz.2⟩).le

/-- The partial derivative of the gain in the direction `j`, at a positive list. -/
noncomputable def partialGain (N : Network) (x : Fin N.L → ℝ) (j : Fin N.L) : ℝ :=
  gain N x * (N.a j / (x j * (x j + N.a j)))

lemma hasDerivAt_partial {y : Fin N.L → ℝ} (hy : ∀ j, 0 < y j) (j0 : Fin N.L) (c : ℝ) :
    HasDerivAt (fun s => gain N fun j => y j + s * (if j = j0 then c else 0)) (c * partialGain N y j0) 0 := by
  have h1 := hasDerivAt_gain (x := fun s j => y j + s * (if j = j0 then c else 0)) (N := N)
    (x' := fun j => if j = j0 then c else 0) (s := 0) (fun j => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if j = j0 then c else 0)).const_add (y j))
    (fun j => by simpa using hy j)
  refine h1.congr_deriv ?_
  simp only [zero_mul, add_zero, mul_ite, mul_zero, ite_self, ite_div, zero_div, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, partialGain]
  ring

/-- All channels have the same partial derivatives. -/
lemma partial_eq_of_not_improvable (hA : UnitRowTuple N A) (h : ¬ Improvable A) (hc : Channels A U x)
    (hg : tupleGain N A = ∑ i, gain N (x i)) (hx : ∀ i j, 0 < x i j) (i i' : Fin r) (j0 : Fin N.L) :
    partialGain N (x i) j0 = partialGain N (x i') j0 := by
  classical
  have key : ∀ i i', i ≠ i' → ¬ partialGain N (x i') j0 < partialGain N (x i) j0 := by
    intro i i' hii hlt
    have h1 := (hasDerivAt_partial (hx i) j0 1).add (hasDerivAt_partial (hx i') j0 (-1))
    obtain ⟨δ, hδ, h2⟩ := exists_increase h1 (by linarith)
    simp only [Pi.add_apply, zero_mul, add_zero] at h2
    let δ' := min δ (x i' j0)
    have hδ' : 0 < δ' := lt_min hδ (hx _ _)
    let β : Fin r → Fin N.L → ℝ := fun a j =>
      if j = j0 then (if a = i then 1 else 0) - (if a = i' then 1 else 0) else 0
    have hβi : ∀ j, β i j = if j = j0 then 1 else 0 := fun j => by simp [β, hii]
    have hβi' : ∀ j, β i' j = if j = j0 then -1 else 0 := fun j => by simp [β, hii.symm]
    have hβo : ∀ a, a ≠ i → a ≠ i' → ∀ j, β a j = 0 := fun a h1 h2 j => by simp [β, h1, h2]
    refine h (improvable_of_channel_move hA hc hg hx (β := β) (t := fun _ z => z * δ') (fun j => ?_)
      (fun _ => by fun_prop) (fun _ a _ b _ hab => mul_le_mul_of_nonneg_right hab hδ'.le) (fun _ => zero_mul _)
      (fun z hz a j => ?_) fun z hz => ?_)
    · by_cases hj : j = j0
      · simp [β, hj, Finset.sum_sub_distrib]
      · simp [β, hj]
    · have hz' : z * δ' ≤ x i' j0 := (mul_le_of_le_one_left hδ'.le hz.2).trans (min_le_right _ _)
      have hz0 : 0 ≤ z * δ' := mul_nonneg hz.1 hδ'.le
      by_cases h1 : a = i
      · subst h1; rw [hβi]; split_ifs
        · linarith [hx a j]
        · linarith [hx a j]
      · by_cases h2 : a = i'
        · subst h2; rw [hβi']; split_ifs with hj
          · subst hj; linarith
          · linarith [hx a j]
        · rw [hβo a h1 h2]; linarith [hx a j]
    · refine sum_two_lt hii (fun a h1 h2 => by simp only [hβo a h1 h2, mul_zero, add_zero]) ?_
      have h3 := h2 (z * δ') ⟨mul_pos hz.1 hδ', (mul_le_of_le_one_left hδ'.le hz.2).trans (min_le_left _ _)⟩
      simpa only [hβi, hβi'] using h3
  by_cases hii : i = i'
  · rw [hii]
  · exact le_antisymm (not_lt.1 (key i i' hii)) (not_lt.1 (key i' i (Ne.symm hii)))

/-- Two equal channels are not both in the region where a split increases the gain. -/
lemma no_split_of_not_improvable (hA : UnitRowTuple N A) (h : ¬ Improvable A) (hc : Channels A U x)
    (hg : tupleGain N A = ∑ i, gain N (x i)) (hx : ∀ i j, 0 < x i j) {i i' : Fin r} (hii : i ≠ i')
    (he : x i = x i') (hs : 1 < slope N (x i)) : False := by
  classical
  obtain ⟨v, δ, hδ, h1⟩ := exists_split_increase (hx i) hs
  let β : Fin r → Fin N.L → ℝ := fun a j => (if a = i then v j else 0) - (if a = i' then v j else 0)
  have hβi : ∀ j, β i j = v j := fun j => by simp [β, hii]
  have hβi' : ∀ j, β i' j = -v j := fun j => by simp [β, hii.symm]
  have hβo : ∀ a, a ≠ i → a ≠ i' → ∀ j, β a j = 0 := fun a h1 h2 j => by simp [β, h1, h2]
  refine h (improvable_of_channel_move hA hc hg hx (β := β) (t := fun _ z => z * δ) (fun j => ?_)
    (fun _ => by fun_prop) (fun _ a _ b _ hab => mul_le_mul_of_nonneg_right hab hδ.le) (fun _ => zero_mul _)
    (fun z hz a j => ?_) fun z hz => ?_)
  · simp [β, Finset.sum_sub_distrib]
  · rcases hz.1.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using (hx a j).le
    have h2 := (h1 (z * δ) ⟨mul_pos h0 hδ, mul_le_of_le_one_left hδ.le hz.2⟩).1 j
    by_cases h3 : a = i
    · subst h3; rw [hβi]; exact h2.1.le
    · by_cases h4 : a = i'
      · subst h4; rw [hβi', ← he]; linarith [h2.2]
      · rw [hβo a h3 h4]; simpa using (hx a j).le
  · refine sum_two_lt hii (fun a h1 h2 => by simp only [hβo a h1 h2, mul_zero, add_zero]) ?_
    have h3 := (h1 (z * δ) ⟨mul_pos hz.1 hδ, mul_le_of_le_one_left hδ.le hz.2⟩).2
    simp only [hβi, hβi', ← he, mul_neg, ← sub_eq_add_neg]
    linarith

lemma eq_of_gain_eq {p : Fin N.L → ℝ} (h : ∀ i j, partialGain N (x i) j = p j) (hx : ∀ i j, 0 < x i j) :
    (∀ j, Fin r → 0 < N.a j / p j) ∧ (∀ i j, x i j * (x i j + N.a j) = gain N (x i) * (N.a j / p j)) := by
  have hp : ∀ j, Fin r → 0 < p j := fun j i => by
    rw [← h i j]
    exact mul_pos (gain_pos N (hx i)) (div_pos (N.a_pos j) (mul_pos (hx i j) (add_pos (hx i j) (N.a_pos j))))
  refine ⟨fun j i => div_pos (N.a_pos j) (hp j i), fun i j => ?_⟩
  rw [← h i j, partialGain]
  have h1 := gain_pos N (hx i)
  have h2 := N.a_pos j
  have h3 := hx i j
  field_simp

/-- **The uniform list.** If positive channels make up the whole gain of a tuple with unit rows that no path
improves, then all of them are equal to `n / r`. -/
theorem uniform_of_not_improvable (hA : UnitRowTuple N A) (h : ¬ Improvable A) (hc : Channels A U x)
    (hg : tupleGain N A = ∑ i, gain N (x i)) (hx : ∀ i j, 0 < x i j) (hr : 0 < r) (i : Fin r) :
    x i = uniformRow N r := by
  have hsum := sum_eq_of_not_improvable hA h hc hg hx hr
  let p := partialGain N (x ⟨0, hr⟩)
  obtain ⟨hβ', hst⟩ := eq_of_gain_eq (x := x) (p := p)
    (fun i j => partial_eq_of_not_improvable hA h hc hg hx i ⟨0, hr⟩ j) hx
  have hβ : ∀ j, 0 < N.a j / p j := fun j => hβ' j ⟨0, hr⟩
  have heq : ∀ i i', gain N (x i) = gain N (x i') → x i = x i' := by
    intro i i' hii
    rw [← curve_eq_of_stationary (hx i) (hst i), ← curve_eq_of_stationary (hx i') (hst i'), hii]
  by_cases hall : ∀ i i', gain N (x i) = gain N (x i')
  · funext j
    have h1 := hsum j
    rw [Finset.sum_congr rfl fun a _ => congrFun (heq a i (hall a i)) j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    rw [uniformRow, ← h1]
    have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  exfalso
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_min fun i => gain N (x i)
  obtain ⟨i1, hi1⟩ := Finite.exists_max fun i => gain N (x i)
  have hlt : gain N (x i0) < gain N (x i1) := by
    by_contra! hle
    exact hall fun a b => le_antisymm ((hi1 a).trans (hle.trans (hi0 b))) ((hi1 b).trans (hle.trans (hi0 a)))
  have h01 : i0 ≠ i1 := by rintro rfl; exact lt_irrefl _ hlt
  have hs := slope_of_two hβ (hx i0) (hx i1) (hst i0) (hst i1) hlt
  have hother : ∀ a, a ≠ i0 → x a = x i1 := by
    intro a ha
    by_contra hne
    have h1 : gain N (x a) < gain N (x i1) := lt_of_le_of_ne (hi1 a) fun he => hne (heq _ _ he)
    have h2 := slope_of_two hβ (hx a) (hx i1) (hst a) (hst i1) h1
    rcases (hi0 a).eq_or_lt with h3 | h3
    · exact no_split_of_not_improvable hA h hc hg hx ha (heq _ _ h3.symm) h2.1
    · exact lt_asymm h2.1 (slope_of_two hβ (hx i0) (hx a) (hst i0) (hst a) h3).2
  -- one small channel: the curve of allocations
  have hr2 : 2 ≤ r := by
    have h1 := i0.2
    have h2 := i1.2
    have h3 : i0.val ≠ i1.val := fun h => h01 (Fin.ext h)
    omega
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith [one_le_sub_one hr2]
  have hsum' : ∀ j, ((r : ℝ) - 1) * x i1 j + x i0 j = N.n j := fun j => by
    rw [← hsum j]
    exact (sum_one_other (F := fun i => x i j) rfl fun a ha => congrFun (hother a ha) j).symm
  have hb0 := gain_pos N (hx i1)
  let z := gain N (x i0) / gain N (x i1)
  have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (gain_pos N (hx i0)) hb0, (div_lt_one hb0).2 hlt⟩
  have hzz : gain N (x i0) = z * gain N (x i1) := (div_mul_cancel₀ _ hb0.ne').symm
  have hcoord : ∀ j, x i0 j < x i1 j := by
    intro j
    rw [← curve_eq_of_stationary (hx i0) (hst i0), ← curve_eq_of_stationary (hx i1) (hst i1)]
    exact curve_lt hβ (gain_pos N (hx i0)).le hlt j
  have hal : allocation N r z = (x i1, x i0) := by
    refine ((barrier_heights N r hr2 hc.rank_le).1 z ⟨hz.1.le, hz.2.le⟩ (x i1) (x i0)).1 fun j => ?_
    refine ⟨(hx i0 j).le, (hcoord j).le, hsum' j, ?_⟩
    rw [hst i0 j, hst i1 j, hzz, mul_assoc]
  have hsub : ∀ s ∈ Icc (0 : ℝ) 1, z + s * (1 - z) ∈ Icc (0 : ℝ) 1 := fun s hs' =>
    ⟨add_nonneg hz.1.le (mul_nonneg hs'.1 (sub_nonneg.2 hz.2.le)), by nlinarith [hs'.2, hz.2]⟩
  classical
  let β : Fin r → Fin N.L → ℝ := fun a _ => if a = i0 then 1 else -((r : ℝ) - 1)⁻¹
  let t : Fin N.L → ℝ → ℝ := fun j s => (allocation N r (z + s * (1 - z))).2 j - x i0 j
  have hv0 : ∀ s j, x i0 j + t j s * β i0 j = (allocation N r (z + s * (1 - z))).2 j := fun s j => by
    simp [β, t]
  have hv1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a, a ≠ i0 → ∀ j,
      x a j + t j s * β a j = (allocation N r (z + s * (1 - z))).1 j := by
    intro s hs' a ha j
    rw [allocation_fst hr2 (hsub s hs'), hother a ha, ← hsum' j]
    simp only [β, t, ha, ite_false]
    field_simp
    ring
  refine h (improvable_of_channel_move hA hc hg hx (β := β) (t := t) (fun j => ?_) (fun j => ?_)
    (fun j a ha b hb hab => ?_) (fun j => ?_) (fun s hs' a j => ?_) fun s hs' => ?_)
  · rw [sum_one_other (F := fun i => β i j) (i0 := i0) (u := 1) (v := -((r : ℝ) - 1)⁻¹) (by simp [β])
      fun a ha => by simp [β, ha]]
    field_simp
    ring
  · refine ContinuousOn.sub ?_ continuousOn_const
    exact (continuousOn_allocation_snd hr2 j).comp (by fun_prop) hsub
  · refine sub_le_sub_right ((strictMonoOn_allocation_snd hr2 j).monotoneOn (hsub a ha) (hsub b hb) ?_) _
    have := mul_le_mul_of_nonneg_right hab (sub_nonneg.2 hz.2.le)
    linarith
  · simp only [t, zero_mul, add_zero, hal, sub_self]
  · by_cases ha : a = i0
    · subst ha
      rw [hv0]
      exact (allocation_snd_pos hr2 ⟨by nlinarith [hz.1, hz.2, hs'.1], (hsub s hs').2⟩ j).le
    · rw [hv1 s hs' a ha]
      exact (allocation_fst_pos hr2 (hsub s hs') j).le
  · have hs'' : s ∈ Icc (0 : ℝ) 1 := ⟨hs'.1.le, hs'.2⟩
    have h1 := edgeGain_lt_of_stationary hr2 hz (by rw [hal]; exact hzz) (hsub s hs'')
      (by have := mul_pos hs'.1 (sub_pos.2 hz.2); linarith)
    rw [edgeGain, edgeGain, hal] at h1
    rw [sum_one_other (F := fun i => gain N (x i)) (i0 := i0) rfl fun a ha => by rw [hother a ha],
      sum_one_other (F := fun i => gain N fun j => x i j + t j s * β i j) (i0 := i0)
        (by simp only [hv0]; rfl) fun a ha => by simp only [hv1 s hs'' a ha]; rfl]
    exact h1

end stuck

/-- **The reduction to uniform tuples.** Every tuple with unit rows is joined, without a loss of gain, to a
tuple with equal channels. -/
theorem exists_uniform {A : HiddenTuple N} (hA : UnitRowTuple N A) :
    ∃ (r : ℕ) (B : HiddenTuple N) (U : ∀ m : Fin (N.L + 1), Matrix (Fin (N.dim m)) (Fin r) ℝ), 1 ≤ r ∧
      r ≤ maxRank N ∧ UnitRowTuple N B ∧ Channels B U (fun _ => uniformRow N r) ∧
      JoinedIn (GainAbove N (tupleGain N A)) A B := by
  obtain ⟨B, hB, hj⟩ := exists_not_improvable hA
  have hBu : UnitRowTuple N B := hj.target_mem.1
  obtain ⟨r, U, x, hc, hx, hg⟩ := exists_channels hBu hB
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      exfalso
      have hD : 1 ≤ maxRank N := by
        refine le_csInf ⟨_, Set.mem_insert _ _⟩ ?_
        rintro _ (rfl | ⟨j, rfl⟩)
        · exact le_trans one_le_two N.two_le_d
        · exact le_trans one_le_two (N.two_le_n j)
      obtain ⟨V, hV1, hV2⟩ := exists_uniform_tuple (N := N) le_rfl hD
      have h1 := (channels_channelTuple hV1 fun _ j => (uniformRow_pos (N := N) le_rfl j).le).sum_gain_le
      refine hB (improvable_of_gain_zero hBu (by simpa using hg) (channelTuple_unit hV1 hV2) (lt_of_lt_of_le ?_ h1))
      simpa using gain_pos N (uniformRow_pos (N := N) le_rfl)
    · exact h0
  have he : x = fun _ => uniformRow N r := funext fun i => uniform_of_not_improvable hBu hB hc hg hx hr i
  subst he
  exact ⟨r, B, U, hr, hc.rank_le, hBu, hc, hj⟩

end ExactDropoutLossBarriersBetweenArbitraryDeep
