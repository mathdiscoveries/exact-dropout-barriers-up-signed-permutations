/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Tests

/-!
# The tests along paths

Below the level `H_k` the test at `k` does not change along a path, even if the path leaves the live
tuples. The written proof replaces the path by a polygon of live tuples. Here every point with loss below
`H_k` has a neighborhood in which all live tuples have the same test, since two of them are joined by two
segments through a generic third point. The file proves `test_independent_of_repair`.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set Filter Topology
open scoped Matrix

universe u

variable {N : Network} {k : ℕ}

/-! ### Continuity on the live tuples -/

lemma continuousAt_rowNorm {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) :
    ContinuousAt (fun Z : Matrix (Fin m) (Fin n) ℝ => rowNorm Z) Z := by
  refine continuousAt_pi.2 fun i => (Real.continuous_sqrt.comp ?_).continuousAt
  exact continuous_finsetSum _ fun k _ => (continuous_id.matrix_elem i k).pow 2

lemma continuousAt_unitRows {m n : ℕ} {Z : Matrix (Fin m) (Fin n) ℝ} (h : ∀ i, Z i ≠ 0) :
    ContinuousAt (fun Z : Matrix (Fin m) (Fin n) ℝ => unitRows Z) Z := by
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun k => ?_
  exact (continuous_id.matrix_elem i k).continuousAt.div
    ((continuous_apply i).continuousAt.comp (continuousAt_rowNorm Z)) (rowNorm_pos (h i)).ne'

lemma continuousAt_covarianceRoot {W : Weights N} (hW : IsLive N W) (m : Fin (N.L + 1)) :
    ContinuousAt (fun W => covarianceRoot N W m) W := by
  induction m using Fin.induction with
  | zero => exact continuousAt_const
  | succ j ih =>
    have h1 : ContinuousAt (fun W : Weights N => W.1 j * covarianceRoot N W j.castSucc) W := by
      have h2 : ContinuousAt (fun W : Weights N => W.1 j) W :=
        ((continuous_apply j).comp continuous_fst).continuousAt
      exact (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (h2.prodMk ih)
    have hne : ∀ i, (W.1 j * covarianceRoot N W j.castSucc) i ≠ 0 := fun i =>
      mul_row_ne_zero (isUnit_covarianceRoot_det hW _) (hW j i)
    have h3 : ContinuousAt (fun W : Weights N =>
        (Matrix.diagonal (rowNorm (W.1 j * covarianceRoot N W j.castSucc)) :
          Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ)) W :=
      (Continuous.matrix_diagonal continuous_id).continuousAt.comp
        (ContinuousAt.comp (f := fun W : Weights N => W.1 j * covarianceRoot N W j.castSucc)
          (continuousAt_rowNorm _) h1)
    have h4 : ContinuousAt (fun W : Weights N =>
        gramRoot (N.a j) (unitRows (W.1 j * covarianceRoot N W j.castSucc))) W :=
      (continuous_gramRoot (N.a_pos j)).continuousAt.comp
        (ContinuousAt.comp (f := fun W : Weights N => W.1 j * covarianceRoot N W j.castSucc)
          (continuousAt_unitRows hne) h1)
    exact (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (h3.prodMk h4)

lemma continuousAt_testMargin {W : Weights N} (hW : IsLive N W) : ContinuousAt (testMargin N k) W := by
  refine ContinuousAt.sub ?_ continuousAt_const
  refine tendsto_finsetSum _ fun j _ => ContinuousAt.mul continuousAt_const ?_
  have h1 : ContinuousAt (fun W : Weights N => W.1 j * covarianceRoot N W j.castSucc) W := by
    have h2 : ContinuousAt (fun W : Weights N => W.1 j) W :=
      ((continuous_apply j).comp continuous_fst).continuousAt
    exact (continuous_fst.matrix_mul continuous_snd).continuousAt.comp
      (h2.prodMk (continuousAt_covarianceRoot hW _))
  have hne : ∀ i, (W.1 j * covarianceRoot N W j.castSucc) i ≠ 0 := fun i =>
    mul_row_ne_zero (isUnit_covarianceRoot_det hW _) (hW j i)
  have h3 : ContinuousAt (fun W : Weights N => normalizedWeight N W j) W :=
    ContinuousAt.comp (f := fun W : Weights N => W.1 j * covarianceRoot N W j.castSucc)
      (continuousAt_unitRows hne) h1
  exact (continuous_squaredSingular (k - 1)).continuousAt.comp h3

/-! ### Generic points -/

lemma exists_notMem_span {n : ℕ} (hn : 2 ≤ n) (a b : Fin n → ℝ) :
    ∃ e : Fin n → ℝ, e ∉ Submodule.span ℝ {a} ∧ e ∉ Submodule.span ℝ {b} := by
  have h : ∀ a : Fin n → ℝ, ∃ e : Fin n → ℝ, e ∉ Submodule.span ℝ {a} := by
    intro a
    by_contra! h
    have h1 : Submodule.span ℝ {a} = ⊤ := Submodule.eq_top_iff'.2 h
    have h2 := finrank_span_le_card (R := ℝ) ({a} : Set (Fin n → ℝ))
    rw [h1, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Set.toFinset_singleton,
      Finset.card_singleton] at h2
    omega
  obtain ⟨u, hu⟩ := h a
  obtain ⟨v, hv⟩ := h b
  by_cases h1 : u ∈ Submodule.span ℝ {b}
  · by_cases h2 : v ∈ Submodule.span ℝ {a}
    · refine ⟨u + v, fun h3 => hu ?_, fun h3 => hv ?_⟩
      · simpa using Submodule.sub_mem _ h3 h2
      · simpa using Submodule.sub_mem _ h3 h1
    · exact ⟨v, h2, hv⟩
  · exact ⟨u, hu, h1⟩

lemma finite_bad {n : ℕ} {a w e : Fin n → ℝ} (he : e ∉ Submodule.span ℝ {a}) :
    {s : ℝ | w + s • e ∈ Submodule.span ℝ {a}}.Finite := by
  refine Set.Subsingleton.finite fun s hs s' hs' => ?_
  by_contra hne
  have h1 := Submodule.sub_mem (Submodule.span ℝ {a}) (show w + s • e ∈ Submodule.span ℝ {a} from hs)
    (show w + s' • e ∈ Submodule.span ℝ {a} from hs')
  rw [add_sub_add_left_eq_sub, ← sub_smul] at h1
  have h2 := Submodule.smul_mem _ (s - s')⁻¹ h1
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at h2
  exact he h2

/-- Near every tuple there is one whose rows avoid the lines through the rows of `X` and `Y`. -/
lemma frequently_generic (W X Y : Weights N) : ∃ᶠ M in 𝓝 W, ∀ j i,
    M.1 j i ∉ Submodule.span ℝ {X.1 j i} ∧ M.1 j i ∉ Submodule.span ℝ {Y.1 j i} := by
  have hd : ∀ m : Fin (N.L + 1), 2 ≤ N.dim m := by
    intro m
    induction m using Fin.cases with
    | zero => exact N.two_le_d
    | succ j => exact N.two_le_n j
  choose e he1 he2 using fun (j : Fin N.L) (i : Fin (N.dim j.succ)) =>
    exists_notMem_span (hd j.castSucc) (X.1 j i) (Y.1 j i)
  let E : Weights N := (fun j i => e j i, 0)
  let bad : Set ℝ := ⋃ j, ⋃ i, {s : ℝ | W.1 j i + s • e j i ∈ Submodule.span ℝ {X.1 j i}} ∪
    {s : ℝ | W.1 j i + s • e j i ∈ Submodule.span ℝ {Y.1 j i}}
  have hbad : bad.Finite := Set.finite_iUnion fun j => Set.finite_iUnion fun i =>
    (finite_bad (he1 j i)).union (finite_bad (he2 j i))
  have h1 : ∃ᶠ s in 𝓝 (0 : ℝ), s ∉ bad := by
    have h2 : Dense badᶜ := hbad.countable.dense_compl ℝ
    exact mem_closure_iff_frequently.1 (h2 0)
  have h2 : Tendsto (fun s : ℝ => W + s • E) (𝓝 0) (𝓝 W) := by
    have : Continuous fun s : ℝ => W + s • E := by fun_prop
    have h3 := this.tendsto 0
    rwa [zero_smul, add_zero] at h3
  refine h2.frequently (h1.mono fun s hs j i => ?_)
  constructor
  · intro h3
    exact hs (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨i, Or.inl h3⟩⟩)
  · intro h3
    exact hs (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨i, Or.inr h3⟩⟩)

lemma frequently_isLive (W : Weights N) : ∃ᶠ M in 𝓝 W, IsLive N M :=
  (frequently_generic W 0 0).mono fun M hM j i h0 => (hM j i).1 (by rw [h0]; exact Submodule.zero_mem _)

/-- A segment to a generic point consists of live tuples. -/
lemma isLive_segment {X M : Weights N} (hX : IsLive N X) (hM : ∀ j i, M.1 j i ∉ Submodule.span ℝ {X.1 j i})
    {t : ℝ} : IsLive N (X + t • (M - X)) := by
  intro j i h0
  have h1 : X.1 j i + t • (M.1 j i - X.1 j i) = 0 := h0
  by_cases ht : t = 0
  · rw [ht, zero_smul, add_zero] at h1; exact hX j i h1
  · refine hM j i (Submodule.mem_span_singleton.2 ⟨1 - t⁻¹, ?_⟩)
    have h2 : t⁻¹ • (X.1 j i + t • (M.1 j i - X.1 j i)) = 0 := by rw [h1, smul_zero]
    rw [smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul] at h2
    have h3 : M.1 j i = X.1 j i - t⁻¹ • X.1 j i := by
      have := eq_neg_of_add_eq_zero_right h2
      rw [sub_eq_iff_eq_add] at this
      rw [this]; abel
    rw [h3, sub_smul, one_smul]

section loss

variable {Ω : Type u} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ}

/-- The test does not change along a segment of live tuples below `H_k`. -/
lemma testBit_segment (hξ : IsMaskFamily N μ ξ) (hk : 2 ≤ k) (hkD : k ≤ maxRank N) (hB : strictness N k < 1)
    {X M : Weights N} (h1 : ∀ t ∈ Icc (0 : ℝ) 1, IsLive N (X + t • (M - X)))
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, loss N μ ξ (X + t • (M - X)) < barrier N k) :
    TestBit N k X ↔ TestBit N k M := by
  let g : ℝ → ℝ := fun t => testMargin N k (X + t • (M - X))
  have hg : ContinuousOn g (Icc 0 1) := fun t ht =>
    (ContinuousAt.comp (f := fun t : ℝ => X + t • (M - X)) (continuousAt_testMargin (h1 t ht))
      (by fun_prop)).continuousWithinAt
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0 := fun t ht => testMargin_ne_zero hξ hk hkD hB (h1 t ht) (h2 t ht)
  have h0 : g 0 = testMargin N k X := by simp [g]
  have h3 : g 1 = testMargin N k M := by simp [g]
  rw [testBit_iff, testBit_iff, ← h0, ← h3]
  have hc := isPreconnected_Icc.image g hg
  have m0 : g 0 ∈ g '' Icc 0 1 := mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
  have m1 : g 1 ∈ g '' Icc 0 1 := mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
  have key : ∀ {a b : ℝ}, a ∈ g '' Icc 0 1 → b ∈ g '' Icc 0 1 → 0 < a → 0 < b := by
    intro a b ha hb hpa
    by_contra! hb0
    obtain ⟨t, ht, h4⟩ := hc.Icc_subset hb ha ⟨hb0, hpa.le⟩
    exact hne t ht h4
  exact ⟨key m0 m1, key m1 m0⟩

/-- Near every tuple below `H_k` all live tuples have the same test. -/
lemma exists_eventually_testBit (hξ : IsMaskFamily N μ ξ) (hk : 2 ≤ k) (hkD : k ≤ maxRank N)
    (hB : strictness N k < 1) {W : Weights N} (hW : loss N μ ξ W < barrier N k) :
    ∃ p : Prop, ∀ᶠ X in 𝓝 W, IsLive N X → (TestBit N k X ↔ p) := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ p : (Weights N × Weights N) × ℝ in 𝓝 ((W, W), t),
      loss N μ ξ (p.1.1 + p.2 • (p.1.2 - p.1.1)) < barrier N k := by
    intro t _
    have hc : Continuous fun p : (Weights N × Weights N) × ℝ => loss N μ ξ (p.1.1 + p.2 • (p.1.2 - p.1.1)) :=
      (continuous_loss hξ).comp (by fun_prop)
    refine hc.continuousAt.eventually_lt_const ?_
    simpa using hW
  have h2 := isCompact_Icc.eventually_forall_of_forall_eventually (P := fun (q : Weights N × Weights N) t =>
    loss N μ ξ (q.1 + t • (q.2 - q.1)) < barrier N k) h1
  rw [nhds_prod_eq] at h2
  obtain ⟨O, hO, h3⟩ := (eventually_prod_self_iff (r := fun x y : Weights N => ∀ t ∈ Icc (0 : ℝ) 1,
    loss N μ ξ (x + t • (y - x)) < barrier N k)).1 h2
  obtain ⟨X0, hX0, hX0O⟩ := ((frequently_isLive W).and_eventually hO).exists
  refine ⟨TestBit N k X0, ?_⟩
  filter_upwards [hO] with X hXO hX
  obtain ⟨M, hM, hMO⟩ := ((frequently_generic W X X0).and_eventually hO).exists
  have h4 := testBit_segment hξ hk hkD hB (fun t _ => isLive_segment hX (fun j i => (hM j i).1) (t := t))
    (h3 X hXO M hMO)
  have h5 := testBit_segment hξ hk hkD hB (fun t _ => isLive_segment hX0 (fun j i => (hM j i).2) (t := t))
    (h3 X0 hX0O M hMO)
  exact h4.trans h5.symm

/-- **The test along a path.** Two live tuples that are joined below `H_k` have the same test at `k`. -/
theorem testBit_iff_of_joinedIn (hξ : IsMaskFamily N μ ξ) (hk : 2 ≤ k) (hkD : k ≤ maxRank N)
    (hB : strictness N k < 1) {V V' : Weights N} (hV : IsLive N V) (hV' : IsLive N V')
    (hj : JoinedIn {X | loss N μ ξ X < barrier N k} V V') : TestBit N k V ↔ TestBit N k V' := by
  obtain ⟨γ, hγ⟩ := hj
  let G : Prop → Set (Weights N) := fun p => {W | ∀ᶠ X in 𝓝 W, IsLive N X → (TestBit N k X ↔ p)}
  have hG : ∀ p, IsOpen (G p) := fun p => isOpen_setOfPred_eventually_nhds
  have hdisj : ∀ W, W ∈ G True → W ∈ G False → False := by
    intro W h1 h2
    obtain ⟨X, hX, h3, h4⟩ := ((frequently_isLive W).and_eventually (h1.and h2)).exists
    exact (h4 hX).1 ((h3 hX).2 trivial)
  have hcov : range γ ⊆ G True ∪ G False := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨p, hp⟩ := exists_eventually_testBit hξ hk hkD hB (hγ s)
    by_cases h : p
    · exact Or.inl (hp.mono fun X hX hl => by rw [hX hl]; exact iff_true_intro h)
    · exact Or.inr (hp.mono fun X hX hl => by rw [hX hl]; exact iff_false_intro h)
  have hconn : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have m0 : V ∈ range γ := ⟨0, γ.source⟩
  have m1 : V' ∈ range γ := ⟨1, γ.target⟩
  have key : range γ ⊆ G True ∨ range γ ⊆ G False := by
    refine hconn.subset_or_subset (hG _) (hG _) ?_ hcov
    exact Set.disjoint_left.2 fun W h1 h2 => hdisj W h1 h2
  rcases key with h | h
  · rw [((h m0).self_of_nhds hV), ((h m1).self_of_nhds hV')]
  · rw [((h m0).self_of_nhds hV), ((h m1).self_of_nhds hV')]

end loss

/-- **The tests below a strict barrier.** See `Challenge.lean`. -/
theorem test_independent_of_repair (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (hξ : IsMaskFamily N μ ξ) (k : ℕ) (hk : 2 ≤ k)
    (hkD : k ≤ maxRank N) (hB : strictness N k < 1) (W V V' : Weights N)
    (hW : loss N μ ξ W < barrier N k) (hV : IsRepair N W V) (hV' : IsRepair N W V') :
    ∑ j, price N k j * spectralVector N k V j ≠ ∑ j, price N k j * criticalPoint N k j ∧
    (TestBit N k V ↔ TestBit N k V') := by
  have h1 := hV.joinedIn (μ := μ) (ξ := ξ)
  have h2 := hV'.joinedIn (μ := μ) (ξ := ξ)
  have hl : loss N μ ξ V < barrier N k := by rw [show loss N μ ξ V = loss N μ ξ W from h1.target_mem]; exact hW
  refine ⟨sub_ne_zero.1 (testMargin_ne_zero hξ hk hkD hB hV.isLive hl), ?_⟩
  refine testBit_iff_of_joinedIn hξ hk hkD hB hV.isLive hV'.isLive ((h1.symm.trans h2).mono fun X hX => ?_)
  rw [mem_ofPred_eq] at hX ⊢
  rw [hX]; exact hW

end ExactDropoutLossBarriersBetweenArbitraryDeep
