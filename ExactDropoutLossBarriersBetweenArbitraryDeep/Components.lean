/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.TestPaths

/-!
# Components of the sublevel sets and the rank graph

Every path component of a sublevel set `{R ≤ h}` meets a uniform family, by the ascent of the gain. Two
families `E_r` and `E_q` with `R_r ≤ h` and `R_q ≤ h` are joined at level `h` up to hidden signed
permutations exactly if `H_k ≤ h` for all `k` between them. This is Section 7 of the written
proof. The file proves the classification, the statement on ordinary components and the global minimum,
and the free endpoint law.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set
open scoped Matrix

universe u

variable {N : Network}

/-! ### Rank levels and barriers -/

lemma strictness_mono {k q : ℕ} (hk : 1 ≤ k) (hkq : k ≤ q) : strictness N k ≤ strictness N q := by
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := width_pos N j
  have h2 := N.a_pos j
  have h3 : (0 : ℝ) < k := by exact_mod_cast hk
  have h4 : (k : ℝ) ≤ q := by exact_mod_cast hkq
  have h5 : 2 * (N.n j : ℝ) / q ≤ 2 * N.n j / k := div_le_div_of_nonneg_left (by linarith) h3 h4
  have h6 : 0 < 2 * (N.n j : ℝ) / q := div_pos (by linarith) (by linarith)
  exact div_le_div_of_nonneg_left h2.le (by linarith) (by linarith)

lemma rankLoss_le_barrier {k : ℕ} (hk : 2 ≤ k) (hkD : k ≤ maxRank N) :
    rankLoss N (k - 1) ≤ barrier N k ∧ rankLoss N k ≤ barrier N k := by
  have h := (barrier_heights N k hk hkD).2.2
  rcases lt_or_ge (strictness N k) 1 with hB | hB
  · have h1 := (h.1 hB).2.2.2
    exact ⟨((le_max_left _ _).trans_lt h1).le, ((le_max_right _ _).trans_lt h1).le⟩
  · obtain ⟨-, h1, h2⟩ := h.2 hB
    exact ⟨by rw [h1]; exact h2.le, h1.ge⟩

/-- From an edge that is not strict upwards, no rank level falls below `R_k`. -/
lemma rankLoss_mono_of_strictness {k : ℕ} (hk : 2 ≤ k) (hB : 1 ≤ strictness N k) :
    ∀ q, k ≤ q → q ≤ maxRank N → rankLoss N k ≤ rankLoss N q := by
  intro q hkq
  induction q, hkq using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ q hkq ih =>
    intro hqD
    have h1 := ((barrier_heights N (q + 1) (by omega) hqD).2.2.2
      (hB.trans (strictness_mono (by omega) (by omega)))).2.2
    rw [Nat.add_sub_cancel] at h1
    exact (ih (by omega)).trans h1.le

/-- A missing edge between two present ranks is strict, and its test tells the two families apart. -/
lemma strict_of_missing {h : ℝ} {r q k : ℕ} (hr : 1 ≤ r) (hrk : r < k) (hkq : k ≤ q) (hq : q ≤ maxRank N)
    (hl : rankLoss N q ≤ h) (hk : h < barrier N k) :
    strictness N k < 1 ∧ (∀ X ∈ uniformFamily N r, ¬ TestBit N k X) ∧
      ∀ Y ∈ uniformFamily N q, TestBit N k Y := by
  have hk2 : 2 ≤ k := by omega
  have hB : strictness N k < 1 := by
    by_contra! hB
    have h1 := ((barrier_heights N k hk2 (hkq.trans hq)).2.2.2 hB).2.1
    have h2 := rankLoss_mono_of_strictness hk2 hB q hkq hq
    linarith
  exact ⟨hB, fun X hX => not_testBit_of_lt hr hk2 hB hrk hX,
    fun Y hY => testBit_of_le hk2 (hkq.trans hq) hB hkq (hl.trans_lt hk) hY⟩

section loss

variable {Ω : Type u} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ}

/-- **Every path component meets a uniform family.** This is the last step of Section 5 of the written
proof. -/
theorem exists_family (hξ : IsMaskFamily N μ ξ) {h : ℝ} {W : Weights N} (hW : loss N μ ξ W ≤ h) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ maxRank N ∧ ∃ V ∈ uniformFamily N r, JoinedIn {X | loss N μ ξ X ≤ h} W V := by
  obtain ⟨V, hV⟩ := exists_isRepair W
  obtain ⟨hu, hg, hj⟩ := hV.joinedIn_unitWeights hξ
  obtain ⟨r, B, U, hr, hrD, hB, hc, hj'⟩ := exists_uniform hu
  obtain ⟨X, hX, hjX⟩ := joinedIn_family hξ hr hB hc
  have h1 := joinedIn_unitWeights_of_gain hξ hj'
  have h2 : rankLoss N r ≤ h := by
    have h3 := h1.target_mem
    rw [mem_ofPred_eq, show loss N μ ξ (unitWeights B) = rankLoss N r from hjX.source_mem] at h3
    linarith
  exact ⟨r, hr, hrD, X, hX, ((hj.mono fun Y hY => le_trans hY hW).trans
    (h1.mono fun Y hY => le_trans hY (hg.trans hW))).trans (hjX.mono fun Y hY => le_trans (le_of_eq hY) h2)⟩

lemma joined_same_family (hξ : IsMaskFamily N μ ξ) {h : ℝ} {r : ℕ} (hr : 1 ≤ r) (hrD : r ≤ maxRank N)
    (hl : rankLoss N r ≤ h) {X Y : Weights N} (hX : X ∈ uniformFamily N r) (hY : Y ∈ uniformFamily N r) :
    JoinedModSymm N μ ξ h X Y := by
  obtain ⟨P, hP⟩ := joinedIn_uniformFamily hr hrD hX hY
  exact joinedModSymm_iff.2 ⟨P, hP.mono fun Z hZ => by rw [mem_ofPred_eq, loss_of_mem hξ hr hZ]; exact hl⟩

/-- A chain of present edges joins the families of its ends. -/
lemma joined_of_barriers (hξ : IsMaskFamily N μ ξ) {h : ℝ} {r : ℕ} (hr : 1 ≤ r) (hl : rankLoss N r ≤ h) :
    ∀ q, r ≤ q → q ≤ maxRank N → (∀ k, r < k → k ≤ q → barrier N k ≤ h) →
      ∀ X ∈ uniformFamily N r, ∀ Y ∈ uniformFamily N q, JoinedModSymm N μ ξ h X Y := by
  intro q hrq
  induction q, hrq using Nat.le_induction with
  | base => exact fun hrD _ X hX Y hY => joined_same_family hξ hr hrD hl hX hY
  | succ q hrq ih =>
    intro hqD hb X hX Y hY
    have hbq := hb (q + 1) (by omega) le_rfl
    obtain ⟨W, hW, W', hW', hj⟩ := joinedIn_edge hξ (k := q + 1) (by omega) hqD
    rw [Nat.add_sub_cancel] at hW'
    have h1 := ih (by omega) (fun k hk hkq => hb k hk (by omega)) X hX W' hW'
    have h2 : JoinedModSymm N μ ξ h W' W :=
      JoinedModSymm.of_joinedIn (hj.symm.mono fun Z hZ => le_trans hZ hbq)
    have h3 := joined_same_family hξ (by omega) hqD ((rankLoss_le_barrier (by omega) hqD).2.trans hbq) hW hY
    exact (h1.trans hξ h2).trans hξ h3

lemma testBit_act {k : ℕ} {W : Weights N} (hW : IsLive N W) (P : HiddenSymmetry N) :
    TestBit N k (act N P W) ↔ TestBit N k W := by rw [testBit_iff, testBit_iff, testMargin_act hW]

/-- Live tuples that are joined up to a symmetry below `H_k` have the same test. -/
lemma testBit_iff_of_joinedModSymm (hξ : IsMaskFamily N μ ξ) {k : ℕ} (hk : 2 ≤ k) (hkD : k ≤ maxRank N)
    (hB : strictness N k < 1) {h : ℝ} (hl : h < barrier N k) {V V' : Weights N} (hV : IsLive N V)
    (hV' : IsLive N V') (hj : JoinedModSymm N μ ξ h V V') : TestBit N k V ↔ TestBit N k V' := by
  obtain ⟨P, hP⟩ := joinedModSymm_iff.1 hj
  rw [← testBit_act hV' P]
  exact testBit_iff_of_joinedIn hξ hk hkD hB hV (normalizedWeight_act hV' P).1
    (hP.mono fun Z hZ => lt_of_le_of_lt hZ hl)

/-- The obstruction: families that are joined have all edges between them. -/
lemma barriers_of_joined (hξ : IsMaskFamily N μ ξ) {h : ℝ} {r q : ℕ} (hr : 1 ≤ r) (hq : q ≤ maxRank N)
    {X Y : Weights N} (hX : X ∈ uniformFamily N r) (hY : Y ∈ uniformFamily N q) (hj : JoinedModSymm N μ ξ h X Y)
    {k : ℕ} (hrk : r < k) (hkq : k ≤ q) : barrier N k ≤ h := by
  by_contra! hk
  have hYl : loss N μ ξ Y ≤ h := by
    obtain ⟨P, hP⟩ := joinedModSymm_iff.1 hj
    have := hP.target_mem
    rwa [mem_ofPred_eq, loss_act hξ] at this
  rw [loss_of_mem hξ (by omega) hY] at hYl
  obtain ⟨hB, h1, h2⟩ := strict_of_missing hr hrk hkq hq hYl hk
  have h3 := testBit_iff_of_joinedModSymm hξ (by omega) (hkq.trans hq) hB hk
    (spectralVector_of_mem (k := k) hr (by omega) hX).1 (spectralVector_of_mem (k := k) (by omega) (by omega) hY).1 hj
  exact h1 X hX (h3.2 (h2 Y hY))

/-! ### The rank graph -/

lemma reachable_of_barriers {h : ℝ} (r : RankVertex N h) : ∀ q, r.1 ≤ q → ∀ hq : 1 ≤ q ∧ q ≤ maxRank N ∧
    rankLoss N q ≤ h, (∀ k, r.1 < k → k ≤ q → barrier N k ≤ h) → (rankGraph N h).Reachable r ⟨q, hq⟩ := by
  intro q hrq
  induction q, hrq using Nat.le_induction with
  | base => exact fun _ _ => SimpleGraph.Reachable.refl _
  | succ q hrq ih =>
    intro hq hb
    have hr1 := r.2.1
    have hbq := hb (q + 1) (by omega) le_rfl
    have h1 := (rankLoss_le_barrier (N := N) (k := q + 1) (by omega) hq.2.1).1
    rw [Nat.add_sub_cancel] at h1
    refine (ih ⟨by omega, by omega, h1.trans hbq⟩ fun k hk hkq => hb k hk (by omega)).trans ?_
    exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hbq⟩)

/-- Two present ranks are connected in the graph exactly if their families are joined. -/
theorem reachable_iff (hξ : IsMaskFamily N μ ξ) {h : ℝ} (r q : RankVertex N h) {X Y : Weights N}
    (hX : X ∈ uniformFamily N r.1) (hY : Y ∈ uniformFamily N q.1) :
    (rankGraph N h).Reachable r q ↔ JoinedModSymm N μ ξ h X Y := by
  constructor
  · rintro ⟨w⟩
    induction w generalizing X with
    | @nil a => exact joined_same_family hξ a.2.1 a.2.2.1 a.2.2.2 hX hY
    | @cons a b c hab _ ih =>
      obtain ⟨Z, hZ⟩ := uniformFamily_nonempty b.2.1 b.2.2.1
      refine JoinedModSymm.trans hξ ?_ (ih hZ hY)
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact joined_of_barriers hξ a.2.1 a.2.2.2 b.1 (by omega) b.2.2.1
          (fun k hk hkb => by obtain rfl : k = b.1 := by omega
                              exact h2) X hX Z hZ
      · exact (joined_of_barriers hξ b.2.1 b.2.2.2 a.1 (by omega) a.2.2.1
          (fun k hk hkb => by obtain rfl : k = a.1 := by omega
                              exact h2) Z hZ X hX).symm hξ
  · intro hj
    rcases le_total r.1 q.1 with hrq | hrq
    · exact reachable_of_barriers r q.1 hrq q.2 fun k hk hkq =>
        barriers_of_joined hξ r.2.1 q.2.2.1 hX hY hj hk hkq
    · exact (reachable_of_barriers q r.1 hrq r.2 fun k hk hkq =>
        barriers_of_joined hξ q.2.1 r.2.2.1 hY hX (hj.symm hξ) hk hkq).symm

end loss

lemma joinedModSymm_equivalence {Ω : Type u} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ} (hξ : IsMaskFamily N μ ξ) (h : ℝ) :
    Equivalence fun W W' : Sublevel N μ ξ h => JoinedModSymm N μ ξ h W.1 W'.1 :=
  ⟨fun W => JoinedModSymm.of_joinedIn (JoinedIn.refl W.2), fun h => h.symm hξ, fun h h' => h.trans hξ h'⟩

/-- **The components of the sublevel sets.** See `Challenge.lean`. -/
theorem sublevel_classification (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (hξ : IsMaskFamily N μ ξ) :
    (∀ h : ℝ, Equivalence fun W W' : Sublevel N μ ξ h => JoinedModSymm N μ ξ h W.1 W'.1) ∧
    ∃ φ : ∀ h : ℝ, (rankGraph N h).ConnectedComponent → SublevelComponents N μ ξ h,
      (∀ h, Function.Bijective (φ h)) ∧
      (∀ (h : ℝ) (r : RankVertex N h) (W : Sublevel N μ ξ h), W.1 ∈ uniformFamily N r.1 →
        φ h ((rankGraph N h).connectedComponentMk r) = Quot.mk _ W) ∧
      ∀ (h h' : ℝ) (hh : h ≤ h') (c : (rankGraph N h).ConnectedComponent),
        φ h' (rankGraphInclusion N hh c) = sublevelInclusion N μ ξ hh (φ h c) := by
  have heq := joinedModSymm_equivalence (N := N) hξ
  choose X hX using fun (r : ℕ) (hr : 1 ≤ r ∧ r ≤ maxRank N) => uniformFamily_nonempty hr.1 hr.2
  have hXl : ∀ (h : ℝ) (r : RankVertex N h), loss N μ ξ (X r.1 ⟨r.2.1, r.2.2.1⟩) ≤ h := fun h r => by
    rw [loss_of_mem hξ r.2.1 (hX _ _)]; exact r.2.2.2
  let rep : ∀ h, RankVertex N h → SublevelComponents N μ ξ h := fun h r => Quot.mk _ ⟨_, hXl h r⟩
  let φ : ∀ h : ℝ, (rankGraph N h).ConnectedComponent → SublevelComponents N μ ξ h := fun h =>
    SimpleGraph.ConnectedComponent.lift (rep h) fun r q p _ =>
      Quot.sound ((reachable_iff hξ r q (hX _ _) (hX _ _)).1 ⟨p⟩)
  have hφ : ∀ h r, φ h ((rankGraph N h).connectedComponentMk r) = rep h r := fun _ _ => rfl
  refine ⟨heq, φ, fun h => ⟨?_, ?_⟩, fun h r W hW => ?_, fun h h' hh c => ?_⟩
  · intro c c'
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ r =>
      induction c' using SimpleGraph.ConnectedComponent.ind with
      | _ q =>
        intro hc
        rw [hφ, hφ] at hc
        have h1 := (heq h).eqvGen_iff.1 (Quot.eqvGen_exact hc)
        exact SimpleGraph.ConnectedComponent.sound ((reachable_iff hξ r q (hX _ _) (hX _ _)).2 h1)
  · intro c
    induction c using Quot.ind with
    | _ W =>
      obtain ⟨r, hr, hrD, V, hV, hj⟩ := exists_family hξ W.2
      have hl : rankLoss N r ≤ h := by rw [← loss_of_mem hξ hr hV]; exact hj.target_mem
      refine ⟨(rankGraph N h).connectedComponentMk ⟨r, hr, hrD, hl⟩, ?_⟩
      rw [hφ]
      refine Quot.sound ?_
      exact (joined_same_family hξ hr hrD hl (hX _ _) hV).trans hξ
        ((JoinedModSymm.of_joinedIn hj).symm hξ)
  · rw [hφ]
    exact Quot.sound (joined_same_family hξ r.2.1 r.2.2.1 r.2.2.2 (hX _ _) hW)
  · induction c using SimpleGraph.ConnectedComponent.ind with
    | _ r => rfl

/-! ### Peaks of paths -/

section loss

variable {Ω : Type u} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ}

/-- Every path has a peak. -/
lemma exists_isPathPeak (hξ : IsMaskFamily N μ ξ) {W W' : Weights N} (γ : Path W W') :
    ∃ x, IsPathPeak N μ ξ γ x :=
  (isCompact_range ((continuous_loss hξ).comp γ.continuous)).exists_isGreatest (range_nonempty _)

end loss

/-- **Ordinary path components and the global minimum.** See `Challenge.lean`. -/
theorem components_meet_uniform_families (N : Network) {Ω : Type u} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (hξ : IsMaskFamily N μ ξ) :
    (∀ (h : ℝ) (W : Weights N), loss N μ ξ W ≤ h →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ maxRank N ∧ ∃ V ∈ uniformFamily N r, ∃ γ : Path W V,
        ∀ s, loss N μ ξ (γ s) ≤ h) ∧
    ∃ m : ℝ, IsLeast (Set.range (loss N μ ξ)) m ∧
      IsLeast (rankLoss N '' Set.Icc 1 (maxRank N)) m := by
  have h1 : ∀ (h : ℝ) (W : Weights N), loss N μ ξ W ≤ h →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ maxRank N ∧ ∃ V ∈ uniformFamily N r, ∃ γ : Path W V, ∀ s, loss N μ ξ (γ s) ≤ h := by
    intro h W hW
    obtain ⟨r, hr, hrD, V, hV, γ, hγ⟩ := exists_family hξ hW
    exact ⟨r, hr, hrD, V, hV, γ, hγ⟩
  refine ⟨h1, ?_⟩
  obtain ⟨r0, hr0, hr0D, -⟩ := h1 _ (0 : Weights N) le_rfl
  obtain ⟨r1, hr1, hmin⟩ := Set.exists_min_image (Set.Icc 1 (maxRank N)) (rankLoss N) (Set.finite_Icc _ _)
    ⟨r0, hr0, hr0D⟩
  have hm : IsLeast (rankLoss N '' Set.Icc 1 (maxRank N)) (rankLoss N r1) :=
    ⟨mem_image_of_mem _ hr1, by rintro _ ⟨r, hr, rfl⟩; exact hmin r hr⟩
  refine ⟨rankLoss N r1, ⟨?_, ?_⟩, hm⟩
  · obtain ⟨V, hV⟩ := uniformFamily_nonempty hr1.1 hr1.2
    exact ⟨V, loss_of_mem hξ hr1.1 hV⟩
  · rintro _ ⟨W, rfl⟩
    obtain ⟨r, hr, hrD, V, hV, γ, hγ⟩ := h1 _ W le_rfl
    have h2 := hγ 1
    rw [γ.target, loss_of_mem hξ hr hV] at h2
    exact (hm.2 (mem_image_of_mem _ ⟨hr, hrD⟩)).trans h2

/-- **The free endpoint law.** See `Challenge.lean`. -/
theorem free_endpoint_law (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (hξ : IsMaskFamily N μ ξ) (r q : ℕ) (hr : 1 ≤ r)
    (hrq : r < q) (hq : q ≤ maxRank N) :
    IsLeast {x : ℝ | ∃ W ∈ uniformFamily N q, ∃ W' ∈ uniformFamily N r, ∃ γ : Path W W',
      IsPathPeak N μ ξ γ x} (sSup (barrier N '' Set.Ioc r q)) := by
  have hbdd : BddAbove (barrier N '' Set.Ioc r q) := ((Set.finite_Ioc r q).image _).bddAbove
  have hle : ∀ k, r < k → k ≤ q → barrier N k ≤ sSup (barrier N '' Set.Ioc r q) := fun k h1 h2 =>
    le_csSup hbdd (mem_image_of_mem _ ⟨h1, h2⟩)
  have hlow : ∀ x ∈ {x : ℝ | ∃ W ∈ uniformFamily N q, ∃ W' ∈ uniformFamily N r, ∃ γ : Path W W',
      IsPathPeak N μ ξ γ x}, sSup (barrier N '' Set.Ioc r q) ≤ x := by
    rintro x ⟨W, hW, W', hW', γ, hγ⟩
    refine csSup_le ⟨_, mem_image_of_mem _ ⟨hrq, le_rfl⟩⟩ ?_
    rintro _ ⟨k, hk, rfl⟩
    have hj : JoinedModSymm N μ ξ x W W' :=
      JoinedModSymm.of_joinedIn ⟨γ, fun s => hγ.2 (mem_range_self s)⟩
    exact barriers_of_joined hξ hr hq hW' hW (hj.symm hξ) hk.1 hk.2
  refine ⟨?_, hlow⟩
  have hl : rankLoss N r ≤ sSup (barrier N '' Set.Ioc r q) := by
    have h1 := (rankLoss_le_barrier (N := N) (k := r + 1) (by omega) (by omega)).1
    rw [Nat.add_sub_cancel] at h1
    exact h1.trans (hle (r + 1) (by omega) (by omega))
  obtain ⟨X, hX⟩ := uniformFamily_nonempty (N := N) hr (by omega : r ≤ maxRank N)
  obtain ⟨Y, hY⟩ := uniformFamily_nonempty (N := N) (by omega : 1 ≤ q) hq
  obtain ⟨P, γ, hγ⟩ := (joined_of_barriers hξ hr hl q hrq.le hq hle X hX Y hY).symm hξ
  obtain ⟨x, hx⟩ := exists_isPathPeak hξ γ
  have hmem : ∃ W ∈ uniformFamily N q, ∃ W' ∈ uniformFamily N r, ∃ γ : Path W W', IsPathPeak N μ ξ γ x :=
    ⟨Y, hY, _, act_mem P hX, γ, hx⟩
  obtain ⟨s, hs⟩ := hx.1
  have h2 : x ≤ sSup (barrier N '' Set.Ioc r q) := by rw [← hs]; exact hγ s
  rw [← le_antisymm h2 (hlow x hmem)]
  exact hmem

end ExactDropoutLossBarriersBetweenArbitraryDeep
