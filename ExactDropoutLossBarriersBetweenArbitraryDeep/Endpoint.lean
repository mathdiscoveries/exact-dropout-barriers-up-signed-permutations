/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Components

/-!
# The endpoint barrier formula

This is the main theorem of the written proof, at the end of its Section 7. The lower bound uses that a
test below a strict barrier is constant along paths. The upper bound joins each endpoint to a uniform
family and follows the edges of the rank graph.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open Set

universe u

variable {N : Network}

/-- The barriers whose tests differ at `V` and `V'`. -/
def separatingBarriers (N : Network) (V V' : Weights N) : Set ℝ :=
  {h : ℝ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ maxRank N ∧ strictness N k < 1 ∧ ¬ (TestBit N k V ↔ TestBit N k V') ∧
    h = barrier N k}

lemma finite_separatingBarriers (V V' : Weights N) : (separatingBarriers N V V').Finite := by
  refine ((Set.finite_Icc 2 (maxRank N)).image (barrier N)).subset ?_
  rintro _ ⟨k, h1, h2, -, -, rfl⟩
  exact mem_image_of_mem _ ⟨h1, h2⟩

variable {Ω : Type u} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ}

lemma joined_repair (hξ : IsMaskFamily N μ ξ) {h : ℝ} {W V : Weights N} (hV : IsRepair N W V)
    (hW : loss N μ ξ W ≤ h) : JoinedModSymm N μ ξ h V W :=
  (JoinedModSymm.of_joinedIn (hV.joinedIn.mono fun X hX => by
    rw [mem_ofPred_eq] at hX ⊢; rw [hX]; exact hW)).symm hξ

/-- The upper bound for the endpoint of the smaller rank and the endpoint of the larger rank. -/
lemma joined_of_le (hξ : IsMaskFamily N μ ξ) {h : ℝ} {V V' X Y : Weights N} {r q : ℕ} (hV : IsLive N V)
    (hV' : IsLive N V') (hr : 1 ≤ r) (hrq : r ≤ q) (hq : q ≤ maxRank N) (hX : X ∈ uniformFamily N r)
    (hY : Y ∈ uniformFamily N q) (hVX : JoinedModSymm N μ ξ h V X) (hVY : JoinedModSymm N μ ξ h V' Y)
    (hs : ∀ x ∈ separatingBarriers N V V', x ≤ h) : JoinedModSymm N μ ξ h V V' := by
  have hl : ∀ {A B : Weights N}, JoinedModSymm N μ ξ h A B → loss N μ ξ B ≤ h := by
    intro A B hj
    obtain ⟨P, hP⟩ := joinedModSymm_iff.1 hj
    have := hP.target_mem
    rwa [mem_ofPred_eq, loss_act hξ] at this
  have hXl := hl hVX
  have hYl := hl hVY
  rw [loss_of_mem hξ hr hX] at hXl
  rw [loss_of_mem hξ (hr.trans hrq) hY] at hYl
  refine (hVX.trans hξ (joined_of_barriers hξ hr hXl q hrq hq (fun k hrk hkq => ?_) X hX Y hY)).trans hξ
    (hVY.symm hξ)
  by_contra! hk
  obtain ⟨hB, h1, h2⟩ := strict_of_missing hr hrk hkq hq hYl hk
  have hk2 : 2 ≤ k := by omega
  have e1 := testBit_iff_of_joinedModSymm hξ hk2 (hkq.trans hq) hB hk hV
    (spectralVector_of_mem (k := k) hr (by omega) hX).1 hVX
  have e2 := testBit_iff_of_joinedModSymm hξ hk2 (hkq.trans hq) hB hk hV'
    (spectralVector_of_mem (k := k) (by omega) (by omega) hY).1 hVY
  have h3 := hs (barrier N k) ⟨k, hk2, hkq.trans hq, hB, fun h => h1 X hX (e1.1 (h.2 (e2.2 (h2 Y hY)))), rfl⟩
  linarith

/-- **The endpoint formula as an equivalence at every level.** -/
theorem joinedModSymm_iff_of_repair (hξ : IsMaskFamily N μ ξ) {W W' V V' : Weights N} (hV : IsRepair N W V)
    (hV' : IsRepair N W' V') (h : ℝ) : JoinedModSymm N μ ξ h W W' ↔
      ∀ x ∈ ({loss N μ ξ W, loss N μ ξ W'} ∪ separatingBarriers N V V' : Set ℝ), x ≤ h := by
  constructor
  · intro hj
    obtain ⟨P, hP⟩ := joinedModSymm_iff.1 hj
    have hW : loss N μ ξ W ≤ h := hP.source_mem
    have hW' : loss N μ ξ W' ≤ h := by
      have := hP.target_mem
      rwa [mem_ofPred_eq, loss_act hξ] at this
    rintro x ((rfl | rfl) | ⟨k, hk, hkD, hB, hne, rfl⟩)
    · exact hW
    · exact hW'
    · by_contra! hk'
      exact hne (testBit_iff_of_joinedModSymm hξ hk hkD hB hk' hV.isLive hV'.isLive
        (((joined_repair hξ hV hW).trans hξ hj).trans hξ ((joined_repair hξ hV' hW').symm hξ)))
  · intro hx
    have hW := hx _ (Or.inl (Or.inl rfl))
    have hW' := hx _ (Or.inl (Or.inr rfl))
    have hs : ∀ x ∈ separatingBarriers N V V', x ≤ h := fun x hx' => hx x (Or.inr hx')
    obtain ⟨r, hr, hrD, X, hX, hjX⟩ := exists_family hξ hW
    obtain ⟨q, hq, hqD, Y, hY, hjY⟩ := exists_family hξ hW'
    have h1 := (joined_repair hξ hV hW).trans hξ (JoinedModSymm.of_joinedIn hjX)
    have h2 := (joined_repair hξ hV' hW').trans hξ (JoinedModSymm.of_joinedIn hjY)
    have key : JoinedModSymm N μ ξ h V V' := by
      rcases le_total r q with hrq | hrq
      · exact joined_of_le hξ hV.isLive hV'.isLive hr hrq hqD hX hY h1 h2 hs
      · refine (joined_of_le hξ hV'.isLive hV.isLive hq hrq hrD hY hX h2 h1 ?_).symm hξ
        rintro x ⟨k, hk, hkD, hB, hne, rfl⟩
        exact hs _ ⟨k, hk, hkD, hB, fun h => hne h.symm, rfl⟩
    exact (((joined_repair hξ hV hW).symm hξ).trans hξ key).trans hξ (joined_repair hξ hV' hW')

/-- **The endpoint barrier formula.** See `Challenge.lean`. -/
theorem endpoint_barrier_formula (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (hξ : IsMaskFamily N μ ξ)
    (W W' V V' : Weights N) (hV : IsRepair N W V) (hV' : IsRepair N W' V') :
    IsLeast {h : ℝ | ∃ (P : HiddenSymmetry N) (γ : Path W (act N P W')),
        ∀ s, loss N μ ξ (γ s) ≤ h}
      (sSup ({loss N μ ξ W, loss N μ ξ W'} ∪ {h : ℝ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ maxRank N ∧
        strictness N k < 1 ∧ ¬ (TestBit N k V ↔ TestBit N k V') ∧ h = barrier N k})) ∧
    mergeHeight N μ ξ W W' =
      sSup ({loss N μ ξ W, loss N μ ξ W'} ∪ {h : ℝ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ maxRank N ∧
        strictness N k < 1 ∧ ¬ (TestBit N k V ↔ TestBit N k V') ∧ h = barrier N k}) ∧
    ∃ (P : HiddenSymmetry N) (γ : Path W (act N P W')),
      IsPathPeak N μ ξ γ (mergeHeight N μ ξ W W') := by
  have key := joinedModSymm_iff_of_repair hξ hV hV'
  change IsLeast {h : ℝ | JoinedModSymm N μ ξ h W W'}
      (sSup ({loss N μ ξ W, loss N μ ξ W'} ∪ separatingBarriers N V V')) ∧
    mergeHeight N μ ξ W W' = sSup ({loss N μ ξ W, loss N μ ξ W'} ∪ separatingBarriers N V V') ∧ _
  set T : Set ℝ := {loss N μ ξ W, loss N μ ξ W'} ∪ separatingBarriers N V V' with hT
  have hfin : T.Finite := (Set.toFinite _).union (finite_separatingBarriers V V')
  have hne : T.Nonempty := ⟨_, Or.inl (Or.inl rfl)⟩
  have hleast : IsLeast {h : ℝ | JoinedModSymm N μ ξ h W W'} (sSup T) :=
    ⟨(key _).2 fun x hx => le_csSup hfin.bddAbove hx, fun h hh => csSup_le hne ((key h).1 hh)⟩
  obtain ⟨P, γ, hγ⟩ := hleast.1
  obtain ⟨x, hx⟩ := exists_isPathPeak hξ γ
  have hlow : ∀ y ∈ {x | ∃ (P : HiddenSymmetry N) (γ : Path W (act N P W')), IsPathPeak N μ ξ γ x}, sSup T ≤ y := by
    rintro y ⟨P, γ, hy⟩
    exact hleast.2 ⟨P, γ, fun s => hy.2 (mem_range_self s)⟩
  have hxT : x = sSup T := by
    obtain ⟨s, hs⟩ := hx.1
    refine le_antisymm ?_ (hlow x ⟨P, γ, hx⟩)
    rw [← hs]; exact hγ s
  have hm : mergeHeight N μ ξ W W' = sSup T :=
    IsLeast.csInf_eq ⟨⟨P, γ, hxT ▸ hx⟩, hlow⟩
  exact ⟨hleast, hm, P, γ, by rw [hm, ← hxT]; exact hx⟩

end ExactDropoutLossBarriersBetweenArbitraryDeep
