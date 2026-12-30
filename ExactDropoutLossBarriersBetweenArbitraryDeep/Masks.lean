/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ExactDropoutLossBarriersBetweenArbitraryDeep.Defs
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

/-!
# Bernoulli masks

Rescaled Bernoulli masks satisfy the moment conditions, and they exist for every network.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open MeasureTheory ProbabilityTheory Measure

universe u

section Grouping

variable {ι : Type*} {κ : ι → Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Needed because the moment conditions ask for the independence of whole layers. Mathlib has the
opposite direction, `iIndepFun_uncurry`. -/
lemma iIndepFun_curry {X : ∀ i, κ i → Ω → ℝ} (mX : ∀ i j, Measurable (X i j))
    (h : iIndepFun (fun (p : (i : ι) × κ i) ω => X p.1 p.2 ω) P) :
    iIndepFun (fun i ω j => X i j ω) P := by
  have := h.isProbabilityMeasure
  have hlayer : ∀ i, iIndepFun (X i) P := fun i =>
    h.precomp (g := fun j : κ i => (⟨i, j⟩ : (i : ι) × κ i)) sigma_mk_injective
  have hpr : ∀ i j, IsProbabilityMeasure (P.map (X i j)) := fun i j => inferInstance
  have hcurry : (MeasurableEquiv.piCurry fun (i : ι) (_ : κ i) => ℝ) ∘
      (fun ω p => X p.1 p.2 ω) = fun ω i j => X i j ω := by
    ext; simp [Sigma.curry]
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), ← hcurry,
    ← map_map (by fun_prop) (by fun_prop),
    (iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).1 h,
    infinitePi_map_piCurry (fun i j => P.map (X i j))]
  congrm infinitePi fun i => ?_
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).1 (hlayer i)]

end Grouping

section TwoValues

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {a : ℝ}

/-- A two-valued entry agrees almost surely with a multiple of an indicator. All its moments below come
from this. -/
lemma ae_eq_indicator [IsProbabilityMeasure μ] (hX : Measurable X) (ha : 0 < a)
    (h1 : μ {ω | X ω = 1 + a} = ENNReal.ofReal (1 / (1 + a)))
    (h0 : μ {ω | X ω = 0} = ENNReal.ofReal (a / (1 + a))) :
    X =ᵐ[μ] Set.indicator {ω | X ω = 1 + a} (fun _ => 1 + a) := by
  have m0 : MeasurableSet {ω | X ω = 0} := measurableSet_eq_fun hX measurable_const
  have hd : Disjoint {ω | X ω = 1 + a} {ω | X ω = 0} := by
    rw [Set.disjoint_left]
    intro ω h h'
    simp only [Set.mem_ofPred_eq] at h h'
    linarith
  have hu : μ ({ω | X ω = 1 + a} ∪ {ω | X ω = 0}) = 1 := by
    rw [measure_union hd m0, h1, h0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [← add_div, div_self (by positivity), ENNReal.ofReal_one]
  have hae : ∀ᵐ ω ∂μ, ω ∈ {ω | X ω = 1 + a} ∪ {ω | X ω = 0} := by
    rw [← prob_compl_eq_zero_iff ((measurableSet_eq_fun hX measurable_const).union m0)] at hu
    exact hu
  filter_upwards [hae] with ω hω
  by_cases h : X ω = 1 + a
  · rw [Set.indicator_of_mem (by exact h), h]
  · rw [Set.indicator_of_notMem (by exact h)]
    exact hω.resolve_left h

lemma twoValued_moments [IsProbabilityMeasure μ] (hX : Measurable X) (ha : 0 < a)
    (h1 : μ {ω | X ω = 1 + a} = ENNReal.ofReal (1 / (1 + a)))
    (h0 : μ {ω | X ω = 0} = ENNReal.ofReal (a / (1 + a))) :
    MemLp X 2 μ ∧ ∫ ω, X ω ∂μ = 1 ∧ ∫ ω, (X ω - 1) ^ 2 ∂μ = a := by
  have hae := ae_eq_indicator hX ha h1 h0
  have mA : MeasurableSet {ω | X ω = 1 + a} := measurableSet_eq_fun hX measurable_const
  have hr : μ.real {ω | X ω = 1 + a} = 1 / (1 + a) := by
    rw [Measure.real, h1, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · refine MemLp.of_bound hX.aestronglyMeasurable (1 + a) ?_
    filter_upwards [hae] with ω hω
    rw [hω]
    by_cases h : ω ∈ {ω | X ω = 1 + a}
    · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (by linarith)]
    · rw [Set.indicator_of_notMem h, norm_zero]
      linarith
  · rw [integral_congr_ae hae, integral_indicator mA, setIntegral_const, hr, smul_eq_mul]
    field_simp
  · have e : (fun ω => (X ω - 1) ^ 2) =ᵐ[μ]
        fun ω => Set.indicator {ω | X ω = 1 + a} (fun _ => a ^ 2 - 1) ω + 1 := by
      filter_upwards [hae] with ω hω
      rw [hω]
      by_cases h : ω ∈ {ω | X ω = 1 + a}
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        ring
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
        ring
    rw [integral_congr_ae e, integral_add ((integrable_const _).indicator mA) (integrable_const _),
      integral_indicator mA, setIntegral_const, hr, integral_const, probReal_univ]
    simp only [smul_eq_mul]
    field_simp
    ring

end TwoValues

theorem bernoulli_masks (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (hξ : IsBernoulliMaskFamily N μ ξ) :
    IsMaskFamily N μ ξ := by
  have := hξ.isProbabilityMeasure
  have hm := fun j i => twoValued_moments (hξ.measurable j i) (N.a_pos j)
    (hξ.probability_kept j i) (hξ.probability_zero j i)
  refine ⟨this, ?_, fun j i => (hm j i).1, fun j i => (hm j i).2.1, fun j i => (hm j i).2.2, ?_⟩
  · exact iIndepFun_curry (X := fun j i ω => ξ j ω i) hξ.measurable hξ.entries_independent
  · intro j i i' hii'
    have hind : IndepFun (fun ω => ξ j ω i) (fun ω => ξ j ω i') μ :=
      hξ.entries_independent.indepFun (i := ⟨j, i⟩) (j := ⟨j, i'⟩) (by simpa using hii')
    have hind' := hind.comp (measurable_id.sub_const (1 : ℝ)) (measurable_id.sub_const (1 : ℝ))
    have h0 : ∫ ω, (ξ j ω i - 1) ∂μ = 0 := by
      rw [integral_sub ((hm j i).1.integrable one_le_two) (integrable_const _), (hm j i).2.1]
      simp
    have := hind'.integral_fun_mul_eq_mul_integral
      ((hξ.measurable j i).sub_const 1).aestronglyMeasurable
      ((hξ.measurable j i').sub_const 1).aestronglyMeasurable
    simp only [Function.comp_def, id] at this
    rw [this, h0, zero_mul]

/-- The law of one Bernoulli entry with variance `a`. -/
noncomputable def bernoulliLaw (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (1 + a)) • dirac (1 + a) + ENNReal.ofReal (a / (1 + a)) • dirac 0

lemma isProbabilityMeasure_bernoulliLaw {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (bernoulliLaw a) := by
  constructor
  simp only [bernoulliLaw, coe_add, coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, div_self (by positivity),
    ENNReal.ofReal_one]

/-- The masks exist for every network, so the hypothesis of the theorems can be met. -/
theorem exists_bernoulliMaskFamily (N : Network) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ), IsBernoulliMaskFamily N μ ξ := by
  let ν : (j : Fin N.L) × Fin (N.n j) → Measure ℝ := fun e => bernoulliLaw (N.a e.1)
  have hν : ∀ e, IsProbabilityMeasure (ν e) := fun e =>
    isProbabilityMeasure_bernoulliLaw (N.a_pos e.1)
  have hev : ∀ (e : (j : Fin N.L) × Fin (N.n j)) (s : Set ℝ), MeasurableSet s →
      infinitePi ν {ω | ω e ∈ s} = ν e s := by
    intro e s hs
    rw [← infinitePi_map_eval ν e, map_apply (measurable_pi_apply e) hs]
    rfl
  refine ⟨(j : Fin N.L) × Fin (N.n j) → ℝ, inferInstance, infinitePi ν, fun j ω i => ω ⟨j, i⟩,
    inferInstance, fun j i => measurable_pi_apply _, ?_, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := ν) (X := fun _ x => x) (fun _ => measurable_id)
  · intro j i
    have ha := N.a_pos j
    refine (hev ⟨j, i⟩ {1 + N.a j} (measurableSet_singleton _)).trans ?_
    have h : (1 + N.a j) ≠ 0 := by positivity
    simp [ν, bernoulliLaw, h.symm, -one_div]
  · intro j i
    have ha := N.a_pos j
    refine (hev ⟨j, i⟩ {0} (measurableSet_singleton _)).trans ?_
    have h : (1 + N.a j) ≠ 0 := by positivity
    simp [ν, bernoulliLaw, h, -one_div]

/-- Masks with the required moments exist for every network. -/
theorem exists_maskFamily (N : Network) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ), IsMaskFamily N μ ξ := by
  obtain ⟨Ω, mΩ, μ, ξ, h⟩ := exists_bernoulliMaskFamily N
  exact ⟨Ω, mΩ, μ, ξ, bernoulli_masks N μ ξ h⟩

end ExactDropoutLossBarriersBetweenArbitraryDeep
