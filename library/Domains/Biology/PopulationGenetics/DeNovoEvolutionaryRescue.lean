/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Domains.Biology.PopulationGenetics.DeNovoRescueProcess

/-!
# Evolutionary rescue from de novo mutations

`de_novo_evolutionary_rescue` gives the integrated-intensity formula, its closed form,
and the strict comparison between two copy numbers.
-/

@[expose] public section

namespace WantedExt.Biology.DeNovoEvolutionaryRescueWanted

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

open Filter
open scoped Topology

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {C : ℝ≥0 → Ω → ℕ} {Nbar lambda0 mu0 ν pEst : ℝ}

private lemma integral_intensity (hdecline : lambda0 < mu0) :
    (∫ t in Ioi (0 : ℝ), successfulLineageIntensity Nbar lambda0 mu0 ν pEst t) =
      ν * lambda0 * Nbar / (mu0 - lambda0) * pEst := by
  have hneg : -(mu0 - lambda0) < 0 := neg_lt_zero.mpr (sub_pos.mpr hdecline)
  simp only [successfulLineageIntensity, ← mul_assoc, integral_mul_const, integral_const_mul,
    integral_exp_mul_Ioi hneg, mul_zero, Real.exp_zero, neg_div_neg_eq]
  ring

private lemma measureReal_pos_of_hasLaw_poisson {X : Ω → ℕ} {m : ℝ} (hm : 0 ≤ m)
    (hX : HasLaw X (poissonMeasure (Real.toNNReal m)) P) :
    P.real {ω | 0 < X ω} = 1 - Real.exp (-m) := by
  have hpos : {k : ℕ | 0 < k} = ({0} : Set ℕ)ᶜ := by
    ext k
    simp [Nat.pos_iff_ne_zero]
  rw [hX.measureReal_eq (p := fun k => 0 < k) (hpos ▸ (measurableSet_singleton 0).compl),
    hpos, measureReal_compl (measurableSet_singleton 0), probReal_univ,
    poissonMeasure_real_singleton]
  simp [Real.coe_toNNReal _ hm]

variable [IsProbabilityMeasure P]

private lemma rescueProbability_eq_integral (hNbar : 0 ≤ Nbar) (hlambda0 : 0 ≤ lambda0)
    (hdecline : lambda0 < mu0) (hν : 0 ≤ ν) (hpEst : 0 ≤ pEst)
    (hprocess : IsRescueProcess P C Nbar lambda0 mu0 ν pEst) :
    rescueProbability P C =
      1 - Real.exp (-(∫ t in Ioi (0 : ℝ),
        successfulLineageIntensity Nbar lambda0 mu0 ν pEst t)) := by
  let f := successfulLineageIntensity Nbar lambda0 mu0 ν pEst
  let I (k : ℕ) := Ioc (0 : ℝ) (k : ℝ)
  have hI : Monotone I := fun _ _ h => Ioc_subset_Ioc_right (Nat.cast_le.mpr h)
  have hUnion : (⋃ k, I k) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_iUnion, I, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨_, ht, _⟩
      exact ht
    · intro ht
      obtain ⟨k, hk⟩ := exists_nat_ge t
      exact ⟨k, ht, hk⟩
  have hf : IntegrableOn f (⋃ k, I k) := by
    rw [hUnion]
    have hExp := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr hdecline)) 0
    change Integrable (fun t => successfulLineageIntensity Nbar lambda0 mu0 ν pEst t) _
    simpa only [successfulLineageIntensity, ← mul_assoc] using
      (hExp.const_mul (ν * lambda0 * Nbar)).mul_const pEst
  have hInt := tendsto_setIntegral_of_monotone (s := I) (fun _ => measurableSet_Ioc) hI hf
  rw [hUnion] at hInt
  -- Restrict the observation events to paths on which the count is nondecreasing.
  let E (k : ℕ) := {ω : Ω | Monotone (fun t => C t ω) ∧ 0 < C (k : ℝ≥0) ω}
  have hE : Monotone E := fun i j hij ω hω =>
    ⟨hω.1, hω.2.trans_le (hω.1 (Nat.cast_le.mpr hij))⟩
  have hRescue : rescueProbability P C = P.real (⋃ k, E k) := by
    apply measureReal_congr
    filter_upwards [hprocess.2.1] with ω hω
    simp [E, hω]
  have hLaw (k : ℕ) : HasLaw (C (k : ℝ≥0))
      (poissonMeasure (Real.toNNReal (∫ t in I k, f t))) P := by
    have hIncrement := hprocess.2.2.2 0 (k : ℝ≥0) bot_le
    have hEqual : C (k : ℝ≥0) =ᵐ[P] fun ω => C (k : ℝ≥0) ω - C 0 ω := by
      filter_upwards [hprocess.1] with ω hω
      simp [hω]
    simpa only [NNReal.coe_zero, NNReal.coe_natCast, I, f] using hIncrement.congr hEqual
  have hAt (k : ℕ) : P.real (E k) = 1 - Real.exp (-(∫ t in I k, f t)) := by
    have hSame : E k =ᵐ[P] {ω | 0 < C (k : ℝ≥0) ω} := by
      filter_upwards [hprocess.2.1] with ω hω
      simp [E, hω]
    rw [measureReal_congr hSame]
    apply measureReal_pos_of_hasLaw_poisson _ (hLaw k)
    exact integral_nonneg fun t => by
      dsimp [f, successfulLineageIntensity]
      positivity
  have hLimit : Tendsto (fun k => P.real (E k)) atTop (𝓝 (P.real (⋃ k, E k))) :=
    (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iUnion_atTop hE)
  rw [hRescue]
  apply tendsto_nhds_unique hLimit
  simpa only [hAt] using (tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp
    hInt.neg) : Tendsto (fun k => 1 - Real.exp (-(∫ t in I k, f t))) atTop _)

private lemma rescueProbability_eq_closedForm (hNbar : 0 ≤ Nbar) (hlambda0 : 0 ≤ lambda0)
    (hdecline : lambda0 < mu0) (hν : 0 ≤ ν) (hpEst : 0 ≤ pEst)
    (hprocess : IsRescueProcess P C Nbar lambda0 mu0 ν pEst) :
    rescueProbability P C = 1 - Real.exp (-(ν * lambda0 * Nbar / (mu0 - lambda0) * pEst)) := by
  rw [rescueProbability_eq_integral hNbar hlambda0 hdecline hν hpEst hprocess,
    integral_intensity hdecline]

end Helpers

/-- **Evolutionary rescue from de novo mutations.** With nonnegative initial abundance
and division rate, death rate `mu0 > lambda0`, mutation probability `ν ∈ [0,1]` and single-cell
establishment probability `pEst ∈ [0,1]`, a Poisson process of successful lineages with
intensity `ν * lambda0 * Nbar * exp (-(mu0 - lambda0) * t) * pEst` rescues the population with
probability `1 - exp (-∫₀^∞ intensity)`, equal to
`1 - exp (-(ν * lambda0 * Nbar / (mu0 - lambda0) * pEst))`.
These equalities are exact within the deterministic-decline, rare-mutant Poisson model;
its application to the biological population is the source's approximation.

For two plasmid copy numbers, use the first-order mutation model `ν = u * n`, common
wild-type abundance and rates, and a copy-dependent establishment probability. When
`u`, `lambda0` and `Nbar` are positive, rescue is more likely for `n₁` than for `n₂` exactly
when `n₁ * pEst(n₁) > n₂ * pEst(n₂)`. The effective mutation probabilities must lie in
`[0,1]`. Positivity of the common mutation/division/abundance factor is the nondegenerate
source regime needed for this strict comparison; the main formula permits zero factors.

Sources: M. Santer and H. Uecker, "Evolutionary Rescue and Drug Resistance on Multicopy
Plasmids", Genetics 215 (2020), 847–868, "The Model", Equations 2–3,
https://doi.org/10.1534/genetics.119.303012.
H. A. Orr and R. L. Unckless, "Population extinction and the genetics of adaptation",
American Naturalist 172 (2008), 160–169, https://doi.org/10.1086/589460. -/
public theorem de_novo_evolutionary_rescue {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : ℝ≥0 → Ω → ℕ)
    (Nbar lambda0 mu0 ν pEst : ℝ) (hNbar : 0 ≤ Nbar) (hlambda0 : 0 ≤ lambda0)
    (hdecline : lambda0 < mu0) (hν : ν ∈ Icc 0 1) (hpEst : pEst ∈ Icc 0 1)
    (hprocess : IsRescueProcess P C Nbar lambda0 mu0 ν pEst) :
    rescueProbability P C =
      1 - Real.exp (-(∫ t in Ioi (0 : ℝ),
        successfulLineageIntensity Nbar lambda0 mu0 ν pEst t)) ∧
    (∫ t in Ioi (0 : ℝ), successfulLineageIntensity Nbar lambda0 mu0 ν pEst t) =
      ν * lambda0 * Nbar / (mu0 - lambda0) * pEst ∧
    rescueProbability P C =
      1 - Real.exp (-(ν * lambda0 * Nbar / (mu0 - lambda0) * pEst)) ∧
    (∀ (u : ℝ) (p : ℕ → ℝ) (n₁ n₂ : ℕ) (C₁ C₂ : ℝ≥0 → Ω → ℕ),
      0 < u → 0 < lambda0 → 0 < Nbar →
      u * (n₁ : ℝ) ≤ 1 → u * (n₂ : ℝ) ≤ 1 →
      p n₁ ∈ Icc 0 1 → p n₂ ∈ Icc 0 1 →
      IsRescueProcess P C₁ Nbar lambda0 mu0 (u * (n₁ : ℝ)) (p n₁) →
      IsRescueProcess P C₂ Nbar lambda0 mu0 (u * (n₂ : ℝ)) (p n₂) →
      (rescueProbability P C₁ > rescueProbability P C₂ ↔
        (n₁ : ℝ) * p n₁ > (n₂ : ℝ) * p n₂))
    := by
  refine ⟨rescueProbability_eq_integral hNbar hlambda0 hdecline hν.1 hpEst.1 hprocess,
    integral_intensity hdecline,
    rescueProbability_eq_closedForm hNbar hlambda0 hdecline hν.1 hpEst.1 hprocess, ?_⟩
  intro u p n₁ n₂ C₁ C₂ hu hDivision hN _ _ hp₁ hp₂ hC₁ hC₂
  rw [rescueProbability_eq_closedForm hN.le hDivision.le hdecline (by positivity) hp₁.1 hC₁,
    rescueProbability_eq_closedForm hN.le hDivision.le hdecline (by positivity) hp₂.1 hC₂,
    gt_iff_lt, sub_lt_sub_iff_left, Real.exp_lt_exp, neg_lt_neg_iff]
  let a := u * lambda0 * Nbar / (mu0 - lambda0)
  have ha : 0 < a := div_pos (mul_pos (mul_pos hu hDivision) hN) (sub_pos.mpr hdecline)
  have hFactor (n : ℕ) :
      u * (n : ℝ) * lambda0 * Nbar / (mu0 - lambda0) * p n = a * ((n : ℝ) * p n) := by
    dsimp [a]
    ring
  rw [hFactor, hFactor, mul_lt_mul_iff_right₀ ha]

end WantedExt.Biology.DeNovoEvolutionaryRescueWanted
