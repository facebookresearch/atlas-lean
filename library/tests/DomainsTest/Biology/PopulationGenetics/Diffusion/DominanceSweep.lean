/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Tests for the sweep model with dominance: the Wright–Fisher chain, the drift and scale
function, the Green functions in the neutral case, the conditioned drift, constant solutions and
non-solutions of the martingale problems, fixation and explosion times, the structured-coalescent
rates and single-lineage probability, the explosion objects, and Catalan's constant. -/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweep

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open MathlibExt.Biology.PopulationGenetics.Diffusion (fixationProb diffusionGenerator)

/-! ### The Wright–Fisher chain -/

/-- With one diploid, one `B` copy, `s = 1` and `h = 0`, selection raises the frequency
`1 / 2` to `3 / 5`. -/
example : selectedFreq 1 1 0 1 = 3 / 5 := by norm_num [selectedFreq]

/-- Negative example: with selection the post-selection frequency is not the current one. -/
example : selectedFreq 1 1 0 1 ≠ 1 / 2 := by norm_num [selectedFreq]

/-- Without selection the frequency is unchanged. -/
example : selectedFreq 3 0 (1 / 3) 2 = 1 / 3 := by
  rw [selectedFreq_neutral (by norm_num)]
  norm_num

/-- Boundaries: a lost allele stays lost and a fixed one stays fixed. -/
example : selectedFreq 2 (1 / 2) 0 0 = 0 ∧ selectedFreq 2 (1 / 2) 0 (2 * 2) = 1 :=
  ⟨selectedFreq_zero 2 _ _, selectedFreq_two_mul (by norm_num) (by norm_num) 0⟩

/-- A neutral transition from one copy out of two to no copies has probability `1 / 4`. -/
example : wfTransition 1 0 0 1 0 = 1 / 4 := by
  rw [wfTransition, selectedFreq_neutral (by norm_num)]
  norm_num

/-- Negative example: more than `2N` copies is impossible. -/
example : wfTransition 1 0 0 1 3 = 0 := by simp [wfTransition]

/-- The transition probabilities from one copy sum to one. -/
example : ∑ j ∈ Finset.range (2 * 1 + 1), wfTransition 1 (1 / 2) (1 / 4) 1 j = 1 :=
  sum_wfTransition 1 _ _ 1

/-! ### Drift, scale density and scale function -/

/-- At frequency `1 / 2` the drift is `α / 8`, whatever the dominance. -/
example (α h : ℝ) : sweepDrift α h (1 / 2) = α / 8 := by
  simp only [sweepDrift]
  ring

/-- Negative example: at frequency `1 / 4` a recessive and a dominant allele have different
drifts. -/
example : sweepDrift 1 0 (1 / 4) ≠ sweepDrift 1 1 (1 / 4) := by norm_num [sweepDrift]

/-- The sweep drift is Kimura's dominance drift with `c = α / 2`. -/
example (α h x : ℝ) :
    sweepDrift α h x = MathlibExt.Biology.PopulationGenetics.Diffusion.dominanceDrift (α / 2) h x :=
  congrFun (sweepDrift_eq_dominanceDrift α h) x

/-- The scale density is `1` at `y = 0`. -/
example (α h : ℝ) : sweepScaleDensity α h 0 = 1 := by simp [sweepScaleDensity]

/-- Negative example: for `α = 1` and `h = 1 / 2` the density at `y = 1` is `e⁻¹ ≠ 1`. -/
example : sweepScaleDensity 1 (1 / 2) 1 ≠ 1 := by
  simp only [sweepScaleDensity]
  norm_num

/-- Without selection the scale function is the identity. -/
theorem sweepScale_neutral (h x : ℝ) : sweepScale 0 h x = x := by
  simp [sweepScale, sweepScaleDensity]

/-- Without selection the scale function is the identity. -/
example (h : ℝ) : sweepScale 0 h (1 / 3) = 1 / 3 := sweepScale_neutral h _

/-- Negative example: the oriented scale function is negative to the left of `0`. -/
example (α h : ℝ) : sweepScale α h (-1) < 0 := by
  have hpos : 0 < ∫ y in (-1 : ℝ)..0, sweepScaleDensity α h y :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_sweepScaleDensity α h).intervalIntegrable _ _) (fun _ _ => exp_pos _)
      (by norm_num)
  rw [sweepScale, intervalIntegral.integral_symm]
  linarith

/-- Without selection the fixation probability is the starting frequency. -/
example (h : ℝ) : fixationProb (sweepDrift 0 h) (fun x => x * (1 - x)) (1 / 4) = 1 / 4 := by
  rw [fixationProb_sweepDrift 0 h ⟨by norm_num, by norm_num⟩, sweepScale_neutral,
    sweepScale_neutral]
  norm_num

/-- The recessive scale function rescales to the Gaussian one. -/
example : sweepScale 4 0 1 = explosionScale 2 / 2 := by
  have h := sweepScale_zero_eq (α := 4) (by norm_num) 1
  rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]] at h
  simpa using h

/-! ### Green functions in the neutral case -/

/-- Without selection the conditioned sojourn density from `0` is `2`. -/
theorem sweepGreen_neutral_lower (h : ℝ) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    sweepGreen 0 h 0 ξ = 2 := by
  have h0 : ξ ≠ 0 := hξ.1.ne'
  have h1 : 1 - ξ ≠ 0 := (sub_pos.2 hξ.2).ne'
  simp only [sweepGreen, hξ.1.le, ↓reduceIte, sweepScale_neutral]
  simp only [sweepScaleDensity]
  norm_num
  field_simp

/-- Without selection the conditioned sojourn density from `0` is `2` inside `(0, 1)`. -/
example (h : ℝ) : sweepGreen 0 h 0 (1 / 3) = 2 :=
  sweepGreen_neutral_lower h ⟨by norm_num, by norm_num⟩

/-- Negative example: for `ξ < x` the density depends on `x`, `G*(1 / 2, 1 / 4) = 2 / 3`. -/
example (h : ℝ) : sweepGreen 0 h (1 / 2) (1 / 4) = 2 / 3 := by
  simp only [sweepGreen, sweepScale_neutral, sweepScaleDensity]
  norm_num

/-- Negative example: from frequency `1` no time is spent at lower frequencies. -/
example (α h : ℝ) : sweepGreen α h 1 (1 / 2) = 0 := by
  simp only [sweepGreen]
  norm_num

/-- The Green function agrees with Kimura's conditioned sojourn density. -/
example (α h : ℝ) :
    sweepGreen α h (1 / 2) (1 / 3) =
      MathlibExt.Biology.PopulationGenetics.Diffusion.conditionalGreen (sweepDrift α h)
        (fun x => x * (1 - x)) (1 / 2) (1 / 3) :=
  sweepGreen_eq_conditionalGreen α h ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- Without selection the mean conditioned fixation time from `0` is `2`. -/
theorem sweepMeanTime_neutral (h : ℝ) : sweepMeanTime 0 h = 2 := by
  have hne : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ 1 := by
    rw [ae_iff]
    simp
  have hcongr : sweepMeanTime 0 h = ∫ _ in (0 : ℝ)..1, (2 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with ξ hξ hξI
    rw [uIoc_of_le zero_le_one] at hξI
    exact sweepGreen_neutral_lower h ⟨hξI.1, lt_of_le_of_ne hξI.2 hξ⟩
  rw [hcongr]
  simp

/-- The Green-integral variance is nonnegative. -/
example (α h : ℝ) : 0 ≤ sweepTimeVariance α h :=
  (sweepMeanTime_nonneg_and_sweepTimeVariance_nonneg α h).2

/-! ### The conditioned drift -/

/-- The conditioned drift is `1` at `0` and `0` at `1`. -/
example (α h : ℝ) : conditionedSweepDrift α h 0 = 1 ∧ conditionedSweepDrift α h 1 = 0 :=
  ⟨by simp [conditionedSweepDrift], (tendsto_conditionedSweepDrift_zero α h).2⟩

/-- Without selection the conditioned drift is `1 - x` inside `(0, 1]`. -/
example (h : ℝ) : conditionedSweepDrift 0 h (1 / 2) = 1 / 2 := by
  simp only [conditionedSweepDrift, sweepScale_neutral, sweepDrift, sweepScaleDensity]
  norm_num

/-- Negative example: the conditioned drift exceeds the unconditioned one at `1 / 2`. -/
example (h : ℝ) : conditionedSweepDrift 0 h (1 / 2) ≠ sweepDrift 0 h (1 / 2) := by
  simp only [conditionedSweepDrift, sweepScale_neutral, sweepDrift, sweepScaleDensity]
  norm_num

/-! ### Solutions and non-solutions of the martingale problems -/

/-- A constant process at a zero of the drift and of the variance is a solution. -/
theorem martingale_const_process (b : ℝ → ℝ) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1)
    (hb : b c = 0) (hcc : c * (1 - c) = 0) :
    IsWrightFisherDriftSolution b (⊤ : Filtration ℝ≥0 (⊤ : MeasurableSpace Unit))
      (Measure.dirac ()) (fun _ _ => c) := by
  refine ⟨fun _ _ => hc, fun _ => continuous_const, fun _ => stronglyMeasurable_const,
    fun f _ => ?_⟩
  have hz : (fun (t : ℝ≥0) (_ : Unit) => f c - f c -
      ∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator b (fun x => x * (1 - x)) f c) = 0 := by
    funext t ω
    simp [diffusionGenerator, hb, hcc]
  rw [hz]
  exact martingale_zero (E := ℝ) _ _

/-- A process sitting at `0` or at `1` solves the sweep martingale problem. -/
example (α h : ℝ) :
    IsWrightFisherDriftSolution (sweepDrift α h) ⊤ (Measure.dirac ()) (fun _ _ => (0 : ℝ)) ∧
      IsWrightFisherDriftSolution (sweepDrift α h) ⊤ (Measure.dirac ()) (fun _ _ => (1 : ℝ)) :=
  ⟨martingale_const_process _ 0 ⟨le_rfl, zero_le_one⟩ (by simp [sweepDrift]) (by ring),
    martingale_const_process _ 1 ⟨zero_le_one, le_rfl⟩ (by simp [sweepDrift]) (by ring)⟩

/-- A process sitting at `1` solves the conditioned martingale problem. -/
example (α h : ℝ) :
    IsWrightFisherDriftSolution (conditionedSweepDrift α h) ⊤ (Measure.dirac ())
      (fun _ _ => (1 : ℝ)) :=
  martingale_const_process _ 1 ⟨zero_le_one, le_rfl⟩
    (tendsto_conditionedSweepDrift_zero α h).2 (by ring)

/-- A nonconstant linear deterministic process is not a martingale. -/
theorem not_martingale_linear (c : ℝ) (hc : c ≠ 0) :
    ¬ Martingale (fun (t : ℝ≥0) (_ : Unit) => -((t : ℝ) * c))
      (⊤ : Filtration ℝ≥0 (⊤ : MeasurableSpace Unit)) (Measure.dirac ()) := by
  intro hm
  have h := hm.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ 1) MeasurableSet.univ
  have h2 : (0 : ℝ) = -c := by simpa using h
  exact hc (by linarith)

/-- A constant process at a point of nonzero drift is not a solution. -/
theorem not_solution_const (b : ℝ → ℝ) (c : ℝ) (hb : b c ≠ 0) :
    ¬ IsWrightFisherDriftSolution b (⊤ : Filtration ℝ≥0 (⊤ : MeasurableSpace Unit))
      (Measure.dirac ()) (fun _ _ => c) := by
  rintro ⟨-, -, -, hm⟩
  have h := hm id contDiff_id
  have hgen : diffusionGenerator b (fun x => x * (1 - x)) id c = b c := by
    simp [diffusionGenerator]
  refine not_martingale_linear (b c) hb ?_
  convert h using 2 with t ω
  simp [hgen]

/-- Negative example: with selection, a process frozen at `1 / 2` is no sweep solution. -/
example (h : ℝ) :
    ¬ IsWrightFisherDriftSolution (sweepDrift 1 h) ⊤ (Measure.dirac ())
      (fun _ _ => (1 / 2 : ℝ)) :=
  not_solution_const _ _ (by
    rw [show sweepDrift 1 h (1 / 2) = 1 / 8 by simp only [sweepDrift]; ring]
    norm_num)

/-- Negative example: the conditioned process cannot stay at `0`, where its drift is `1`. -/
example (α h : ℝ) :
    ¬ IsWrightFisherDriftSolution (conditionedSweepDrift α h) ⊤ (Measure.dirac ())
      (fun _ _ => (0 : ℝ)) :=
  not_solution_const _ _ (by simp [conditionedSweepDrift])

/-- At `h = 1 / 2` the sweep martingale problem is the genic Wright–Fisher one. -/
example : IsWrightFisherDriftSolution (sweepDrift 2 (1 / 2)) ⊤ (Measure.dirac ())
      (fun _ _ => (1 : ℝ)) ↔
    MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess.IsWrightFisherSolution
      1 ⊤ (Measure.dirac ()) (fun _ _ => (1 : ℝ)) := by
  rw [isWrightFisherDriftSolution_half_iff]
  norm_num

/-- A path reaching `1` at time `1` has fixation time `1`. -/
example : fixationTime (fun (t : ℝ≥0) (_ : Unit) => min (t : ℝ) 1) () = 1 := by
  have hs : {t : ℝ≥0 | min (t : ℝ) 1 = 1} = Ici 1 := by
    ext t
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · intro h
      exact_mod_cast min_eq_right_iff.1 h
    · intro h
      exact min_eq_right (by exact_mod_cast h)
  simp only [fixationTime, hs, csInf_Ici]

/-- Negative example: a path never at `1` gets the junk fixation time `0`. -/
example : fixationTime (fun (_ : ℝ≥0) (_ : Unit) => (0 : ℝ)) () = 0 := by
  simp [fixationTime]

/-! ### The structured coalescent -/

/-- Two beneficial lineages merge at rate `1 / x`, two wild-type ones at rate `1 / (1 - x)`,
and a beneficial lineage of two recombines out at rate `2 ρ (1 - x)`. -/
example (ρ x : ℝ) :
    coalescentRate ρ x (2, 0) (1, 0) = 1 / x ∧ coalescentRate ρ x (0, 2) (0, 1) = 1 / (1 - x) ∧
      coalescentRate ρ x (2, 0) (1, 1) = 2 * ρ * (1 - x) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coalescentRate, Nat.choose]

/-- Negative example: two lineages cannot both disappear in one event. -/
example (ρ x : ℝ) : coalescentRate ρ x (2, 0) (0, 0) = 0 := by simp [coalescentRate]

/-- A single lineage recombines out at rate `ρ (1 - x)`. -/
example (ρ : ℝ) : coalescentRate ρ (1 / 4) (1, 0) (0, 1) = 3 / 4 * ρ := by
  rw [(coalescentRate_single ρ _).1]
  ring

/-- Without recombination a lineage never leaves the beneficial background. -/
example (T β : ℝ) (x : ℝ → ℝ) : lineageBeneficialProb 0 T x β = 1 := by
  simp [lineageBeneficialProb]

/-- Negative example: along a path at frequency `0`, a lineage stays with probability
`e^{-ρβ} < 1`. -/
example (T : ℝ) : lineageBeneficialProb 1 T (fun _ => 0) 1 < 1 := by
  simp only [lineageBeneficialProb, mul_zero, intervalIntegral.integral_zero, add_zero, mul_one]
  rw [← exp_zero]
  exact exp_lt_exp.2 (by norm_num)

/-- Along a path fixed at `1`, a lineage stays in the beneficial background. -/
example (ρ T β : ℝ) (hρ : ρ ≠ 0) : lineageBeneficialProb ρ T (fun _ => 1) β = 1 := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) β, HasDerivAt (fun r => exp (ρ * r) / ρ) (exp (ρ * r) * 1) r := by
    intro r _
    have := (((hasDerivAt_id' r).const_mul ρ).exp).div_const ρ
    convert this using 1
    field_simp
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun r : ℝ => exp (ρ * r) * 1).intervalIntegrable _ _)
  simp only [lineageBeneficialProb]
  rw [hI]
  have hk : exp (-(ρ * β)) * exp (ρ * β) = 1 := by rw [← exp_add]; simp
  field_simp
  simp only [mul_zero, exp_zero]
  linear_combination hk

/-- The single-lineage probability starts at `1`. -/
example (ρ T : ℝ) : lineageBeneficialProb ρ T (fun t => t) 0 = 1 :=
  (hasDerivAt_lineageBeneficialProb ρ T continuous_id).1

/-! ### The diffusion conditioned to explode -/

/-- The Gaussian scale function vanishes at `0` and is at most `x` for `x ≥ 0`. -/
example : explosionScale 0 = 0 ∧ explosionScale 1 ≤ 1 := by
  refine ⟨by simp [explosionScale], ?_⟩
  have := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((by fun_prop : Continuous fun ξ : ℝ => exp (-ξ ^ 2)).intervalIntegrable 0 1)
    (intervalIntegrable_const (c := (1 : ℝ))) fun ξ _ => by
      rw [exp_le_one_iff]; nlinarith [sq_nonneg ξ]
  simpa [explosionScale] using this

/-- The Gaussian scale function tends to `√π / 2`. -/
example : Tendsto explosionScale atTop (𝓝 (√π / 2)) := tendsto_explosionScale

/-- Negative example: the Green function vanishes at `ξ = 0`, where `S^Y(0) = 0`. -/
example : explosionGreen 0 0 = 0 := by simp [explosionGreen, explosionScale]

/-- Above the starting point the Green function does not depend on it. -/
example (x ξ : ℝ) (h : x ≤ ξ) (h0 : 0 ≤ ξ) : explosionGreen x ξ = explosionGreen 0 ξ := by
  simp [explosionGreen, h, h0]

/-- The Green integral of `Y*` is nonnegative. -/
example : 0 ≤ meanExplosionTime := by
  refine setIntegral_nonneg measurableSet_Ioi fun ξ hξ => ?_
  have hξ' : (0 : ℝ) < ξ := hξ
  have hS : 0 ≤ explosionScale ξ :=
    intervalIntegral.integral_nonneg hξ'.le fun _ _ => (exp_pos _).le
  have hT : 0 ≤ ∫ η in Ioi ξ, exp (-η ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => (exp_pos _).le
  simp only [explosionGreen, hξ'.le, ↓reduceIte]
  positivity

/-- The explosion drift is `1` at `0`. -/
example : explosionDrift 0 = 1 := by simp [explosionDrift]

/-- Negative example: away from `0` the explosion drift exceeds `y²`. -/
example : explosionDrift 1 ≠ 1 := by
  have hS : 0 < explosionScale 1 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((by fun_prop : Continuous fun ξ : ℝ => exp (-ξ ^ 2)).intervalIntegrable _ _)
      (fun _ _ => exp_pos _) one_pos
  have : 0 < 1 * exp (-1 ^ 2) / explosionScale 1 := by positivity
  simp only [explosionDrift, one_ne_zero, ↓reduceIte, one_pow]
  intro h
  simp only [one_pow] at this
  linarith

/-- Test functions vanish at `∞` and agree with `f` at finite points. -/
example (f : ℝ → ℝ) : extendTest f ⊤ = 0 ∧ extendTest f 2 = f 2 := by
  refine ⟨by simp [extendTest], ?_⟩
  simp [extendTest]

/-- A process sitting at `∞` solves the martingale problem for `Y*`. -/
example : IsExplodingSolution (⊤ : Filtration ℝ≥0 (⊤ : MeasurableSpace Unit))
    (Measure.dirac ()) (fun _ _ => (⊤ : ℝ≥0∞)) := by
  refine ⟨fun _ => continuous_const, fun _ => stronglyMeasurable_const,
    fun _ _ _ _ _ => rfl, fun f _ _ => ?_⟩
  have hz : (fun (t : ℝ≥0) (_ : Unit) => extendTest f ⊤ - extendTest f ⊤ -
      ∫ s in (0 : ℝ)..(t : ℝ),
        extendTest (diffusionGenerator explosionDrift (fun y => y) f) ⊤) = 0 := by
    funext t ω
    simp [extendTest]
  rw [hz]
  exact martingale_zero (E := ℝ) _ _

/-- Negative example: `Y*` cannot stay at `0`, where its drift is `1`. -/
example : ¬ IsExplodingSolution (⊤ : Filtration ℝ≥0 (⊤ : MeasurableSpace Unit))
    (Measure.dirac ()) (fun _ _ => (0 : ℝ≥0∞)) := by
  rintro ⟨-, -, -, hm⟩
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set f : ℝ → ℝ := fun y => y * φ y with hf
  have hfd : ContDiff ℝ 2 f := contDiff_id.mul φ.contDiff
  have hfc : HasCompactSupport f := φ.hasCompactSupport.mul_left
  have hloc : f =ᶠ[𝓝 0] id := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with y hy
    simp [hf, φ.one_of_mem_closedBall hy]
  have hd : deriv f 0 = 1 := by rw [hloc.deriv_eq]; simp
  have hgen : diffusionGenerator explosionDrift (fun y => y) f 0 = 1 := by
    simp [diffusionGenerator, hd, explosionDrift]
  have h := hm f hfd hfc
  refine not_martingale_linear 1 one_ne_zero ?_
  convert h using 2 with t ω
  simp [extendTest, hgen]

/-- A path exploding at time `1` has explosion time `1`; a path at `∞` from the start has `0`. -/
example : explosionTime (fun (t : ℝ≥0) (_ : Unit) => if 1 ≤ t then (⊤ : ℝ≥0∞) else 0) () = 1 ∧
    explosionTime (fun (_ : ℝ≥0) (_ : Unit) => (⊤ : ℝ≥0∞)) () = 0 := by
  constructor
  · have hs : {t : ℝ≥0 | (if 1 ≤ t then (⊤ : ℝ≥0∞) else 0) = ⊤} = Ici 1 := by
      ext t
      by_cases ht : 1 ≤ t <;> simp [ht]
    simp only [explosionTime, hs, csInf_Ici]
  · simp [explosionTime]

/-! ### Catalan's constant -/

/-- `8 / 9 ≤ c_cat ≤ 1`. -/
example : Real.catalanConstant ∈ Icc (8 / 9 : ℝ) 1 := catalanConstant_mem_Icc

/-- Negative example: `c_cat ≠ 1`, since `c_cat ≤ 1 - 1 / 9 + 1 / 25`. -/
example : Real.catalanConstant ≠ 1 := by
  set f : ℕ → ℝ := fun k => 1 / (2 * (k : ℝ) + 1) ^ 2 with hf
  have hfa : Antitone f := by
    intro a b hab
    simp only [hf]
    apply one_div_le_one_div_of_le (by positivity)
    have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith
  have hl : Tendsto (fun n => ∑ i ∈ Finset.range n, (-1) ^ i * f i) atTop
      (𝓝 Real.catalanConstant) := by
    refine Real.hasSum_catalanConstant.tendsto_sum_nat.congr fun n =>
      Finset.sum_congr rfl fun i _ => ?_
    simp only [hf]
    ring
  have h := hfa.tendsto_le_alternating_series hl 1
  simp only [hf, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  intro h1
  linarith

/-! ### Discriminating bounds -/

/-- Negative example: the neutral mean conditioned fixation time is not `1`. -/
example : sweepMeanTime 0 (1 / 2) ≠ 1 := by
  rw [sweepMeanTime_neutral]
  norm_num

/-- Without selection, for `ξ ∈ (0, 1)` and `η ∈ [0, ξ]`,
`G*(ξ, η) = 2 (1 - ξ) η / ((1 - η) ξ)`. -/
theorem sweepGreen_neutral_upper (h : ℝ) {ξ η : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1)
    (hη : η ∈ Icc 0 ξ) : sweepGreen 0 h ξ η = 2 * (1 - ξ) * η / ((1 - η) * ξ) := by
  have hξ0 : ξ ≠ 0 := hξ.1.ne'
  have hξ1 : 1 - ξ ≠ 0 := (sub_pos.2 hξ.2).ne'
  rcases eq_or_lt_of_le hη.2 with he | hlt
  · rw [he]
    simp only [sweepGreen, le_rfl, ↓reduceIte, sweepScale_neutral, sweepScaleDensity]
    simp only [mul_zero, zero_mul, add_zero, neg_zero, exp_zero, mul_one, one_mul]
    field_simp
  · have hn : ¬ ξ ≤ η := not_le.2 hlt
    simp only [sweepGreen, hn, ↓reduceIte, sweepScale_neutral, sweepScaleDensity]
    simp only [mul_zero, zero_mul, add_zero, neg_zero, exp_zero, mul_one, one_mul]
    rcases eq_or_lt_of_le hη.1 with h0 | hpos
    · rw [← h0]
      simp
    · have hη1 : 1 - η ≠ 0 := (sub_pos.2 (hlt.trans hξ.2)).ne'
      field_simp

/-- Without selection, for `ξ ∈ (0, 1)`, the inner variance integral is
`4 (1 - ξ) / ξ · ∫₀^ξ η / (1 - η) dη`. -/
theorem neutral_inner_eq (h : ℝ) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    ∫ η in (0 : ℝ)..ξ, sweepGreen 0 h 0 ξ * sweepGreen 0 h ξ η =
      4 * (1 - ξ) / ξ * ∫ η in (0 : ℝ)..ξ, η / (1 - η) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun η hη => ?_
  rw [uIcc_of_le hξ.1.le] at hη
  have hξ0 : ξ ≠ 0 := hξ.1.ne'
  have hη1 : 1 - η ≠ 0 := (sub_pos.2 (lt_of_le_of_lt hη.2 hξ.2)).ne'
  rw [sweepGreen_neutral_lower h hξ, sweepGreen_neutral_upper h hξ hη]
  field_simp
  ring

/-- Without selection, for `ξ ∈ [0, 1]`, the inner variance integral lies in
`[2 (1 - ξ) ξ, 2 ξ]`. -/
theorem neutral_inner_bounds (h : ℝ) {ξ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    2 * (1 - ξ) * ξ ≤ ∫ η in (0 : ℝ)..ξ, sweepGreen 0 h 0 ξ * sweepGreen 0 h ξ η ∧
      ∫ η in (0 : ℝ)..ξ, sweepGreen 0 h 0 ξ * sweepGreen 0 h ξ η ≤ 2 * ξ := by
  rcases eq_or_lt_of_le hξ.1 with h0 | hpos
  · rw [← h0]
    simp
  rcases eq_or_lt_of_le hξ.2 with h1 | hlt
  · rw [h1]
    have hg : sweepGreen 0 h 0 1 = 0 := by simp [sweepGreen]
    simp [hg]
  have hξ' : ξ ∈ Ioo (0 : ℝ) 1 := ⟨hpos, hlt⟩
  rw [neutral_inner_eq h hξ']
  have hc : ContinuousOn (fun η : ℝ => η / (1 - η)) (uIcc 0 ξ) := by
    rw [uIcc_of_le hpos.le]
    exact continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun η hη =>
      (sub_pos.2 (lt_of_le_of_lt hη.2 hlt)).ne'
  have hi : IntervalIntegrable (fun η : ℝ => η / (1 - η)) volume 0 ξ := hc.intervalIntegrable
  have hlo : ∫ η in (0 : ℝ)..ξ, η ≤ ∫ η in (0 : ℝ)..ξ, η / (1 - η) :=
    intervalIntegral.integral_mono_on hpos.le (continuous_id.intervalIntegrable 0 ξ) hi
      fun η hη => by
        have h1η : 0 < 1 - η := sub_pos.2 (lt_of_le_of_lt hη.2 hlt)
        rw [le_div_iff₀ h1η]
        nlinarith [hη.1]
  have hup : ∫ η in (0 : ℝ)..ξ, η / (1 - η) ≤ ∫ η in (0 : ℝ)..ξ, η / (1 - ξ) :=
    intervalIntegral.integral_mono_on hpos.le hi
      ((continuous_id.div_const _).intervalIntegrable 0 ξ) fun η hη =>
        div_le_div_of_nonneg_left hη.1 (sub_pos.2 hlt) (by linarith [hη.2])
  rw [integral_id] at hlo
  rw [intervalIntegral.integral_div, integral_id] at hup
  have h1ξ : 0 < 1 - ξ := sub_pos.2 hlt
  have hk : 0 ≤ 4 * (1 - ξ) / ξ := by positivity
  constructor
  · calc 2 * (1 - ξ) * ξ = 4 * (1 - ξ) / ξ * ((ξ ^ 2 - 0 ^ 2) / 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hk
  · calc _ ≤ 4 * (1 - ξ) / ξ * ((ξ ^ 2 - 0 ^ 2) / 2 / (1 - ξ)) :=
          mul_le_mul_of_nonneg_left hup hk
      _ = 2 * ξ := by field_simp; ring

/-- Without selection the inner variance integral is continuous on `(0, 1)`. -/
theorem continuousOn_neutral_inner (h : ℝ) :
    ContinuousOn (fun ξ => ∫ η in (0 : ℝ)..ξ, sweepGreen 0 h 0 ξ * sweepGreen 0 h ξ η)
      (Ioo 0 1) := by
  have hc : ContinuousOn (fun η : ℝ => η / (1 - η)) (Iio 1) :=
    continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun η hη =>
      (sub_pos.2 (mem_Iio.1 hη)).ne'
  have hI : ContinuousOn (fun ξ : ℝ => ∫ η in (0 : ℝ)..ξ, η / (1 - η)) (Ioo 0 1) := by
    intro ξ hξ
    have hint : IntervalIntegrable (fun η : ℝ => η / (1 - η)) volume 0 ξ := by
      refine ContinuousOn.intervalIntegrable (hc.mono ?_)
      rw [uIcc_of_le hξ.1.le]
      exact fun η hη => lt_of_le_of_lt hη.2 hξ.2
    have hd := intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Iio hc ξ hξ.2)
      (hc.continuousAt (Iio_mem_nhds hξ.2))
    exact hd.continuousAt.continuousWithinAt
  have hF : ContinuousOn (fun ξ : ℝ => 4 * (1 - ξ) / ξ * ∫ η in (0 : ℝ)..ξ, η / (1 - η))
      (Ioo 0 1) :=
    ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div continuousOn_id
      fun ξ (hξ : ξ ∈ Ioo (0 : ℝ) 1) => hξ.1.ne').mul hI
  exact hF.congr fun ξ hξ => neutral_inner_eq h hξ

/-- Without selection `2 / 3 ≤ sweepTimeVariance 0 h ≤ 2`. -/
example (h : ℝ) : 2 / 3 ≤ sweepTimeVariance 0 h ∧ sweepTimeVariance 0 h ≤ 2 := by
  have hb := fun ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) => neutral_inner_bounds h hξ
  have hFi : IntervalIntegrable
      (fun ξ => ∫ η in (0 : ℝ)..ξ, sweepGreen 0 h 0 ξ * sweepGreen 0 h ξ η) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    refine Integrable.mono'
      ((continuous_const (y := (2 : ℝ))).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((continuousOn_neutral_inner h).aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun ξ hξ => ?_)
    obtain ⟨h1, h2⟩ := hb ξ (Ioo_subset_Icc_self hξ)
    have h3 : 0 ≤ 2 * (1 - ξ) * ξ := by nlinarith [hξ.1, hξ.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (h3.trans h1)]
    linarith [hξ.2]
  have hlo : ∫ ξ in (0 : ℝ)..1, 2 * (1 - ξ) * ξ ≤
      ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..ξ, sweepGreen 0 h 0 ξ * sweepGreen 0 h ξ η :=
    intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun ξ : ℝ => 2 * (1 - ξ) * ξ).intervalIntegrable 0 1) hFi
      fun ξ hξ => (hb ξ hξ).1
  have hup : ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..ξ, sweepGreen 0 h 0 ξ * sweepGreen 0 h ξ η ≤
      ∫ ξ in (0 : ℝ)..1, 2 * ξ :=
    intervalIntegral.integral_mono_on zero_le_one hFi
      ((by fun_prop : Continuous fun ξ : ℝ => 2 * ξ).intervalIntegrable 0 1)
      fun ξ hξ => (hb ξ hξ).2
  have v1 : ∫ ξ in (0 : ℝ)..1, 2 * (1 - ξ) * ξ = 1 / 3 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 2 - 2 / 3 * x ^ 3)
        (2 * (1 - x) * x) x := by
      intro x _
      have := (hasDerivAt_pow 2 x).sub ((hasDerivAt_pow 3 x).const_mul (2 / 3))
      convert this using 1
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun ξ : ℝ => 2 * (1 - ξ) * ξ).intervalIntegrable 0 1)]
    norm_num
  have v2 : ∫ ξ in (0 : ℝ)..1, 2 * ξ = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  rw [v1] at hlo
  rw [v2] at hup
  simp only [sweepTimeVariance]
  constructor <;> linarith

/-- The Gaussian `exp (-η²)` is integrable on every set. -/
theorem integrableOn_gauss (s : Set ℝ) : IntegrableOn (fun η : ℝ => exp (-η ^ 2)) s := by
  have := integrable_exp_neg_mul_sq (b := 1) one_pos
  simp only [neg_mul, one_mul] at this
  exact this.integrableOn

/-- For `ξ ≥ 0` the Gaussian tail is `√π / 2 - S^Y(ξ)`. -/
theorem gaussTail_eq {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∫ η in Ioi ξ, exp (-η ^ 2) = √π / 2 - explosionScale ξ := by
  have hdis : Disjoint (Ioc 0 ξ) (Ioi ξ) :=
    disjoint_left.2 fun x hx1 hx2 => absurd hx1.2 (not_le.2 hx2)
  have hu := setIntegral_union hdis measurableSet_Ioi (integrableOn_gauss _) (integrableOn_gauss _)
  rw [Ioc_union_Ioi_eq_Ioi hξ] at hu
  have hval : ∫ η in Ioi (0 : ℝ), exp (-η ^ 2) = √π / 2 := by
    have := integral_gaussian_Ioi 1
    simpa using this
  rw [explosionScale, intervalIntegral.integral_of_le hξ]
  linarith

/-- For `ξ ≥ 0`, `0 ≤ S^Y(ξ) ≤ ξ` and `S^Y(ξ) ≤ √π / 2`. -/
theorem explosionScale_bounds {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 ≤ explosionScale ξ ∧ explosionScale ξ ≤ ξ ∧ explosionScale ξ ≤ √π / 2 := by
  refine ⟨intervalIntegral.integral_nonneg hξ fun _ _ => (exp_pos _).le, ?_, ?_⟩
  · have := intervalIntegral.integral_mono_on hξ
      ((by fun_prop : Continuous fun η : ℝ => exp (-η ^ 2)).intervalIntegrable 0 ξ)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) fun η _ => by
        rw [exp_le_one_iff]
        nlinarith [sq_nonneg η]
    simpa [explosionScale] using this
  · have h1 := gaussTail_eq hξ
    have h2 : 0 ≤ ∫ η in Ioi ξ, exp (-η ^ 2) :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ => (exp_pos _).le
    linarith

/-- For `ξ > 0` the Gaussian tail is at most `exp (-ξ²) / (2 ξ)`. -/
theorem gaussTail_le {ξ : ℝ} (hξ : 0 < ξ) :
    ∫ η in Ioi ξ, exp (-η ^ 2) ≤ exp (-ξ ^ 2) / (2 * ξ) := by
  have hd : ∀ x ∈ Ici ξ, HasDerivAt (fun η : ℝ => -exp (-η ^ 2) / 2) (x * exp (-x ^ 2)) x := by
    intro x _
    have h2 : HasDerivAt (fun η : ℝ => η ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have := ((h2.fun_neg).exp.fun_neg).div_const 2
    convert this using 1
    ring
  have hlim : Tendsto (fun η : ℝ => -exp (-η ^ 2) / 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun η : ℝ => exp (-η ^ 2)) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
    simpa using (h0.neg).div_const 2
  have hint := integrableOn_Ioi_deriv_of_nonneg' hd
    (fun x hx => mul_nonneg (hξ.le.trans (le_of_lt hx)) (exp_pos _).le) hlim
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  have hmono : ∫ η in Ioi ξ, exp (-η ^ 2) ≤ ∫ η in Ioi ξ, 1 / ξ * (η * exp (-η ^ 2)) := by
    refine setIntegral_mono_on (integrableOn_gauss _) (hint.const_mul _) measurableSet_Ioi
      fun η hη => ?_
    have h1 : 1 ≤ 1 / ξ * η := by
      rw [one_div, inv_mul_eq_div, one_le_div hξ]
      exact le_of_lt hη
    calc exp (-η ^ 2) = 1 * exp (-η ^ 2) := (one_mul _).symm
      _ ≤ 1 / ξ * η * exp (-η ^ 2) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = 1 / ξ * (η * exp (-η ^ 2)) := by ring
  rw [integral_const_mul, hval] at hmono
  calc _ ≤ _ := hmono
    _ = exp (-ξ ^ 2) / (2 * ξ) := by field_simp; ring

/-- For `ξ > 0`, `G^{Y,*}(0, ξ)` written with the Gaussian tail. -/
theorem explosionGreen_zero_of_pos {ξ : ℝ} (hξ : 0 < ξ) :
    explosionGreen 0 ξ =
      4 / √π * ((∫ η in Ioi ξ, exp (-η ^ 2)) * explosionScale ξ) / (ξ * exp (-ξ ^ 2)) := by
  simp only [explosionGreen, hξ.le, ↓reduceIte]

/-- The Gaussian scale function is continuous. -/
theorem continuous_explosionScale : Continuous explosionScale := by
  have hc : Continuous fun η : ℝ => exp (-η ^ 2) := by fun_prop
  exact continuous_iff_continuousAt.2 fun x =>
    (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt

/-- `G^{Y,*}(0, ·)` is continuous on `(0, ∞)`. -/
theorem continuousOn_explosionGreen_zero : ContinuousOn (explosionGreen 0) (Ioi 0) := by
  have hS := continuous_explosionScale
  have hA : ContinuousOn (fun ξ : ℝ => 4 / √π * ((√π / 2 - explosionScale ξ) * explosionScale ξ) /
      (ξ * exp (-ξ ^ 2))) (Ioi 0) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun ξ hξ =>
      mul_ne_zero (ne_of_gt (mem_Ioi.1 hξ)) (exp_pos _).ne'
  refine hA.congr fun ξ hξ => ?_
  rw [explosionGreen_zero_of_pos (mem_Ioi.1 hξ), gaussTail_eq (le_of_lt (mem_Ioi.1 hξ))]

/-- `G^{Y,*}(0, ξ) ≥ 0` for `ξ > 0`. -/
theorem explosionGreen_zero_nonneg {ξ : ℝ} (hξ : 0 < ξ) : 0 ≤ explosionGreen 0 ξ := by
  have hT : 0 ≤ ∫ η in Ioi ξ, exp (-η ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => (exp_pos _).le
  rw [explosionGreen_zero_of_pos hξ]
  exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg hT (explosionScale_bounds hξ.le).1))
    (mul_pos hξ (exp_pos _)).le

/-- `0 < meanExplosionTime ≤ 4`. -/
example : 0 < meanExplosionTime ∧ meanExplosionTime ≤ 4 := by
  have hcont := continuousOn_explosionGreen_zero
  have hsq : 1 < √π := by
    rw [Real.lt_sqrt zero_le_one]
    linarith [Real.two_le_pi]
  have hb1 : ∀ ξ ∈ Ioc (0 : ℝ) (1 / 2), explosionGreen 0 ξ ≤ 4 := by
    intro ξ hξ
    obtain ⟨h0, h1, h2⟩ := explosionScale_bounds hξ.1.le
    have hE : 3 / 4 ≤ exp (-ξ ^ 2) := by
      have := add_one_le_exp (-ξ ^ 2)
      nlinarith [hξ.1, hξ.2]
    have hp : 0 < √π := by positivity
    rw [explosionGreen_zero_of_pos hξ.1, gaussTail_eq hξ.1.le,
      div_le_iff₀ (mul_pos hξ.1 (exp_pos _))]
    have hk : (√π / 2 - explosionScale ξ) * explosionScale ξ ≤ √π / 2 * ξ := by nlinarith
    calc 4 / √π * ((√π / 2 - explosionScale ξ) * explosionScale ξ) ≤ 4 / √π * (√π / 2 * ξ) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 2 * ξ := by field_simp; ring
      _ ≤ 4 * (ξ * exp (-ξ ^ 2)) := by nlinarith [hξ.1]
  have hb2 : ∀ ξ ∈ Ioi (1 / 2 : ℝ), explosionGreen 0 ξ ≤ ξ ^ (-2 : ℝ) := by
    intro ξ hξ
    have hξ0 : 0 < ξ := lt_trans (by norm_num) (mem_Ioi.1 hξ)
    obtain ⟨h0, -, h2⟩ := explosionScale_bounds hξ0.le
    have hT := gaussTail_le hξ0
    rw [explosionGreen_zero_of_pos hξ0, Real.rpow_neg hξ0.le, Real.rpow_two,
      div_le_iff₀ (mul_pos hξ0 (exp_pos _))]
    have hk : (∫ η in Ioi ξ, exp (-η ^ 2)) * explosionScale ξ ≤
        exp (-ξ ^ 2) / (2 * ξ) * (√π / 2) :=
      mul_le_mul hT h2 h0 (div_nonneg (exp_pos _).le (by linarith))
    calc 4 / √π * ((∫ η in Ioi ξ, exp (-η ^ 2)) * explosionScale ξ) ≤
          4 / √π * (exp (-ξ ^ 2) / (2 * ξ) * (√π / 2)) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = (ξ ^ 2)⁻¹ * (ξ * exp (-ξ ^ 2)) := by field_simp; ring
  have hm1 : AEStronglyMeasurable (explosionGreen 0) (volume.restrict (Ioc 0 (1 / 2))) :=
    (hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  have hm2 : AEStronglyMeasurable (explosionGreen 0) (volume.restrict (Ioi (1 / 2))) :=
    (hcont.mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi
  have hc4 : IntegrableOn (fun _ : ℝ => (4 : ℝ)) (Ioc 0 (1 / 2)) :=
    (continuous_const (y := (4 : ℝ))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hr : IntegrableOn (fun ξ : ℝ => ξ ^ (-2 : ℝ)) (Ioi (1 / 2)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hi1 : IntegrableOn (explosionGreen 0) (Ioc 0 (1 / 2)) := by
    refine Integrable.mono' hc4 hm1 ((ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun ξ hξ => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (explosionGreen_zero_nonneg hξ.1)]
    exact hb1 ξ hξ
  have hi2 : IntegrableOn (explosionGreen 0) (Ioi (1 / 2)) := by
    refine Integrable.mono' hr hm2 ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun ξ hξ => ?_))
    rw [Real.norm_eq_abs,
      abs_of_nonneg (explosionGreen_zero_nonneg (lt_trans (by norm_num) (mem_Ioi.1 hξ)))]
    exact hb2 ξ hξ
  have hdis : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioi (1 / 2)) :=
    disjoint_left.2 fun x hx1 hx2 => absurd hx1.2 (not_le.2 hx2)
  have hsplit : meanExplosionTime =
      (∫ ξ in Ioc 0 (1 / 2), explosionGreen 0 ξ) + ∫ ξ in Ioi (1 / 2), explosionGreen 0 ξ := by
    rw [meanExplosionTime, ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact setIntegral_union hdis measurableSet_Ioi hi1 hi2
  have hI1 : ∫ ξ in Ioc 0 (1 / 2), explosionGreen 0 ξ ≤ 2 := by
    have := setIntegral_mono_on hi1 hc4 measurableSet_Ioc hb1
    have h4 : ∫ _ in Ioc (0 : ℝ) (1 / 2), (4 : ℝ) = 2 := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    linarith
  have hI2 : ∫ ξ in Ioi (1 / 2), explosionGreen 0 ξ ≤ 2 := by
    have := setIntegral_mono_on hi2 hr measurableSet_Ioi hb2
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)] at this
    norm_num [Real.rpow_neg_one] at this
    linarith
  have hI1pos : 0 < ∫ ξ in Ioc 0 (1 / 2), explosionGreen 0 ξ := by
    rw [← intervalIntegral.integral_of_le (by norm_num)]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 hi1)
      (fun ξ hξ => ?_) (by norm_num)
    obtain ⟨_, h1, _⟩ := explosionScale_bounds hξ.1.le
    have hS : 0 < explosionScale ξ :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        ((by fun_prop : Continuous fun η : ℝ => exp (-η ^ 2)).intervalIntegrable _ _)
        (fun _ _ => exp_pos _) hξ.1
    have hT : 0 < √π / 2 - explosionScale ξ := by linarith [hξ.2]
    rw [explosionGreen_zero_of_pos hξ.1, gaussTail_eq hξ.1.le]
    exact div_pos (mul_pos (by positivity) (mul_pos hT hS)) (mul_pos hξ.1 (exp_pos _))
  have hI2nn : 0 ≤ ∫ ξ in Ioi (1 / 2), explosionGreen 0 ξ :=
    setIntegral_nonneg measurableSet_Ioi fun ξ hξ =>
      explosionGreen_zero_nonneg (lt_trans (by norm_num) (mem_Ioi.1 hξ))
  rw [hsplit]
  constructor <;> linarith

/-- Negative example: `S^Y(1) < 1`. -/
example : explosionScale 1 < 1 := by
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun ξ : ℝ => exp (-ξ ^ 2)) (g := fun _ => (1 : ℝ)) zero_lt_one
    (by fun_prop) continuousOn_const
    (fun ξ _ => by
      show exp (-ξ ^ 2) ≤ 1
      rw [exp_le_one_iff]
      nlinarith [sq_nonneg ξ])
    ⟨1, ⟨zero_le_one, le_rfl⟩, by
      show exp (-(1 : ℝ) ^ 2) < 1
      rw [← exp_zero]
      exact exp_lt_exp.2 (by norm_num)⟩
  simpa [explosionScale] using h

/-- `0 < G^{Y,*}(0, 1)`. -/
example : 0 < explosionGreen 0 1 := by
  have hT : 0 < ∫ η in Ioi (1 : ℝ), exp (-η ^ 2) := by
    have hpos : 0 < ∫ η in (1 : ℝ)..2, exp (-η ^ 2) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        ((by fun_prop : Continuous fun η : ℝ => exp (-η ^ 2)).intervalIntegrable _ _)
        (fun _ _ => exp_pos _) one_lt_two
    rw [intervalIntegral.integral_of_le one_le_two] at hpos
    have hmono : ∫ η in Ioc (1 : ℝ) 2, exp (-η ^ 2) ≤ ∫ η in Ioi (1 : ℝ), exp (-η ^ 2) :=
      setIntegral_mono_set (integrableOn_gauss _)
        ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun _ _ => (exp_pos _).le))
        (ae_of_all _ Ioc_subset_Ioi_self)
    linarith
  have hS : 0 < explosionScale 1 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((by fun_prop : Continuous fun η : ℝ => exp (-η ^ 2)).intervalIntegrable _ _)
      (fun _ _ => exp_pos _) one_pos
  rw [explosionGreen_zero_of_pos one_pos]
  exact div_pos (mul_pos (by positivity) (mul_pos hT hS)) (mul_pos one_pos (exp_pos _))

end DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweep
