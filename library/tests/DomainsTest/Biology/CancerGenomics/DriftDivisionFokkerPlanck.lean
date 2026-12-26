/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases

/-! Tests for the drift–division Fokker–Planck model: a daughter-trait density with independent
exponential daughters (non-vacuity of `DaughterDensity`), whose cycle-length law is the
exponential law and whose extinction threshold is therefore `1`, which satisfies the decay bound
(3.21) with `b = 144`, `β = 3` (non-vacuity of the hypotheses of the well-posedness theorem);
the honesty and stability thresholds for these constants; the factor `2` of the division inflow
on a configuration of two cells; the drift `∑ ∂ᵢ` of the total trait; an explicit death inflow;
an explicit weight; and the density concentrated on the empty configuration, which has mass `1`
for the Lebesgue–Poisson measure, is an initial density in the domain for every death rate, is
mapped to `0` by the generator (so it lies in its graph with image `0` and the constant path at
it is a classical solution), and has weighted norm `1` and expected number of cells `0`. -/

public section

namespace DomainsTest.Biology.CancerGenomics.DriftDivisionFokkerPlanck

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.CancerGenomics.DriftDivisionThreshold
open Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

/-! ### Independent exponential daughters -/

/-- Independent exponential daughters of rate `1`: `G(y, z) = e^{-y} e^{-z}` on `[0, ∞)²`. -/
noncomputable def expProduct : DaughterDensity where
  density y z := exponentialPDFReal 1 y * exponentialPDFReal 1 z
  nonneg y z :=
    mul_nonneg (exponentialPDFReal_nonneg one_pos y) (exponentialPDFReal_nonneg one_pos z)
  measurable := by
    change Measurable fun p : ℝ × ℝ => exponentialPDFReal 1 p.1 * exponentialPDFReal 1 p.2
    fun_prop
  symm _ _ := mul_comm _ _
  eq_zero_of_neg y z h := by
    rcases h with h | h <;> simp [exponentialPDFReal, gammaPDFReal, not_le.2 h]
  lintegral_eq_one := by
    simp_rw [ENNReal.ofReal_mul (exponentialPDFReal_nonneg one_pos _)]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      lintegral_prod_mul (measurable_exponentialPDFReal 1).ennreal_ofReal.aemeasurable
        (measurable_exponentialPDFReal 1).ennreal_ofReal.aemeasurable]
    change (∫⁻ x, exponentialPDF 1 x) * ∫⁻ x, exponentialPDF 1 x = 1
    rw [lintegral_exponentialPDF_eq_one one_pos, one_mul]

/-- The marginal of `expProduct` is the exponential density. -/
lemma expProduct_marginal (y : ℝ) : expProduct.marginal y = exponentialPDFReal 1 y := by
  have h1 : ∫ z, exponentialPDFReal 1 z = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (exponentialPDFReal_nonneg one_pos))
      (measurable_exponentialPDFReal 1).aestronglyMeasurable]
    change (∫⁻ x, exponentialPDF 1 x).toReal = 1
    rw [lintegral_exponentialPDF_eq_one one_pos, ENNReal.toReal_one]
  change ∫ z, exponentialPDFReal 1 y * exponentialPDFReal 1 z = _
  rw [integral_const_mul, h1, mul_one]

/-- The cycle-length law of `expProduct` is the exponential law of rate `1`. -/
lemma expProduct_cycleLaw : expProduct.cycleLaw = expMeasure 1 := by
  rw [DaughterDensity.cycleLaw]
  simp_rw [expProduct_marginal]
  rfl

/-- Its extinction threshold is the exponential rate, `m_* = 1`. -/
example : expProduct.extinctionThreshold = 1 := by
  rw [DaughterDensity.extinctionThreshold, expProduct_cycleLaw,
    (extinctionThreshold_expMeasure one_pos).2]

private lemma pow_four_le_exp {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 24 * ((1 + y) ^ 4)⁻¹ := by
  have h := Real.sum_le_exp_of_nonneg hy 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos y) (by positivity)]
  nlinarith [sq_nonneg y, pow_nonneg hy 3]

private lemma pow_three_le_exp {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 6 * ((1 + y) ^ 3)⁻¹ := by
  have h := Real.sum_le_exp_of_nonneg hy 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos y) (by positivity)]
  nlinarith [sq_nonneg y]

private lemma rpow_four {y : ℝ} (hy : 0 ≤ y) : (1 + y) ^ (-((3 : ℝ) + 1)) = ((1 + y) ^ 4)⁻¹ := by
  rw [Real.rpow_neg (by linarith), show (3 : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

private lemma rpow_three {y : ℝ} (hy : 0 ≤ y) : (1 + y) ^ (-(3 : ℝ)) = ((1 + y) ^ 3)⁻¹ := by
  rw [Real.rpow_neg (by linarith), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `expProduct` satisfies the decay bound (3.21) with `b = 144` and `β = 3`, so the hypotheses
of the well-posedness theorem can be met. -/
example : expProduct.DecayBound 144 3 := by
  intro y z hy hz
  have hey : exponentialPDFReal 1 y = Real.exp (-y) := by
    simp [exponentialPDFReal, gammaPDFReal, hy]
  have hez : exponentialPDFReal 1 z = Real.exp (-z) := by
    simp [exponentialPDFReal, gammaPDFReal, hz]
  change exponentialPDFReal 1 y * exponentialPDFReal 1 z ≤ _
  rw [hey, hez, rpow_four hy, rpow_three hz, rpow_three hy, rpow_four hz]
  have h1 := pow_four_le_exp hy
  have h2 := pow_three_le_exp hz
  have hA : 0 ≤ ((1 + y) ^ 3)⁻¹ * ((1 + z) ^ 4)⁻¹ := by positivity
  calc Real.exp (-y) * Real.exp (-z) ≤ (24 * ((1 + y) ^ 4)⁻¹) * (6 * ((1 + z) ^ 3)⁻¹) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ ≤ 144 * (((1 + y) ^ 4)⁻¹ * ((1 + z) ^ 3)⁻¹ + ((1 + y) ^ 3)⁻¹ * ((1 + z) ^ 4)⁻¹) := by
        nlinarith

/-! ### Thresholds -/

/-- `m₀ = (β - 1)(b - β)/(2β - 5) = 2 · 141 / 1 = 282` for `b = 144 > β = 3`. -/
example : honestyThreshold 144 3 = 282 := by
  norm_num [honestyThreshold]

/-- `m₀ = 0` when `b ≤ β`. -/
example : honestyThreshold 2 3 = 0 := by
  norm_num [honestyThreshold]

/-- `m₁ = max {m₀, m_*} = max {282, 1}` for `expProduct`. -/
example : stabilityThreshold expProduct 144 3 = 282 := by
  rw [stabilityThreshold, DaughterDensity.extinctionThreshold, expProduct_cycleLaw,
    (extinctionThreshold_expMeasure one_pos).2]
  norm_num [honestyThreshold]

/-! ### The terms of the generator -/

/-- On two cells with traits `a` and `b`, the division inflow is
`2 ∑_{{x,y} ⊂ γ} G(x, y) u(γ \ {x, y} ∪ 0) = (G(a, b) + G(b, a)) u({0})`. -/
example (G : ℝ → ℝ → ℝ) (u : LabelledConfig → ℝ) (a b : ℝ) :
    divisionInflow G u ⟨2, ![a, b]⟩ = (G a b + G b a) * u ⟨1, ![0]⟩ := by
  have h : ∀ v : Fin 0 → ℝ, (Fin.cons 0 v : Fin 1 → ℝ) = ![0] := fun v => by
    ext i
    fin_cases i
    rfl
  simp [divisionInflow, Fin.sum_univ_two, Fin.removeNth, h, add_mul]

/-- There is no division inflow into a configuration of one cell. -/
example (G : ℝ → ℝ → ℝ) (u : LabelledConfig → ℝ) (a : ℝ) :
    divisionInflow G u ⟨1, ![a]⟩ = 0 := rfl

/-- The drift of the total trait `∑ xᵢ` is the number of cells: `D` is the forward drift `∑ ∂ᵢ`,
so `D (∑ xᵢ) = ∑ ∂ᵢ (∑ xⱼ) = n`. -/
example (n : ℕ) (x : Fin n → ℝ) : drift (fun γ => ∑ i, γ.2 i) ⟨n, x⟩ = n := by
  have h : ∀ i : Fin n, partialDeriv (fun γ => ∑ i, γ.2 i) n i x = 1 := by
    intro i
    have hf : (fun s => ∑ j, Function.update x i s j) =
        fun s => s + ∑ j ∈ Finset.univ \ {i}, x j := by
      funext s
      rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
    simp only [partialDeriv]
    rw [hf, deriv_add_const, deriv_id'']
  simp [drift, h]

/-- The density equal to `e^{-x}` on configurations of one cell with trait `x`, and to `0` on
all other configurations. -/
noncomputable def oneCellExp : LabelledConfig → ℝ :=
  fun γ => if γ.1 = 1 then Real.exp (-∑ i, γ.2 i) else 0

/-- The death inflow of `oneCellExp` into the empty configuration is `∫_0^∞ e^{-x} dx = 1`. -/
example (x : Fin 0 → ℝ) : deathInflow oneCellExp ⟨0, x⟩ = 1 := by
  have h : ∫ a in Ici (0 : ℝ), Real.exp (-a) = 1 := by
    rw [integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi_zero]
  simpa [deathInflow, oneCellExp] using h

/-- The weight of two cells with traits `0` and `1` is `1 + 2σ + (1 + e^{-α})`. -/
example (σ α : ℝ) : weight σ α ⟨2, ![0, 1]⟩ = 2 + 2 * σ + Real.exp (-α) := by
  simp [weight, Fin.sum_univ_two]
  ring

/-! ### The density of the empty configuration -/

/-- The density equal to `1` on the empty configuration and `0` elsewhere. -/
noncomputable def emptyIndicator : LabelledConfig → ℝ := fun γ => if γ.1 = 0 then 1 else 0

lemma measurable_emptyIndicator : Measurable emptyIndicator := by
  have hS : MeasurableSet {γ : LabelledConfig | γ.1 = 0} :=
    MeasurableSpace.measurableSet_iInf.2 fun n =>
      show MeasurableSet (Sigma.mk (β := fun k : ℕ => Fin k → ℝ) n ⁻¹' {γ | γ.1 = 0}) from
        MeasurableSet.const (n = 0)
  exact Measurable.ite hS measurable_const measurable_const

/-- The empty configuration has Lebesgue–Poisson mass `1`. -/
lemma lintegral_emptyIndicator : ∫⁻ γ, ‖emptyIndicator γ‖ₑ ∂lebesguePoisson = 1 := by
  rw [lintegral_lebesguePoisson measurable_emptyIndicator.eNorm,
    tsum_eq_single 0 (fun n hn => by simp [emptyIndicator, hn])]
  have ho : orthant 0 = univ := by
    ext x
    simp [orthant]
  have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
    rw [Measure.volume_pi_eq_dirac]
    exact measure_univ
  simp [emptyIndicator, ho, hv]

lemma memLp_emptyIndicator : MemLp emptyIndicator 1 lebesguePoisson := by
  rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero,
    eLpNorm_one_eq_lintegral_eNorm measurable_emptyIndicator.aestronglyMeasurable,
    lintegral_emptyIndicator]
  exact ENNReal.one_lt_top

/-- The state concentrated on the empty configuration. -/
noncomputable def emptyState : StateSpace := memLp_emptyIndicator.toLp emptyIndicator

/-- `emptyIndicator` represents `emptyState`. -/
lemma coeFn_emptyState : (emptyState : LabelledConfig → ℝ) =ᵐ[lebesguePoisson] emptyIndicator :=
  MemLp.coeFn_toLp _

/-- `emptyIndicator` does not depend on the traits, so its partial derivatives vanish. -/
private lemma partialDeriv_emptyIndicator (n : ℕ) (i : Fin n) :
    partialDeriv emptyIndicator n i = 0 := by
  funext x
  change deriv (fun _ => if n = 0 then (1 : ℝ) else 0) (x i) = 0
  exact deriv_const _ _

/-- `emptyIndicator` is a regular representative of `emptyState`. -/
lemma isRegularRepresentative_emptyIndicator :
    IsRegularRepresentative emptyIndicator emptyState where
  ae_eq := coeFn_emptyState
  symm _ _ _ := rfl
  line n := ae_of_all _ fun x y _ => by simp [emptyIndicator, partialDeriv_emptyIndicator]
  integrable n := by
    rw [partialDeriv_emptyIndicator]
    exact integrable_zero _ _ _
  summable := by simp [partialDeriv_emptyIndicator]

/-- `emptyState` has a finite first moment for every death rate. -/
lemma hasFiniteMoment_emptyState (m : ℝ) : HasFiniteMoment m emptyState := by
  rw [HasFiniteMoment, lintegral_congr_ae (coeFn_emptyState.mono fun γ hγ => by rw [hγ])]
  have : ∀ γ : LabelledConfig,
      ENNReal.ofReal (1 + m * γ.1) * ‖emptyIndicator γ‖ₑ = ‖emptyIndicator γ‖ₑ := by
    rintro ⟨n, x⟩
    by_cases hn : n = 0 <;> simp [emptyIndicator, hn]
  simp_rw [this, lintegral_emptyIndicator]
  exact ENNReal.one_ne_top

/-- The state concentrated on the empty configuration is an initial density in the domain
`D₁⁺(A)` for every death rate, so the well-posedness theorem is not vacuous. -/
example (m : ℝ) : IsInitialDensity m emptyState := by
  refine ⟨⟨⟨emptyIndicator, isRegularRepresentative_emptyIndicator⟩,
    hasFiniteMoment_emptyState m⟩, ?_, ?_⟩
  · filter_upwards [coeFn_emptyState] with γ hγ
    rw [hγ]
    unfold emptyIndicator
    split_ifs <;> norm_num
  · rw [emptyState, Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm
      measurable_emptyIndicator.aestronglyMeasurable, lintegral_emptyIndicator, ENNReal.toReal_one]

/-! ### The generator at the empty configuration -/

/-- The generator maps `emptyIndicator` to `0`: its drift and death inflow vanish, the death
outflow `m |γ| u(γ)` vanishes because `u` vanishes off the empty configuration, and the division
inflow vanishes because `u` vanishes on configurations of at least one cell. -/
lemma generatorApply_emptyIndicator (m : ℝ) : generatorApply expProduct m emptyIndicator = 0 := by
  funext γ
  obtain ⟨n, x⟩ := γ
  have hd : drift emptyIndicator ⟨n, x⟩ = 0 := by
    simp [drift, partialDeriv_emptyIndicator]
  have hi : deathInflow emptyIndicator ⟨n, x⟩ = 0 := by
    simp [deathInflow, emptyIndicator]
  have ho : m * n * emptyIndicator ⟨n, x⟩ = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [emptyIndicator, hn.ne']
  have hv : divisionInflow expProduct.density emptyIndicator ⟨n, x⟩ = 0 := by
    match n, x with
    | 0, _ => rfl
    | 1, _ => rfl
    | k + 2, x => simp [divisionInflow, emptyIndicator]
  simp only [generatorApply, hd, hi, ho, hv, Pi.zero_apply]
  ring

/-- `(emptyState, 0)` lies in the graph of the generator on its domain. -/
lemma emptyState_mem_generatorGraph (m : ℝ) :
    (emptyState, (0 : StateSpace)) ∈ generatorGraph expProduct m :=
  ⟨hasFiniteMoment_emptyState m, emptyIndicator, isRegularRepresentative_emptyIndicator, by
    rw [generatorApply_emptyIndicator]
    exact Lp.coeFn_zero ..⟩

/-- The constant path at `emptyState`, with derivative `0`, is a classical solution. -/
example (m : ℝ) : IsClassicalSolution expProduct m fun _ => emptyState :=
  ⟨fun _ => 0, continuousOn_const, fun _ _ =>
    ⟨hasDerivWithinAt_const _ _ _, subset_closure (emptyState_mem_generatorGraph m)⟩⟩

/-! ### Weighted norm and expected number of cells -/

/-- The weighted norm of `emptyIndicator` is `1`: the weight of the empty configuration is `1`. -/
example (σ α : ℝ) : weightedNorm σ α emptyIndicator = 1 := by
  have h : ∀ γ : LabelledConfig,
      ENNReal.ofReal (weight σ α γ) * ‖emptyIndicator γ‖ₑ = ‖emptyIndicator γ‖ₑ := by
    rintro ⟨_ | n, x⟩
    · simp [weight, emptyIndicator]
    · simp [emptyIndicator]
  rw [weightedNorm]
  simp_rw [h]
  exact lintegral_emptyIndicator

/-- The expected number of cells of `emptyIndicator` is `0`. -/
example : expectedSize emptyIndicator = 0 := by
  have h : ∀ γ : LabelledConfig, (γ.1 : ENNReal) * ‖emptyIndicator γ‖ₑ = 0 := by
    rintro ⟨_ | n, x⟩ <;> simp [emptyIndicator]
  rw [expectedSize]
  simp_rw [h, lintegral_zero]

end DomainsTest.Biology.CancerGenomics.DriftDivisionFokkerPlanck
