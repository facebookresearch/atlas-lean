/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.GronwallIntegral
public import WantedExt.Biology.TimeAveragedFittestTraitWanted
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag

/-! # Varying-infectivity epidemic models with waning immunity and infection memory -/

@[expose] public section

namespace WantedExt.Biology.VaryingInfectivityWaningImmunityWanted

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
open WantedExt.Biology.TimeAveragedFittestTraitWanted (Trait)

/-- The infectivity peak `λ*(e) = sup_{t ≥ 0} λ(e, t)` of the profile with mark `e`, for a profile
bounded above on `[0, ∞)`; for a profile unbounded above the value is `0`. `HasIntegrableProfiles`
requires almost surely bounded profiles. -/
noncomputable def infectivityPeak {E : Type*} (lam : E → ℝ → ℝ) (e : E) : ℝ :=
  sSup (lam e '' Ici 0)

/-- A measure `μ` on profile marks `e` whose profiles `λ(e, ·)` and `γ(e, ·)` are jointly
measurable in `(e, t)` and, for `μ`-almost every `e`, càdlàg on `[0, ∞)` with nonnegative
infectivity, susceptibility in `[0, 1]`, infectivity ending before susceptibility starts
(`γ(e, s) > 0` and `λ(e, t) > 0` imply `t ≤ s`), and infectivity bounded above; and whose
infectivity peak `λ*` is `μ`-integrable. The ordered-support condition also covers profiles whose
positive support is empty. -/
def HasIntegrableProfiles {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (lam γ : E → ℝ → ℝ) : Prop :=
  Measurable (fun p : E × ℝ => lam p.1 p.2) ∧
  Measurable (fun p : E × ℝ => γ p.1 p.2) ∧
  (∀ᵐ e ∂μ,
    IsCadlag (fun t : ℝ≥0 => lam e t) ∧ IsCadlag (fun t : ℝ≥0 => γ e t) ∧
    (∀ t ≥ 0, 0 ≤ lam e t ∧ γ e t ∈ Icc 0 1) ∧
    (∀ s ≥ 0, ∀ t ≥ 0, 0 < γ e s → 0 < lam e t → t ≤ s) ∧
    BddAbove (lam e '' Ici 0)) ∧
  Integrable (infectivityPeak lam) μ

/-- The population susceptibility and force of infection at time `t` for `N` individuals: the
averages `(1/N) ∑_k γ(e_k, t - τ_k)` and `(1/N) ∑_k λ(e_k, t - τ_k)`, where, for individual `k`,
`e_k` is the profile mark of its current infection, the one numbered `B_k(t)`, and `τ_k` is the
time of that infection. In `IsEpidemic`, `B` counts infections since time zero, the infection
times start at `τ_{k,0} = 0` and `τ_{k,i}` for `i > 0` is the time of infection `i`, possibly
infinite; the initial profile includes any infection age already present at time zero. -/
noncomputable def populationState {Ω E : Type*} (lam γ : E → ℝ → ℝ)
    (marks : ℕ → ℕ → Ω → E × ℝ)
    (B : (N : ℕ) → Fin N → Ω → ℝ → ℕ)
    (τ : (N : ℕ) → Fin N → ℕ → Ω → ℝ≥0∞) (N : ℕ) (ω : Ω) (t : ℝ) : ℝ × ℝ :=
  ((∑ k : Fin N, γ (marks k.val (B N k ω t) ω).1
      (t - (τ N k (B N k ω t) ω).toReal)) / N,
   (∑ k : Fin N, lam (marks k.val (B N k ω t) ω).1
      (t - (τ N k (B N k ω t) ω).toReal)) / N)

/-- A nonexplosive epidemic with infection counts `B_k(t)`, infection times `τ_{k,i} ∈ [0, ∞]`
and marks `(e_{k,i}, θ_{k,i})` (a profile mark and a threshold): `B` and `τ` are measurable, and
for each `N > 0`, almost surely, for every individual `k`: `τ_{k,0} = 0` and the infection times
are nondecreasing, strictly increasing while finite; for `t ≥ 0`,
`τ_{k,B_k(t)} ≤ t < τ_{k,B_k(t)+1}`, so `B_k(t)` is the current infection and `t - τ_{k,B_k(t)}`
its age; and after a finite `τ_{k,i}` the next infection time is reached exactly when the
accumulated hazard `∫_{τ_{k,i}}^t γ(e_{k,i}, r - τ_{k,i}) F(r) dr`, with `F` the force of
infection of `populationState`, reaches the threshold `θ_{k,i}`, the integrand being integrable.
Infinite infection times mean that no further infection occurs. The laws and independence of the
marks are hypotheses of the theorem. -/
def IsEpidemic {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (lam γ : E → ℝ → ℝ) (marks : ℕ → ℕ → Ω → E × ℝ)
    (B : (N : ℕ) → Fin N → Ω → ℝ → ℕ)
    (τ : (N : ℕ) → Fin N → ℕ → Ω → ℝ≥0∞) : Prop :=
  (∀ N (k : Fin N), Measurable (fun p : Ω × ℝ => B N k p.1 p.2)) ∧
  (∀ N (k : Fin N) i, Measurable (τ N k i)) ∧
  ∀ N, 0 < N → ∀ᵐ ω ∂P,
    (∀ k : Fin N, τ N k 0 ω = 0 ∧ Monotone (fun i => τ N k i ω)) ∧
    (∀ (k : Fin N) t, 0 ≤ t →
      τ N k (B N k ω t) ω ≤ ENNReal.ofReal t ∧
      ENNReal.ofReal t < τ N k (B N k ω t + 1) ω) ∧
    (∀ (k : Fin N) i, τ N k i ω < ⊤ →
      τ N k i ω < τ N k (i + 1) ω) ∧
    (∀ (k : Fin N) i t, τ N k i ω < ⊤ → (τ N k i ω).toReal ≤ t →
      IntervalIntegrable (fun r => γ (marks k.val i ω).1
        (r - (τ N k i ω).toReal) * (populationState lam γ marks B τ N ω r).2)
        volume (τ N k i ω).toReal t ∧
      (ENNReal.ofReal t < τ N k (i + 1) ω ↔
        (∫ r in (τ N k i ω).toReal..t, γ (marks k.val i ω).1
          (r - (τ N k i ω).toReal) * (populationState lam γ marks B τ N ω r).2) <
        (marks k.val i ω).2))

/-- `x = (S, F)` solves the Volterra system on `[0, ∞)`: `x` is càdlàg on `[0, ∞)`, with
`S(t) ∈ [0, 1]` and `F(t) ≥ 0`, `F` integrable on every `[0, T]`, and for `t ≥ 0`
`S(t) = ∫ γ(e, t) exp(-∫₀ᵗ γ(e, r) F(r) dr) dμ₀(e)
  + ∫₀ᵗ (∫ γ(e, t - s) exp(-∫ₛᵗ γ(e, r - s) F(r) dr) dμ(e)) S(s) F(s) ds` and
`F(t) = ∫ λ(e, t) dμ₀(e) + ∫₀ᵗ (∫ λ(e, t - s) dμ(e)) S(s) F(s) ds`, where `μ₀` is the law of the
initial profiles and `μ` that of the post-infection profiles. Values at negative times play no
role. Forien and Pardoux (Theorem 5) prove that the system has a unique càdlàg solution, and that
every solution has these bounds. -/
def IsVolterraSolution {E : Type*} [MeasurableSpace E] (μ₀ μ : Measure E)
    (lam γ : E → ℝ → ℝ) (x : ℝ → ℝ × ℝ) : Prop :=
  IsCadlag (fun t : ℝ≥0 => x t) ∧
  (∀ t ≥ 0, (x t).1 ∈ Icc 0 1 ∧ 0 ≤ (x t).2) ∧
  (∀ T ≥ 0, IntegrableOn (fun t => (x t).2) (Icc 0 T)) ∧
  ∀ t ≥ 0,
    (x t).1 =
      (∫ e, γ e t * Real.exp (-(∫ r in (0 : ℝ)..t, γ e r * (x r).2)) ∂μ₀) +
      ∫ s in (0 : ℝ)..t,
        (∫ e, γ e (t - s) *
          Real.exp (-(∫ r in s..t, γ e (r - s) * (x r).2)) ∂μ) *
        (x s).1 * (x s).2 ∧
    (x t).2 = (∫ e, lam e t ∂μ₀) +
      ∫ s in (0 : ℝ)..t, (∫ e, lam e (t - s) ∂μ) * (x s).1 * (x s).2

/-- **Law of large numbers with integrable peak infectivity.** Independently assign initial
profiles with law `μ₀`, post-infection profiles with law `μ`, and independent rate-one
exponential thresholds. For the nonexplosive reinfection model with individual hazard equal
to current susceptibility times population force of infection, the normalized susceptibility
and force converge jointly in probability, uniformly on every finite time interval, to the
unique solution of the two Volterra equations in the class `IsVolterraSolution` (càdlàg on
`[0, ∞)`, susceptibility in `[0, 1]`, nonnegative and locally integrable force).
Both profile laws require only an integrable peak; there is no common deterministic bound.

Joint measurability, probability normalization, nonexplosive infection histories, and the
càdlàg locally integrable solution class make the stochastic model and its integrals explicit.
Initial profiles describe the state at time zero, including infections predating that time.
Taking post-infection susceptibility identically zero and susceptibility identically one for
initially susceptible individuals gives the varying-infectivity SIR specialization.

Source: Raphaël Forien and Étienne Pardoux, "Stochastic epidemic model with varying infectivity
and waning immunity: The law of large numbers with unbounded infectivity", Electronic
Communications in Probability 31 (2026), 1–13, https://doi.org/10.1214/26-ecp833.
Numbering follows arXiv:2606.11845, Section 2, assumptions (2)–(3) and Theorem 1.
A proof of the integral uniqueness estimate can use
`MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral`. -/
theorem_wanted epidemic_law_of_large_numbers {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ₀ μ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (lam γ : E → ℝ → ℝ)
    (hinitial : HasIntegrableProfiles μ₀ lam γ)
    (hprofiles : HasIntegrableProfiles μ lam γ)
    (marks : ℕ → ℕ → Ω → E × ℝ)
    (hmarks : ∀ k i, Measurable (marks k i))
    (hindependent : iIndepFun (fun p : ℕ × ℕ => marks p.1 p.2) P)
    (hlaws : ∀ k i, HasLaw (marks k i)
      ((if i = 0 then μ₀ else μ).prod (expMeasure 1)) P)
    (B : (N : ℕ) → Fin N → Ω → ℝ → ℕ)
    (τ : (N : ℕ) → Fin N → ℕ → Ω → ℝ≥0∞)
    (hepidemic : IsEpidemic P lam γ marks B τ) :
    ∃ x : ℝ → ℝ × ℝ,
      IsVolterraSolution μ₀ μ lam γ x ∧
      (∀ y : ℝ → ℝ × ℝ, IsVolterraSolution μ₀ μ lam γ y →
        ∀ t ≥ 0, y t = x t) ∧
      (∀ T ≥ 0, ∀ ε > 0,
        Tendsto (fun N : ℕ => P {ω | ∃ t ∈ Icc 0 T,
          ε < max (|(populationState lam γ marks B τ N ω t).1 - (x t).1|)
            (|(populationState lam γ marks B τ N ω t).2 - (x t).2|)})
          atTop (𝓝 0))

/-! ## Epidemics with memory of the last infection -/

/-- The age and trait of one individual. -/
abbrev IndividualState (d : ℕ) := ℝ × Trait d

/-- The age and trait of every individual in a population of size `N`. -/
abbrev FinitePopulationState (d N : ℕ) := Fin N → IndividualState d

/-- Raw data of a varying-infectivity epidemic with memory of the last infection. Traits lie in
`traitSet`, `traitMeasure` is the reference measure, and `memoryKernel old new` is the density for
the new trait following an infection. The conditions that the field descriptions name are not part
of the data: they are stated in `BaseAssumptions` and `EndemicAssumptions` below. -/
structure MemoryEpidemicModel (d : ℕ) where
  /-- The measurable set of traits `Θ ⊆ ℝᵈ`. -/
  traitSet : Set (Trait d)
  /-- The σ-finite reference measure `ν` on the trait set. -/
  traitMeasure : Measure (Trait d)
  /-- The transition density `K(old, new)` for the trait at reinfection. -/
  memoryKernel : Trait d → Trait d → ℝ
  /-- Infectivity `λ(a, θ)` at infection age `a` and trait `θ`. -/
  infectivity : ℝ → Trait d → ℝ
  /-- Susceptibility `γ(a, θ)` at infection age `a` and trait `θ`. -/
  susceptibility : ℝ → Trait d → ℝ
  /-- The long-run mean susceptibility `γ*(θ)`. -/
  meanSusceptibility : Trait d → ℝ

namespace MemoryEpidemicModel

variable {d : ℕ}

/-- The age-trait state space `[0, ∞) × Θ`. -/
def stateSet (M : MemoryEpidemicModel d) : Set (IndividualState d) :=
  {p | 0 ≤ p.1 ∧ p.2 ∈ M.traitSet}

/-- Assumption A1 and the boundedness assumptions used by the law of large numbers: `ν` is
supported on `Θ`; `K` is a nonnegative measurable transition density; and `λ` and `γ` are
nonnegative measurable functions, bounded respectively by a positive constant and by `1`. -/
structure BaseAssumptions (M : MemoryEpidemicModel d) : Prop where
  traitSet_measurable : MeasurableSet M.traitSet
  traitMeasure_supported : M.traitMeasure M.traitSetᶜ = 0
  traitMeasure_sigmaFinite : SigmaFinite M.traitMeasure
  memoryKernel_measurable : Measurable (fun p : M.traitSet × M.traitSet =>
    M.memoryKernel p.1.1 p.2.1)
  memoryKernel_nonneg : ∀ old ∈ M.traitSet, ∀ new ∈ M.traitSet,
    0 ≤ M.memoryKernel old new
  memoryKernel_integrable : ∀ old ∈ M.traitSet,
    Integrable (M.memoryKernel old) M.traitMeasure
  memoryKernel_probability : ∀ old ∈ M.traitSet,
    ∫ new, M.memoryKernel old new ∂M.traitMeasure = 1
  infectivity_measurable : Measurable (fun p : Ici (0 : ℝ) × M.traitSet =>
    M.infectivity p.1.1 p.2.1)
  susceptibility_measurable : Measurable (fun p : Ici (0 : ℝ) × M.traitSet =>
    M.susceptibility p.1.1 p.2.1)
  infectivity_nonneg : ∀ a, 0 ≤ a → ∀ θ ∈ M.traitSet, 0 ≤ M.infectivity a θ
  susceptibility_mem_Icc : ∀ a, 0 ≤ a → ∀ θ ∈ M.traitSet,
    M.susceptibility a θ ∈ Icc 0 1
  infectivity_bounded : ∃ lamStar : ℝ, 0 < lamStar ∧
    ∀ a, 0 ≤ a → ∀ θ ∈ M.traitSet, M.infectivity a θ ≤ lamStar

/-- The pointwise supremum over `old ∈ Θ` of the positive part of `K(old, new)`, as a nonnegative
extended real. Under `BaseAssumptions` and for `new ∈ Θ` this is the supremum of the column. -/
noncomputable def kernelColumnSup (M : MemoryEpidemicModel d) (new : Trait d) : ℝ≥0∞ :=
  ⨆ old : M.traitSet, ENNReal.ofReal (M.memoryKernel old.1 new)

/-- Assumption A2 of Guérin and Zotsa-Ngoufack. In addition to the base assumptions, susceptibility
vanishes at infection, infectivity and susceptibility have ordered disjoint positive supports,
`meanSusceptibility` is almost everywhere the positive long-run Cesàro mean of susceptibility, the
exponential waiting-time integrals are essentially uniformly finite, and the strictly positive
memory kernel has an integrable column supremum. -/
structure EndemicAssumptions (M : MemoryEpidemicModel d) : Prop extends BaseAssumptions M where
  susceptibility_zero : ∀ θ ∈ M.traitSet, M.susceptibility 0 θ = 0
  infectivity_mul_susceptibility : ∀ a, 0 ≤ a → ∀ θ ∈ M.traitSet,
    M.infectivity a θ * M.susceptibility a θ = 0
  ordered_supports : ∀ θ ∈ M.traitSet,
    ∀ s, 0 ≤ s → ∀ t, 0 ≤ t →
      0 < M.susceptibility s θ → 0 < M.infectivity t θ → t ≤ s
  meanSusceptibility_measurable : Measurable (fun θ : M.traitSet =>
    M.meanSusceptibility θ.1)
  meanSusceptibility_mem_Ioc : ∀ θ ∈ M.traitSet,
    M.meanSusceptibility θ ∈ Ioc 0 1
  meanSusceptibility_limit : ∀ᵐ θ ∂M.traitMeasure,
    Tendsto (fun a : ℝ => (1 / a) * ∫ s in (0 : ℝ)..a, M.susceptibility s θ)
      atTop (𝓝 (M.meanSusceptibility θ))
  exponential_waiting_bound : ∀ x : ℝ, 0 < x →
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᵐ θ ∂M.traitMeasure,
      (∫⁻ a in Ici (0 : ℝ), ENNReal.ofReal
        (Real.exp (-x * ∫ s in (0 : ℝ)..a, M.susceptibility s θ)) ∂volume) ≤ C
  memoryKernel_pos : ∀ old ∈ M.traitSet, ∀ new ∈ M.traitSet,
    0 < M.memoryKernel old new
  kernelColumnSup_aemeasurable : AEMeasurable M.kernelColumnSup M.traitMeasure
  kernelColumnSup_lintegral_lt_top :
    (∫⁻ θ, M.kernelColumnSup θ ∂M.traitMeasure) < ∞

/-- A bounded test function that is continuously differentiable in time and infection age,
with bounded displayed partial derivatives, as used in the weak measure-valued equation. Continuity
is required in the first two variables for each trait; all three functions remain jointly measurable
in time, age, and trait. -/
def IsWeakTestFunction (M : MemoryEpidemicModel d)
    (f ft fa : ℝ → ℝ → Trait d → ℝ) : Prop :=
  Measurable (fun p : (Ici (0 : ℝ) × Ici (0 : ℝ)) × M.traitSet =>
    f p.1.1.1 p.1.2.1 p.2.1) ∧
  Measurable (fun p : (Ici (0 : ℝ) × Ici (0 : ℝ)) × M.traitSet =>
    ft p.1.1.1 p.1.2.1 p.2.1) ∧
  Measurable (fun p : (Ici (0 : ℝ) × Ici (0 : ℝ)) × M.traitSet =>
    fa p.1.1.1 p.1.2.1 p.2.1) ∧
  (∀ θ ∈ M.traitSet,
    ContinuousOn (fun p : ℝ × ℝ => ft p.1 p.2 θ) (Ici 0 ×ˢ Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => fa p.1 p.2 θ) (Ici 0 ×ˢ Ici 0)) ∧
  (∃ C : ℝ, ∀ t, 0 ≤ t → ∀ a, 0 ≤ a → ∀ θ ∈ M.traitSet,
    |f t a θ| ≤ C ∧ |ft t a θ| ≤ C ∧ |fa t a θ| ≤ C) ∧
  (∀ t, 0 ≤ t → ∀ a, 0 ≤ a → ∀ θ ∈ M.traitSet,
    HasDerivWithinAt (fun s => f s a θ) (ft t a θ) (Ici 0) t) ∧
  ∀ t, 0 ≤ t → ∀ a, 0 ≤ a → ∀ θ ∈ M.traitSet,
    HasDerivWithinAt (fun b => f t b θ) (fa t a θ) (Ici 0) a

/-- The renewal operator
`R f(a, θ) = ∫ (f(0, new) - f(a, θ)) γ(a, θ) K(θ, new) ν(d new)`. -/
noncomputable def renewalOperator (M : MemoryEpidemicModel d)
    (f : ℝ → ℝ → Trait d → ℝ) (t a : ℝ) (θ : Trait d) : ℝ :=
  ∫ new, (f t 0 new - f t a θ) * M.susceptibility a θ * M.memoryKernel θ new
    ∂M.traitMeasure

/-- The force of infection `∫ λ(a, θ) μ(da,dθ)`. -/
noncomputable def forceOfInfection (M : MemoryEpidemicModel d)
    (μ : Measure (IndividualState d)) : ℝ :=
  ∫ p, M.infectivity p.1 p.2 ∂μ

/-- A probability-measure-valued càdlàg path solves the limiting weak transport-renewal equation
of Theorem 3.1. -/
def IsMeanFieldSolution (M : MemoryEpidemicModel d)
    (μ₀ : FiniteMeasure (IndividualState d))
    (μ : ℝ≥0 → FiniteMeasure (IndividualState d)) : Prop :=
  μ 0 = μ₀ ∧
  IsCadlag μ ∧
  (∀ t, (μ t).toMeasure Set.univ = 1 ∧ (μ t).toMeasure M.stateSetᶜ = 0) ∧
  ∀ (f ft fa : ℝ → ℝ → Trait d → ℝ), M.IsWeakTestFunction f ft fa →
    ∀ t : ℝ, 0 ≤ t →
      (∫ p, f t p.1 p.2 ∂(μ (Real.toNNReal t)).toMeasure) =
        (∫ p, f 0 p.1 p.2 ∂μ₀.toMeasure) +
        ∫ s in (0 : ℝ)..t,
          (∫ p, ft s p.1 p.2 + fa s p.1 p.2
            ∂(μ (Real.toNNReal s)).toMeasure) +
          M.forceOfInfection (μ (Real.toNNReal s)).toMeasure *
            ∫ p, M.renewalOperator f s p.1 p.2
              ∂(μ (Real.toNNReal s)).toMeasure

/-- The empirical age-trait measure `N⁻¹ ∑ₖ δ_(aₖ,θₖ)`. -/
noncomputable def empiricalState (N : ℕ) (x : FinitePopulationState d N) :
    FiniteMeasure (IndividualState d) :=
  ∑ k, (⟨(N : ℝ≥0∞)⁻¹ • Measure.dirac (x k),
    (Measure.dirac (x k)).smul_finite (by
      have hN : N ≠ 0 := by
        intro h
        subst N
        exact Fin.elim0 k
      simp [hN])⟩ : FiniteMeasure (IndividualState d))

/-- The finite-population force of infection `N⁻¹ ∑ₖ λ(aₖ, θₖ)`. -/
noncomputable def finiteForce (M : MemoryEpidemicModel d) (N : ℕ)
    (x : FinitePopulationState d N) : ℝ :=
  (∑ k, M.infectivity (x k).1 (x k).2) / N

/-- Under `BaseAssumptions`, at states with nonnegative ages and traits in `Θ`, and for `G` with
age partials `dAge` satisfying `IsGeneratorTest`, the generator of the individual age-trait
process: deterministic unit-speed aging and, for each individual, reinfection at rate `F γ` with its
age reset to zero and its new trait drawn from `K(old, new) ν(d new)`. Without these conditions it
is only the displayed formula. -/
noncomputable def finiteGenerator (M : MemoryEpidemicModel d) (N : ℕ)
    (G : FinitePopulationState d N → ℝ)
    (dAge : FinitePopulationState d N → Fin N → ℝ)
    (x : FinitePopulationState d N) : ℝ :=
  ∑ k, (dAge x k + M.finiteForce N x * M.susceptibility (x k).1 (x k).2 *
    ∫ new, M.memoryKernel (x k).2 new *
      (G (Function.update x k (0, new)) - G x) ∂M.traitMeasure)

/-- A bounded measurable test function for the finite-population generator with bounded age
partials: `dAge x k` is the derivative obtained by varying only the age of individual `k`. For fixed
traits it is jointly continuously differentiable in the vector of ages, so that along unit-speed
aging its derivative is the sum of the age partials. Nothing is asked of its dependence on the
traits beyond measurability. -/
def IsGeneratorTest (N : ℕ) (G : FinitePopulationState d N → ℝ)
    (dAge : FinitePopulationState d N → Fin N → ℝ) : Prop :=
  Measurable G ∧
  Measurable (fun p : FinitePopulationState d N × Fin N => dAge p.1 p.2) ∧
  (∃ C : ℝ, ∀ x, |G x| ≤ C ∧ ∀ k, |dAge x k| ≤ C) ∧
  (∀ θ : Fin N → Trait d, ContDiff ℝ 1 fun a : Fin N → ℝ => G fun k => (a k, θ k)) ∧
  ∀ x k, HasDerivAt (fun a : ℝ => G (Function.update x k (a, (x k).2))) (dAge x k) (x k).1

/-- The martingale problem for the piecewise deterministic finite-population epidemic, including
i.i.d. initial age-trait pairs with law `μ₀`. -/
def IsFiniteMemoryEpidemic {Ω : Type*} [MeasurableSpace Ω]
    (M : MemoryEpidemicModel d) (P : Measure Ω)
    (μ₀ : FiniteMeasure (IndividualState d)) (N : ℕ)
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (X : ℝ≥0 → Ω → FinitePopulationState d N) : Prop :=
  Adapted ℱ X ∧
  (∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) ∧
    ∀ t k, 0 ≤ (X t ω k).1 ∧ (X t ω k).2 ∈ M.traitSet) ∧
  iIndepFun (fun k ω => X 0 ω k) P ∧
  (∀ k, HasLaw (fun ω => X 0 ω k) μ₀.toMeasure P) ∧
  ∀ (G : FinitePopulationState d N → ℝ)
    (dAge : FinitePopulationState d N → Fin N → ℝ),
    IsGeneratorTest N G dAge →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        IntervalIntegrable (fun s : ℝ =>
          M.finiteGenerator N G dAge (X (Real.toNNReal s) ω)) volume 0 t) ∧
      Martingale (fun t ω =>
        G (X t ω) - G (X 0 ω) -
          ∫ s in (0 : ℝ)..(t : ℝ),
            M.finiteGenerator N G dAge (X (Real.toNNReal s) ω)) ℱ P

/-- The Skorokhod `J₁` distance on `[0,T]` between càdlàg paths of finite age-trait measures, using
the Lévy-Prokhorov distance on measures. The path hypothesis matters: real suprema of unbounded
sets are zero, so the formula need not be a distance for other paths. -/
noncomputable def measureSkorokhodDistance (T : ℝ≥0)
    (η ζ : ℝ≥0 → FiniteMeasure (IndividualState d)) : ℝ :=
  ⨅ e : Icc (0 : ℝ≥0) T ≃o Icc (0 : ℝ≥0) T,
    max (⨆ t : Icc (0 : ℝ≥0) T, |((e t).val : ℝ) - (t.val : ℝ)|)
      (⨆ t : Icc (0 : ℝ≥0) T,
        levyProkhorovDist (η t.val).toMeasure (ζ (e t).val).toMeasure)

/-- Theorem 3.1: every sequence of finite epidemics with i.i.d. initial law `μ₀` has empirical
age-trait measures converging to the unique solution of the weak measure-valued equation. Since the
limit is deterministic, the source's convergence in law is equivalently written as convergence in
probability for the Skorokhod distance. -/
def LawOfLargeNumbers (M : MemoryEpidemicModel d) : Prop :=
  ∀ (μ₀ : FiniteMeasure (IndividualState d)), μ₀.toMeasure Set.univ = 1 →
    μ₀.toMeasure M.stateSetᶜ = 0 →
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ℱ : ℕ → Filtration ℝ≥0 ‹MeasurableSpace Ω›)
      (X : (N : ℕ) → ℝ≥0 → Ω → FinitePopulationState d N),
      (∀ N, 0 < N → M.IsFiniteMemoryEpidemic P μ₀ N (ℱ N) (X N)) →
      ∃ μ : ℝ≥0 → FiniteMeasure (IndividualState d),
        M.IsMeanFieldSolution μ₀ μ ∧
        (∀ μ', M.IsMeanFieldSolution μ₀ μ' → μ' = μ) ∧
        ∀ T : ℝ≥0, 0 < T → ∀ ε : ℝ, 0 < ε →
          Tendsto (fun N : ℕ => P {ω |
            ε < measureSkorokhodDistance T (fun t => empiricalState N (X N t ω)) μ})
            atTop (𝓝 0)

/-- Lebesgue measure on nonnegative infection ages, times the trait measure. -/
noncomputable def ageTraitMeasure (M : MemoryEpidemicModel d) :
    Measure (IndividualState d) :=
  (volume.restrict (Ici (0 : ℝ))).prod M.traitMeasure

/-- The endemic analysis is nondegenerate when infectivity is not zero almost everywhere
with respect to Lebesgue measure on ages `a ≥ 0` times `ν`. -/
def HasNontrivialInfectivity (M : MemoryEpidemicModel d) : Prop :=
  ¬ (fun p : IndividualState d => M.infectivity p.1 p.2) =ᵐ[M.ageTraitMeasure]
    (fun _ => 0)

/-- A uniform version of the exponential waiting-time bound near zero: one finite constant bounds
`x ∫₀∞ exp(-x ∫₀ᵃ γ(s,θ) ds) da` for every `0 < x ≤ 1` and almost every trait. This supplies
the domination needed when taking `x → 0` in the endemic-equilibrium existence argument.

The source's Lemma 5.4 takes this limit using A2(3), which bounds each fixed `x` but is not
uniform near zero. The theorem below therefore states this additional hypothesis explicitly. -/
def HasUniformExponentialWaitingBound (M : MemoryEpidemicModel d) : Prop :=
  ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ x : ℝ, 0 < x → x ≤ 1 → ∀ᵐ θ ∂M.traitMeasure,
    ENNReal.ofReal x *
      (∫⁻ a in Ici (0 : ℝ), ENNReal.ofReal
        (Real.exp (-x * ∫ s in (0 : ℝ)..a, M.susceptibility s θ)) ∂volume) ≤ C

/-- A candidate stationary solution of the age-structured transport system, represented by its
force of infection, trait-specific boundary susceptibility, and age-trait density. `IsEquilibrium`
states the stationary system. -/
structure Equilibrium (d : ℕ) where
  /-- Candidate constant force of infection `F*`. -/
  force : ℝ
  /-- Candidate boundary susceptibility profile `S*(θ)`. -/
  traitSusceptibility : Trait d → ℝ
  /-- Candidate stationary age-trait density `u*(a, θ)`. -/
  density : IndividualState d → ℝ

/-- The stationary system (5.1): the density follows characteristics, its infectivity integral is
the force of infection, and its susceptibility-memory integral is the boundary profile. -/
def IsEquilibrium (M : MemoryEpidemicModel d)
    (E : Equilibrium d) : Prop :=
  0 ≤ E.force ∧
  Integrable E.density M.ageTraitMeasure ∧
  (∀ᵐ p ∂M.ageTraitMeasure, 0 ≤ E.density p) ∧
  AEMeasurable E.traitSusceptibility M.traitMeasure ∧
  (∀ᵐ θ ∂M.traitMeasure, 0 ≤ E.traitSusceptibility θ) ∧
  Integrable (fun p => M.infectivity p.1 p.2 * E.density p) M.ageTraitMeasure ∧
  E.force = ∫ p, M.infectivity p.1 p.2 * E.density p ∂M.ageTraitMeasure ∧
  (∀ᵐ θ ∂M.traitMeasure,
    Integrable (fun p => M.susceptibility p.1 p.2 * M.memoryKernel p.2 θ * E.density p)
      M.ageTraitMeasure ∧
    E.traitSusceptibility θ =
      ∫ p, M.susceptibility p.1 p.2 * M.memoryKernel p.2 θ * E.density p
        ∂M.ageTraitMeasure) ∧
  ∀ᵐ p ∂M.ageTraitMeasure,
    E.density p = E.force * E.traitSusceptibility p.2 *
      Real.exp (-E.force * ∫ s in (0 : ℝ)..p.1, M.susceptibility s p.2)

/-- An endemic equilibrium is a stationary probability density with positive force of infection. -/
def IsEndemicEquilibrium (M : MemoryEpidemicModel d)
    (E : Equilibrium d) : Prop :=
  M.IsEquilibrium E ∧ 0 < E.force ∧ ∫ p, E.density p ∂M.ageTraitMeasure = 1

/-- Equality of equilibria, with their function-valued components compared almost everywhere. -/
def SameEquilibrium (M : MemoryEpidemicModel d)
    (E E' : Equilibrium d) : Prop :=
  E.force = E'.force ∧
  E.traitSusceptibility =ᵐ[M.traitMeasure] E'.traitSusceptibility ∧
  E.density =ᵐ[M.ageTraitMeasure] E'.density

/-- A positive integrable stationary trait profile satisfying the memory-kernel eigenfunction
equation and the infectivity normalization of Theorem 3.3. -/
def IsStationaryTraitProfile (M : MemoryEpidemicModel d)
    (S : Trait d → ℝ) : Prop :=
  Integrable S M.traitMeasure ∧
  (∀ᵐ θ ∂M.traitMeasure, 0 < S θ) ∧
  (∀ᵐ θ ∂M.traitMeasure,
    Integrable (fun old => M.memoryKernel old θ * S old) M.traitMeasure ∧
      S θ = ∫ old, M.memoryKernel old θ * S old ∂M.traitMeasure) ∧
  Integrable (fun p => M.infectivity p.1 p.2 * S p.2) M.ageTraitMeasure ∧
  (∫ p, M.infectivity p.1 p.2 * S p.2 ∂M.ageTraitMeasure) = 1

/-- The threshold integral `∫ S*(θ) / γ*(θ) ν(dθ)`, as the extended integral of the positive part of
the quotient, allowed to be infinite. -/
noncomputable def endemicityIndex (M : MemoryEpidemicModel d) (S : Trait d → ℝ) : ℝ≥0∞ :=
  ∫⁻ θ, ENNReal.ofReal (S θ / M.meanSusceptibility θ) ∂M.traitMeasure

/-- Susceptibility is at least its running mean, condition (3.11). -/
def SusceptibilityAboveRunningMean (M : MemoryEpidemicModel d) : Prop :=
  ∀ᵐ θ ∂M.traitMeasure, ∀ a : ℝ, 0 < a →
    (1 / a) * ∫ s in (0 : ℝ)..a, M.susceptibility s θ ≤ M.susceptibility a θ

/-- The supremum of the nonnegative ages with positive infectivity; `0` when there are none or they
are unbounded. When the set is nonempty and bounded, this is the infectious period `T_I(θ)`. -/
noncomputable def infectionPeriod (M : MemoryEpidemicModel d) (θ : Trait d) : ℝ :=
  sSup {a : ℝ | 0 ≤ a ∧ 0 < M.infectivity a θ}

/-- The integral of the density over ages below `infectionPeriod`. For an endemic equilibrium this
is the stationary infected proportion if the ages with positive infectivity are bounded for almost
every trait, as they are under `EndemicAssumptions`. -/
noncomputable def infectedProportion (M : MemoryEpidemicModel d)
    (E : Equilibrium d) : ℝ :=
  ∫ p in {p | p.1 < M.infectionPeriod p.2}, E.density p ∂M.ageTraitMeasure

/-- The conclusions of the endemic-equilibrium theorem: the normalized positive stationary trait
profile is unique; below the threshold and under the uniform waiting-time bound an endemic
equilibrium exists and has the stated infected proportion; the running-mean condition makes it
unique; and, under the same running-mean condition, no endemic equilibrium exists above the
threshold. -/
def HasEndemicEquilibria (M : MemoryEpidemicModel d) : Prop :=
  ∃ Sstar : Trait d → ℝ,
    M.IsStationaryTraitProfile Sstar ∧
    (∀ S, M.IsStationaryTraitProfile S → S =ᵐ[M.traitMeasure] Sstar) ∧
    (M.endemicityIndex Sstar < 1 → M.HasUniformExponentialWaitingBound →
      ∃ E : Equilibrium d,
        M.IsEndemicEquilibrium E ∧
        E.traitSusceptibility =ᵐ[M.traitMeasure] Sstar ∧
        M.infectedProportion E = E.force *
          ∫ θ, M.infectionPeriod θ * Sstar θ ∂M.traitMeasure ∧
        (M.SusceptibilityAboveRunningMean →
          ∀ E', M.IsEndemicEquilibrium E' → M.SameEquilibrium E' E)) ∧
    (M.SusceptibilityAboveRunningMean → 1 < M.endemicityIndex Sstar →
      ¬ ∃ E, M.IsEndemicEquilibrium E)

end MemoryEpidemicModel

/-- **Law of large numbers and endemic equilibria for a varying-infectivity epidemic with memory
of the last infection.** Let `Θ ⊆ ℝᵈ`, `d ≥ 1`, be a Borel subset with its Borel σ-algebra
and carry a nonnegative σ-finite measure `ν`. At each
infection, age resets to zero and the new trait has density `K(old, new)` with respect to `ν`.
Infectivity is `λ(a, θ)` and susceptibility is `γ(a, θ)`.

Fix one law `μ₀` on ages and traits, the same for every population size, and start each finite
epidemic from independent individuals with law `μ₀`. Under A1 and the nonnegative measurable
bounds `λ ≤ λ*` and `γ ≤ 1`, the empirical age-trait measure of the finite piecewise deterministic
epidemic converges, as the population tends to infinity, to the unique solution, started from
`μ₀`, of the weak age-structured transport equation with renewal boundary condition and force of
infection `F(t) = ∫ λ dμ_t` (Theorem 3.1).

Under all of A2 as well, there is a unique positive normalized `S* ∈ L¹(ν)` satisfying
`S*(θ) = ∫ K(old, θ) S*(old) ν(d old)` and `∫ λ(a, θ) S*(θ) da ν(dθ) = 1`. If
`∫ S*/γ* dν < 1` and `x ∫₀∞ exp(-x ∫₀ᵃ γ) da` has one finite almost-everywhere
bound for all `0 < x ≤ 1`, an endemic equilibrium exists and its infected proportion is
`I* = F* ∫ T_I(θ) S*(θ) ν(dθ)`. If susceptibility is at least its running mean, that endemic
equilibrium is unique; under the same condition, if `∫ S*/γ* dν > 1`, no endemic equilibrium
exists. The endemic conclusion also assumes that `λ` is not zero almost everywhere with respect
to Lebesgue measure on ages `a ≥ 0` times `ν`. The source leaves this non-degeneracy implicit,
although its normalization `∫ λ(a, θ) S*(θ) da ν(dθ) = 1` presupposes it.

The uniform bound is an additional hypothesis used only for below-threshold existence. Lemma 5.4
of the source takes `x → 0` under A2(3), but A2(3) bounds each fixed `x` separately. Without
uniform domination, countably many traits with weights proportional to `1/k²` and waning gaps of
length `exp(√k)` satisfy the source's assumptions while having threshold integral `1/10` and no
endemic equilibrium. Under the running-mean condition (3.11), the uniform bound follows from
A2(3) at `x = 1`, so the uniqueness and above-threshold nonexistence clauses require no separate
uniform-bound assumption.

Source: H. Guérin and A. B. Zotsa-Ngoufack, "A stochastic epidemic model with memory of the last
infection and waning immunity", SIAM Journal on Applied Mathematics 86(5) (2026), 2615–2647,
Assumptions A1 and A2, Theorems 3.1 and 3.3, https://doi.org/10.1137/25m1757940. The endemic
result is Theorem 3.6 in arXiv:2505.00601. The `_hd` hypothesis records the source's `d ≥ 1`;
the formal definitions themselves also make sense for the empty coordinate type at `d = 0`. -/
theorem_wanted endemic_equilibria_with_infection_memory {d : ℕ} (_hd : 0 < d)
    (M : MemoryEpidemicModel d) :
    M.BaseAssumptions →
      M.LawOfLargeNumbers ∧
        (M.EndemicAssumptions → M.HasNontrivialInfectivity → M.HasEndemicEquilibria)

end WantedExt.Biology.VaryingInfectivityWaningImmunityWanted
