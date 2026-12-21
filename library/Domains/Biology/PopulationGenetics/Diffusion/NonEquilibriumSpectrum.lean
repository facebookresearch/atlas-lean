/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
public import Domains.Biology.PopulationGenetics.Diffusion.PoissonRandomField
public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Process.HittingTime
import Domains.Biology.PopulationGenetics.Diffusion.KimuraAsymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The non-equilibrium allele frequency spectrum of the Poisson random field

Kaj and Mugal (2016) start a population of `M` gene copies (their `N`) at time `0` with no
segregating mutation. New mutations arrive as a Poisson process of rate `M ν` per unit of
diffusion time, and each starts at frequency `1 / M` and follows an independent Wright–Fisher
diffusion with scaled selection coefficient `γ`, the diffusion
`dξ_t = γ ξ_t (1 - ξ_t) dt + √(ξ_t (1 - ξ_t)) dW_t` on `[0, 1]`, here given by its martingale
problem `KimuraFixationProcess.IsWrightFisherSolution γ` (Ethier and Kurtz 1986, ch. 5 for
stochastic equations and martingale problems, ch. 10 for Wright–Fisher). Time is in units of
`M` generations, `γ = M s` is the `σ = 2Ns` of the other diffusion modules (`M = 2N` gene
copies of a diploid population of `N` individuals), and `ν = M u`, the expected number of new
mutations per generation in the whole population (their `θ`), is `θ / 2` for the scaled
mutation rate `θ = 4Nu` of `Domains/Biology/README.md`, so that mutations fall on each lineage
at rate `θ / 2`. The derived-allele frequencies at time `t` form a random field `𝒳^M_t`, and
Kaj and Mugal's Theorem 1 gives the limit of `𝔼⟨𝒳^M_t, f⟩` as `M → ∞`: for `f` in their class
`𝓕₀`,

`𝔼⟨𝒳^M_t, f⟩ → ν ω_γ ∫₀¹ f(y) ℙ*_{1-y}(τ₁ ≤ t) π_γ(y) dy`
`             = ν ∫₀¹ f(y) ℙ_{1-y}(τ₁ ≤ t) / (1 - y) · π_0(y) dy`,

where `τ₁` is the fixation time, `ℙ*_x` the law of the diffusion started at `x` conditioned on
fixation, `ω_γ = kimuraSlope γ` and `π_γ = afsKernel γ`. This file defines the model and proves
the parts of the theorem that do not involve the limit: the mean of the field at fixed `M` (their
Proposition 1), the equality of the two forms of the limit, the increase of the time-`t`
spectrum to the stationary spectrum, and the reduction of their class `𝓕` to `𝓕₀`.

The arrivals by time `t` are a Poisson point process with finite intensity
(`MathlibExt.Probability.PoissonPointProcess.poissonPointProcess`) on `ℝ × Ω`: an arrival time
`s ∈ [0, t]` and a sample point `ω` of a probability space carrying the diffusion. The
mutation that arrived at `s ≤ t` has frequency `X (t - s) ω` at time `t`; once fixed it keeps
frequency `1` (almost surely, `KimuraFixationProcess.IsWrightFisherSolution.ae_stay_one`).

## Main definitions

* `WrightFisherStart γ x`: a probability space with a solution of the Wright–Fisher martingale
  problem with selection `γ` started at `x`.
* `conditionedFixationCDF μ X t`: `ℙ*_x(τ₁ ≤ t)`, the distribution function of the fixation
  time `τ₁ = hittingAfter X {1} 0` under `μ` conditioned on fixation.
* `afsKernel γ y`: the kernel `π_γ(y)` of the stationary spectrum `ν ω_γ π_γ(y) dy`.
* `arrivalIntensity`, `frequencyField`, `expectedField`: the arrivals by time `t`, the random
  field of derived-allele frequencies at time `t`, and `𝔼⟨𝒳^M_t, f⟩`.
* `IsSpectrumTest f`: Kaj and Mugal's class `𝓕` of test functions; `𝓕₀` adds `f 1 = 0`.

## Main results

* `WrightFisherStart.expectedField_eq`: `𝔼⟨𝒳^M_t, f⟩ = M ν ∫₀ᵗ 𝔼 f(X u) du` for `f` measurable
  and bounded on `[0, 1]` (their Proposition 1), from Campbell's formula
  `MathlibExt.Probability.PoissonPointProcess.integral_integral`.
* `WrightFisherStart.measureReal_hittingAfter_ne_top`: `ℙ_x(τ₁ < ∞) = q_γ(x)`, Kimura's
  fixation probability `kimuraFixation γ x`.
* `WrightFisherStart.conditionedFixationCDF_eq`: `ℙ*_x(τ₁ ≤ t) = ℙ_x(τ₁ ≤ t) / q_γ(x)`.
* `kimuraSlope_mul_afsKernel_div_kimuraFixation`: `ω_γ π_γ(y) / q_γ(1 - y) = π_0(y) / (1 - y)`
  on `(0, 1)`, and `integral_conditionedFixationCDF_eq`, the equality of the two forms of the
  limit for every family of diffusions started on `[0, 1]`.
* `mul_kimuraSlope_mul_afsKernel`: `ν ω_γ π_γ(y) = prfDensity (2 ν) γ y`, the Sawyer–Hartl
  density for the scaled mutation rate `2 ν`, for `y ≠ 1`.
* `monotone_conditionedFixationCDF`, `WrightFisherStart.tendsto_conditionedFixationCDF`,
  `WrightFisherStart.monotone_spectrum`, `WrightFisherStart.tendsto_spectrum`: the
  distribution function `t ↦ ℙ*_x(τ₁ ≤ t)` is nondecreasing and, for `x > 0`, tends to `1`, so
  for `ν ≥ 0` and `y ∈ (0, 1)` the density `ν ω_γ ℙ*_{1-y}(τ₁ ≤ t) π_γ(y)` increases in `t` to
  the stationary density `ν ω_γ π_γ(y)`.
* `WrightFisherStart.expectedField_eq_sub`, `IsSpectrumTest.sub_kimuraFixation`,
  `tendsto_expectedField_of_tendsto_sub`: for `f ∈ 𝓕`, `g = f - f(1) q_γ ∈ 𝓕₀` and
  `𝔼⟨𝒳^M_t, f⟩ = 𝔼⟨𝒳^M_t, g⟩ + ν f(1) M q_γ(1 / M) t`, so the limit for `g` gives the limit
  `ν ω_γ ∫₀¹ (f(y) - f(1) q_γ(y)) ℙ*_{1-y}(τ₁ ≤ t) π_γ(y) dy + ν f(1) ω_γ t` for `f`.

## References

* I. Kaj and C. F. Mugal, *The non-equilibrium allele frequency spectrum in a Poisson random
  field framework*, Theor. Popul. Biol. 111 (2016) 51–64, doi:10.1016/j.tpb.2016.06.003;
  numbering of arXiv:1512.04925v1: Section 2 (Eqs. (1), (2), (6), the class `𝓕`,
  Proposition 1), Section 3.1 (Theorem 1 and its proof), Section 6.3 (Lemma 1).
* S. A. Sawyer and D. L. Hartl, *Population genetics of polymorphism and divergence*,
  Genetics 132 (1992) 1161–1176.
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley
  (1986), ch. 5 and 10.
-/

-- The limit itself is the `theorem_wanted` `tendsto_expectedField` of
-- `WantedExt.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrumWanted`.

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology unitInterval ProbabilityTheory

namespace Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum

open MathlibExt.Biology.PopulationGenetics.Diffusion (kimuraFixation kimuraSlope prfDensity
  generator contDiff_kimuraFixation continuous_kimuraFixation
  generator_kimuraFixation hasDerivAt_kimuraFixation kimuraFixation_mem_Icc kimuraFixation_neutral
  kimuraFixation_nonneg kimuraFixation_one_right kimuraFixation_zero_right kimuraSlope_pos
  one_sub_exp_ne_zero strictMono_kimuraFixation tendsto_natCast_mul_kimuraFixation_one_div)
open MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
  (IsWrightFisherSolution measureReal_fixation)
open MathlibExt.Probability.PoissonPointProcess (poissonPointProcess)

universe u v

/-- A **Wright–Fisher diffusion with scaled selection coefficient `γ` started at `x`**: a
probability space `(Ω, μ)` with a filtration `ℱ` and a process `X` that solves the Wright–Fisher
martingale problem with selection `γ` (`IsWrightFisherSolution γ ℱ μ X`: continuous,
`[0, 1]`-valued, adapted, with generator `y (1 - y) / 2 · f''(y) + γ y (1 - y) · f'(y)`), and
with `X 0 = x` almost surely. -/
structure WrightFisherStart (γ x : ℝ) : Type (u + 1) where
  /-- The sample space. -/
  Ω : Type u
  /-- The σ-algebra of the sample space. -/
  [measurableSpace : MeasurableSpace Ω]
  /-- The probability measure. -/
  μ : Measure Ω
  [isProbabilityMeasure : IsProbabilityMeasure μ]
  /-- The filtration. -/
  ℱ : Filtration ℝ≥0 measurableSpace
  /-- The derived-allele frequency, indexed by diffusion time. -/
  X : ℝ≥0 → Ω → ℝ
  /-- `X` solves the Wright–Fisher martingale problem with selection `γ`. -/
  isSolution : IsWrightFisherSolution γ ℱ μ X
  /-- `X` starts at `x`. -/
  ae_initial : ∀ᵐ ω ∂μ, X 0 ω = x

attribute [instance] WrightFisherStart.measurableSpace WrightFisherStart.isProbabilityMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The distribution function `t ↦ ℙ*_x(τ₁ ≤ t)` of the fixation time under the law
conditioned on fixation: the conditional probability under `μ` (`ProbabilityTheory.cond`),
given the event `τ₁ ≠ ⊤`, of the event `τ₁ ≤ t`, where `τ₁ = hittingAfter X {1} 0` is the first
time at which `X` is `1` (`⊤` if there is none). When the event `τ₁ ≠ ⊤` is null, conditioning
on it gives the zero measure, and the value is `0`
(`conditionedFixationCDF_of_measure_eq_zero`). -/
noncomputable def conditionedFixationCDF (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : ℝ :=
  (μ[|{ω | hittingAfter X {1} 0 ω ≠ ⊤}]).real {ω | hittingAfter X {1} 0 ω ≤ t}

-- If the event `τ₁ ≠ ⊤` is null, `ℙ*(τ₁ ≤ t) = 0` for every `t`.
theorem conditionedFixationCDF_of_measure_eq_zero {μ : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (h : μ {ω | hittingAfter X {1} 0 ω ≠ ⊤} = 0) (t : ℝ≥0) :
    conditionedFixationCDF μ X t = 0 := by
  simp [conditionedFixationCDF, cond_eq_zero_of_meas_eq_zero h]

/-- The kernel `π_γ` of Kaj and Mugal (2016, Section 2.3), whose multiple `ν ω_γ π_γ(y) dy`
(`ω_γ = kimuraSlope γ`) is their stationary Poisson random field intensity, Eq. (6):
`π_γ(y) = (1 - e^{-2γ(1 - y)}) / (γ y (1 - y))` for `γ ≠ 0`, and `π_0(y) = 2 / y`, with the
convention `a / 0 = 0`. -/
noncomputable def afsKernel (γ y : ℝ) : ℝ :=
  if γ = 0 then 2 / y else (1 - exp (-2 * γ * (1 - y))) / (γ * y * (1 - y))

/-- The intensity of the mutations that arrive by time `t` in a population of `M` gene copies,
on pairs `(s, ω)` of an arrival time and a sample point of the frequency path of the mutation:
`M ν` times Lebesgue measure on `[0, t]`, times `μ`. -/
noncomputable def arrivalIntensity (M : ℕ) (ν t : ℝ≥0) (μ : Measure Ω) : Measure (ℝ × Ω) :=
  (((M : ℝ≥0) * ν) • volume.restrict (Icc (0 : ℝ) t)).prod μ

instance (M : ℕ) (ν t : ℝ≥0) (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsFiniteMeasure (arrivalIntensity M ν t μ) := by
  unfold arrivalIntensity
  infer_instance

-- For an s-finite `μ`, `arrivalIntensity M ν t μ` charges no arrival time outside `[0, t]`.
theorem arrivalIntensity_compl_Icc (M : ℕ) (ν t : ℝ≥0) (μ : Measure Ω) [SFinite μ] :
    arrivalIntensity M ν t μ ((Icc (0 : ℝ) t)ᶜ ×ˢ univ) = 0 := by
  rw [arrivalIntensity, Measure.prod_prod]
  simp [Measure.restrict_apply measurableSet_Icc.compl]

/-- The random field of derived-allele frequencies at time `t` of a configuration `η` of
arrivals `(s, ω)`: the image of `η` under `(s, ω) ↦ X (max (t - s) 0) ω`, the subtraction being
truncated at `0` (`Real.toNNReal`), as `X` is indexed by `ℝ≥0`. For an arrival at `s ≤ t` this
is `X (t - s) ω`, the frequency at time `t` of the mutation that arrived at `s` with frequency
path `X · ω`; for every `M`, `ν` and s-finite `μ`, `arrivalIntensity M ν t μ` charges no arrival
time outside `[0, t]` (`arrivalIntensity_compl_Icc`). -/
noncomputable def frequencyField (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (η : Measure (ℝ × Ω)) :
    Measure ℝ :=
  η.map fun p => X ((t : ℝ) - p.1).toNNReal p.2

/-- The mean `𝔼⟨𝒳^M_t, f⟩` of the pairing `⟨𝒳^M_t, f⟩ = ∫ f d𝒳^M_t` of `f` with the random
field `𝒳^M_t = frequencyField X t η` of the Poisson random field model of Kaj and Mugal (2016,
Section 2.3), for a population of `M` gene copies with no mutation before time `0`: the
arrivals `η` by time `t` form a Poisson point process with intensity
`arrivalIntensity M ν t μ`. Here `μ` is a finite measure on the sample space of the paths `X`
(in the model, a probability measure: the law of the frequency path of a mutation). -/
noncomputable def expectedField (M : ℕ) (ν t : ℝ≥0) (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ η, ∫ y, f y ∂frequencyField X t η ∂poissonPointProcess (arrivalIntensity M ν t μ)

/-- Kaj and Mugal's class `𝓕` of test functions (2016, Section 2.3): `f` is measurable and
bounded on `[0, 1]`, `f 0 = 0`, and `y ↦ f y / y` is integrable on `(0, 1]`
(`∫₀¹ y⁻¹ |f y| dy < ∞`). Their subclass `𝓕₀` adds `f 1 = 0`. -/
structure IsSpectrumTest (f : ℝ → ℝ) : Prop where
  /-- `f` is measurable. -/
  measurable : Measurable f
  /-- `f` is bounded on `[0, 1]`. -/
  bounded : ∃ C, ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ C
  /-- `f` vanishes at `0`. -/
  map_zero : f 0 = 0
  /-- `y ↦ f y / y` is integrable on `(0, 1]`. -/
  integrableOn : IntegrableOn (fun y => f y / y) (Ioc 0 1)

/-! ### The kernel `π_γ` -/

-- `π_0(y) = 2 / y`.
theorem afsKernel_zero (y : ℝ) : afsKernel 0 y = 2 / y := by
  simp [afsKernel]

-- `π_γ(y) = (1 - e^{-2γ(1 - y)}) / (γ y (1 - y))` for `γ ≠ 0`.
theorem afsKernel_of_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (y : ℝ) :
    afsKernel γ y = (1 - exp (-2 * γ * (1 - y))) / (γ * y * (1 - y)) := by
  simp [afsKernel, hγ]

-- `π_γ(y) > 0` on `(0, 1)`.
theorem afsKernel_pos (γ : ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < afsKernel γ y := by
  have h1 : 0 < 1 - y := sub_pos.2 hy.2
  unfold afsKernel
  split_ifs with h
  · exact div_pos two_pos hy.1
  · rcases lt_or_gt_of_ne h with hγ | hγ
    · have he : 1 < exp (-2 * γ * (1 - y)) := one_lt_exp_iff.2 (by nlinarith)
      have hd : γ * y * (1 - y) < 0 := by
        have : γ * y < 0 := mul_neg_of_neg_of_pos hγ hy.1
        nlinarith
      exact div_pos_of_neg_of_neg (by linarith) hd
    · have he : exp (-2 * γ * (1 - y)) < 1 := exp_lt_one_iff.2 (by nlinarith)
      have hd : 0 < γ * y * (1 - y) := mul_pos (mul_pos hγ hy.1) h1
      exact div_pos (by linarith) hd

-- `ω_γ π_γ(y) / q_γ(1 - y) = π_0(y) / (1 - y)` on `(0, 1)` (Kaj and Mugal 2016, proof of
-- Theorem 1).
theorem kimuraSlope_mul_afsKernel_div_kimuraFixation (γ : ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    kimuraSlope γ * afsKernel γ y / kimuraFixation γ (1 - y) = afsKernel 0 y / (1 - y) := by
  have hy0 : y ≠ 0 := hy.1.ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.2 hy.2).ne'
  by_cases hγ : γ = 0
  · subst hγ
    simp [kimuraSlope, afsKernel, kimuraFixation_neutral]
  · have hd := one_sub_exp_ne_zero hγ
    have hn : 1 - exp (-2 * γ * (1 - y)) ≠ 0 := by
      intro h
      have h' : exp (-2 * γ * (1 - y)) = 1 := by linarith
      rw [exp_eq_one_iff] at h'
      have : γ * (1 - y) = 0 := by linarith
      rcases mul_eq_zero.1 this with h'' | h''
      · exact hγ h''
      · exact hy1 h''
    rw [afsKernel_zero, afsKernel_of_ne_zero hγ]
    simp only [kimuraSlope, kimuraFixation, hγ, ite_false]
    generalize 1 - exp (-2 * γ) = D at hd ⊢
    generalize 1 - exp (-2 * γ * (1 - y)) = N at hn ⊢
    field_simp

-- `ν ω_γ π_γ(y) = prfDensity (2 ν) γ y` for `y ≠ 1`: the stationary intensity of Kaj and Mugal
-- is the Sawyer–Hartl density for the scaled mutation rate `2 ν` (`θ = 4Nu`).
theorem mul_kimuraSlope_mul_afsKernel (ν γ : ℝ) {y : ℝ} (hy : y ≠ 1) :
    ν * kimuraSlope γ * afsKernel γ y = prfDensity (2 * ν) γ y := by
  have hy1 : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
  unfold prfDensity
  by_cases hγ : γ = 0
  · subst hγ
    simp only [kimuraSlope, afsKernel, kimuraFixation, ite_true]
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · field_simp
  · have hd := one_sub_exp_ne_zero hγ
    simp only [kimuraSlope, afsKernel, kimuraFixation, hγ, ite_false]
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · generalize 1 - exp (-2 * γ) = D at hd ⊢
      field_simp

-- `|q_γ| ≤ 1` on `[0, 1]`.
private theorem abs_kimuraFixation_le_one (γ : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |kimuraFixation γ y| ≤ 1 := by
  have hq := kimuraFixation_mem_Icc γ hy
  rw [abs_of_nonneg hq.1]
  exact hq.2

-- `|f - f(1) q_γ| ≤ C + |f 1|` on `[0, 1]` when `|f| ≤ C` there.
private theorem abs_sub_kimuraFixation_le {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ C) (γ : ℝ) :
    ∀ y ∈ Icc (0 : ℝ) 1, |f y - f 1 * kimuraFixation γ y| ≤ C + |f 1| := fun y hy => by
  have h1 := abs_le.1 (hC y hy)
  have h2 : |f 1 * kimuraFixation γ y| ≤ |f 1| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_kimuraFixation_le_one γ hy)
  have h3 := abs_le.1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

-- `t ↦ ℙ*_x(τ₁ ≤ t)` is nondecreasing, for every measure `μ` and process `X`.
theorem monotone_conditionedFixationCDF (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ) :
    Monotone (conditionedFixationCDF μ X) := fun a b hab =>
  measureReal_mono fun ω (hω : hittingAfter X {1} 0 ω ≤ (a : WithTop ℝ≥0)) =>
    hω.trans (WithTop.coe_le_coe.2 hab)

/-! ### Wright–Fisher diffusions started at a point -/

namespace WrightFisherStart

variable {γ x : ℝ} (ξ : WrightFisherStart.{u} γ x)

-- Every value of the process lies in `[0, 1]`.
theorem mem_Icc (t : ℝ≥0) (ω : ξ.Ω) : ξ.X t ω ∈ Icc (0 : ℝ) 1 :=
  ξ.isSolution.1 t ω

-- Every sample path is continuous.
theorem continuous (ω : ξ.Ω) : Continuous fun t => ξ.X t ω :=
  ξ.isSolution.2.1 ω

-- Every time coordinate is measurable.
theorem measurable (t : ℝ≥0) : Measurable (ξ.X t) :=
  ((ξ.isSolution.2.2.1 t).mono (ξ.ℱ.le t)).measurable

-- The starting point lies in `[0, 1]`.
omit ξ in
theorem start_mem_Icc (ξ : WrightFisherStart.{u} γ x) : x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨ω, hω⟩ := Filter.Eventually.exists ξ.ae_initial
  exact hω ▸ ξ.mem_Icc 0 ω

-- `(u, ω) ↦ X (max (c - u) 0) ω` is jointly measurable, for every real `c`.
theorem measurable_uncurry_sub (c : ℝ) :
    Measurable fun p : ℝ × ξ.Ω => ξ.X (c - p.1).toNNReal p.2 :=
  measurable_uncurry_of_continuous_of_measurable
    (u := fun (s : ℝ) (ω : ξ.Ω) => ξ.X (c - s).toNNReal ω)
    (fun ω => (ξ.continuous ω).comp
      (continuous_real_toNNReal.comp (continuous_const.sub continuous_id)))
    (fun _ => ξ.measurable _)

-- `(u, ω) ↦ X (max u 0) ω` is jointly measurable.
theorem measurable_uncurry :
    Measurable fun p : ℝ × ξ.Ω => ξ.X p.1.toNNReal p.2 :=
  measurable_uncurry_of_continuous_of_measurable
    (u := fun (s : ℝ) (ω : ξ.Ω) => ξ.X s.toNNReal ω)
    (fun ω => (ξ.continuous ω).comp continuous_real_toNNReal)
    (fun _ => ξ.measurable _)

/-! #### The mean of the field at fixed `M` -/

-- **Campbell's formula for the random field** (Kaj and Mugal 2016, Proposition 1). For a
-- Wright–Fisher diffusion `ξ` started at any `x`, every `M`, `ν`, `t` and `f` measurable with
-- `|f| ≤ C` on `[0, 1]`, `𝔼⟨𝒳^M_t, f⟩ = M ν ∫₀ᵗ 𝔼 f(X u) du`.
theorem expectedField_eq (M : ℕ) (ν t : ℝ≥0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ C) :
    expectedField M ν t ξ.μ ξ.X f =
      M * ν * ∫ u in (0 : ℝ)..t, ∫ ω, f (ξ.X u.toNNReal ω) ∂ξ.μ := by
  set φ : ℝ × ξ.Ω → ℝ := fun p => ξ.X ((t : ℝ) - p.1).toNNReal p.2 with hφ
  have hφm : Measurable φ := ξ.measurable_uncurry_sub t
  have hg : Measurable (f ∘ φ) := hf.comp hφm
  have hgC : ∀ p, |(f ∘ φ) p| ≤ C := fun p => hC _ (ξ.mem_Icc _ _)
  have h1 : expectedField M ν t ξ.μ ξ.X f =
      ∫ η, ∫ p, (f ∘ φ) p ∂η ∂poissonPointProcess (arrivalIntensity M ν t ξ.μ) := by
    unfold expectedField frequencyField
    congr 1
    funext η
    exact integral_map hφm.aemeasurable hf.aestronglyMeasurable
  have hint : Integrable (f ∘ φ) (arrivalIntensity M ν t ξ.μ) :=
    Integrable.of_bound hg.aestronglyMeasurable C
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hgC p)
  rw [h1, MathlibExt.Probability.PoissonPointProcess.integral_integral _ hg hgC]
  rw [arrivalIntensity] at hint ⊢
  rw [integral_prod _ hint, integral_smul_nnreal_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  have hcv := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => ∫ ω, f (ξ.X u.toNNReal ω) ∂ξ.μ) (a := 0) (b := (t : ℝ)) (t : ℝ)
  simp only [sub_self, sub_zero] at hcv
  simp only [Function.comp_apply, hφ]
  rw [hcv, NNReal.smul_def, smul_eq_mul]
  push_cast
  ring

/-! #### Fixation -/

-- The event `τ₁ ≠ ⊤` is almost surely the event of eventual fixation.
private theorem hittingAfter_ne_top_ae_eq :
    {ω | hittingAfter ξ.X {1} 0 ω ≠ ⊤} =ᵐ[ξ.μ] {ω | ∃ t₀ : ℝ≥0, ∀ t ≥ t₀, ξ.X t ω = 1} := by
  refine eventuallyEqSet_iff.2 ?_
  filter_upwards [ξ.isSolution.ae_stay_one] with ω hω
  simp only [ne_eq, hittingAfter_eq_top_iff, mem_singleton_iff, not_forall, not_not,
    exists_prop]
  constructor
  · rintro ⟨j, -, hj⟩
    exact ⟨j, fun t ht => hω j t ht hj⟩
  · rintro ⟨t₀, ht₀⟩
    exact ⟨t₀, zero_le, ht₀ t₀ le_rfl⟩

-- **`ℙ_x(τ₁ < ∞) = q_γ(x)`** (Kaj and Mugal 2016, Eq. (1)), from Kimura's fixation probability
-- `KimuraFixationProcess.measureReal_fixation`.
theorem measureReal_hittingAfter_ne_top :
    ξ.μ.real {ω | hittingAfter ξ.X {1} 0 ω ≠ ⊤} = kimuraFixation γ x := by
  rw [measureReal_congr ξ.hittingAfter_ne_top_ae_eq]
  exact measureReal_fixation ξ.isSolution ξ.ae_initial

-- **`ℙ*_x(τ₁ ≤ t) = ℙ_x(τ₁ ≤ t) / q_γ(x)`** (Kaj and Mugal 2016, proof of Theorem 1).
theorem conditionedFixationCDF_eq (t : ℝ≥0) :
    conditionedFixationCDF ξ.μ ξ.X t =
      ξ.μ.real {ω | hittingAfter ξ.X {1} 0 ω ≤ t} / kimuraFixation γ x := by
  set s := {ω | hittingAfter ξ.X {1} 0 ω ≠ ⊤} with hs
  set A := {ω | hittingAfter ξ.X {1} 0 ω ≤ (t : WithTop ℝ≥0)} with hA
  have hAs : A ⊆ s := fun ω (hω : hittingAfter ξ.X {1} 0 ω ≤ (t : WithTop ℝ≥0)) =>
    ne_top_of_le_ne_top WithTop.coe_ne_top hω
  have hcond : ξ.μ[A|s] = (ξ.μ s)⁻¹ * ξ.μ A := by
    rw [← cond_toMeasurable_eq, cond_apply (measurableSet_toMeasurable _ _), measure_toMeasurable,
      inter_eq_right.2 (hAs.trans (subset_toMeasurable _ _))]
  rw [conditionedFixationCDF, ← hs, ← hA, measureReal_def, hcond, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    ξ.measureReal_hittingAfter_ne_top, div_eq_inv_mul]

-- `ℙ*_x(τ₁ ≤ t) → 1` as `t → ∞`, for `x > 0`: conditioned on fixation, the diffusion fixes.
theorem tendsto_conditionedFixationCDF (hx : 0 < x) :
    Tendsto (conditionedFixationCDF ξ.μ ξ.X) atTop (𝓝 1) := by
  set s := {ω | hittingAfter ξ.X {1} 0 ω ≠ ⊤} with hs
  have hq : 0 < kimuraFixation γ x := by
    have h := strictMono_kimuraFixation γ hx
    rwa [kimuraFixation_zero_right] at h
  have hs0 : ξ.μ s ≠ 0 := by
    intro h
    have h' := ξ.measureReal_hittingAfter_ne_top
    rw [← hs, measureReal_def, h, ENNReal.toReal_zero] at h'
    linarith
  have hmono : Monotone fun t : ℝ≥0 => {ω | hittingAfter ξ.X {1} 0 ω ≤ (t : WithTop ℝ≥0)} :=
    fun a b hab ω (hω : hittingAfter ξ.X {1} 0 ω ≤ (a : WithTop ℝ≥0)) =>
      hω.trans (WithTop.coe_le_coe.2 hab)
  have hU : ⋃ t : ℝ≥0, {ω | hittingAfter ξ.X {1} 0 ω ≤ (t : WithTop ℝ≥0)} = s := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq, hs]
    constructor
    · rintro ⟨t, ht⟩
      exact ne_top_of_le_ne_top WithTop.coe_ne_top ht
    · intro h
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h
      exact ⟨r, hr ▸ le_rfl⟩
  have h := tendsto_measure_iUnion_atTop (μ := ξ.μ[|s]) hmono
  rw [hU, cond_apply_self hs0 (measure_ne_top _ _)] at h
  have h' := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  refine h'.congr fun t => ?_
  simp only [Function.comp_apply, conditionedFixationCDF, measureReal_def, hs]

-- For `ν ≥ 0` and `y ∈ (0, 1)`, the density `ν ω_γ ℙ*_x(τ₁ ≤ t) π_γ(y)` is nondecreasing in
-- `t`; with `x = 1 - y` it is the time-`t` spectrum of Kaj and Mugal.
theorem monotone_spectrum (ν : ℝ≥0) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Monotone fun t : ℝ≥0 =>
      ν * kimuraSlope γ * conditionedFixationCDF ξ.μ ξ.X t * afsKernel γ y := by
  intro a b hab
  have hc : 0 ≤ (ν : ℝ) * kimuraSlope γ := mul_nonneg ν.2 (kimuraSlope_pos γ).le
  have hm := monotone_conditionedFixationCDF ξ.μ ξ.X hab
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hc) (afsKernel_pos γ hy).le

-- For `x > 0` and all real `ν` and `y`, `ν ω_γ ℙ*_x(τ₁ ≤ t) π_γ(y) → ν ω_γ π_γ(y)` as
-- `t → ∞`; with `x = 1 - y`, `ν ≥ 0` and `y ∈ (0, 1)` (`monotone_spectrum`), the time-`t`
-- spectrum increases to the stationary spectrum.
theorem tendsto_spectrum (hx : 0 < x) (ν : ℝ) (y : ℝ) :
    Tendsto (fun t : ℝ≥0 =>
      ν * kimuraSlope γ * conditionedFixationCDF ξ.μ ξ.X t * afsKernel γ y) atTop
      (𝓝 (ν * kimuraSlope γ * afsKernel γ y)) := by
  have h := ((ξ.tendsto_conditionedFixationCDF hx).const_mul (ν * kimuraSlope γ)).mul_const
    (afsKernel γ y)
  simpa using h

/-! #### The reduction of `𝓕` to `𝓕₀` at fixed `M` -/

-- `𝔼 q_γ(X u) = q_γ(x)` for every `u`: `q_γ(X)` is a martingale.
theorem integral_kimuraFixation (u : ℝ≥0) :
    ∫ ω, kimuraFixation γ (ξ.X u ω) ∂ξ.μ = kimuraFixation γ x := by
  have h := (ξ.isSolution.integral_generator (contDiff_kimuraFixation γ) u).2
  simp only [generator_kimuraFixation, intervalIntegral.integral_zero, integral_zero] at h
  have h0 : ∫ ω, kimuraFixation γ (ξ.X 0 ω) ∂ξ.μ = kimuraFixation γ x := by
    rw [integral_congr_ae (g := fun _ => kimuraFixation γ x)
      (ξ.ae_initial.mono fun ω hω => by simp only [hω])]
    simp
  linarith

-- **The reduction of `𝓕` to `𝓕₀` at fixed `M`** (Kaj and Mugal 2016, Lemma 1, Eq. (25), in the
-- mean over the field). For paths started at `1 / M`, `f` measurable with `|f| ≤ C` on `[0, 1]`
-- and `g = f - f(1) q_γ`: `𝔼⟨𝒳^M_t, f⟩ = 𝔼⟨𝒳^M_t, g⟩ + ν f(1) M q_γ(1 / M) t`.
omit ξ in
theorem expectedField_eq_sub {M : ℕ} (ξ : WrightFisherStart.{u} γ (1 / M)) (ν t : ℝ≥0)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ C) :
    expectedField M ν t ξ.μ ξ.X f =
      expectedField M ν t ξ.μ ξ.X (fun y => f y - f 1 * kimuraFixation γ y) +
        ν * f 1 * (M * kimuraFixation γ (1 / M)) * t := by
  have hqm : Measurable (kimuraFixation γ) := (continuous_kimuraFixation γ).measurable
  have hgm : Measurable fun y => f y - f 1 * kimuraFixation γ y :=
    hf.sub (measurable_const.mul hqm)
  have hgC := abs_sub_kimuraFixation_le hC γ
  rw [ξ.expectedField_eq M ν t hf hC, ξ.expectedField_eq M ν t hgm hgC]
  have hbd : ∀ {h : ℝ → ℝ} {B : ℝ}, Measurable h → (∀ y ∈ Icc (0 : ℝ) 1, |h y| ≤ B) →
      ∀ u : ℝ, Integrable (fun ω => h (ξ.X u.toNNReal ω)) ξ.μ := fun hm hB u =>
    Integrable.of_bound (hm.comp (ξ.measurable _)).aestronglyMeasurable _
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hB _ (ξ.mem_Icc _ _))
  have hpt : ∀ u : ℝ, ∫ ω, f (ξ.X u.toNNReal ω) ∂ξ.μ =
      (∫ ω, (f (ξ.X u.toNNReal ω) - f 1 * kimuraFixation γ (ξ.X u.toNNReal ω)) ∂ξ.μ) +
        f 1 * kimuraFixation γ (1 / M) := fun u => by
    rw [integral_sub (hbd hf hC u)
      ((hbd hqm (fun y hy => abs_kimuraFixation_le_one γ hy) u).const_mul _),
      integral_const_mul, ξ.integral_kimuraFixation]
    ring
  simp_rw [hpt]
  have hA : IntervalIntegrable (fun u : ℝ =>
      ∫ ω, (f (ξ.X u.toNNReal ω) - f 1 * kimuraFixation γ (ξ.X u.toNNReal ω)) ∂ξ.μ)
      volume 0 t := by
    have hm : StronglyMeasurable fun u : ℝ =>
        ∫ ω, (f (ξ.X u.toNNReal ω) - f 1 * kimuraFixation γ (ξ.X u.toNNReal ω)) ∂ξ.μ :=
      StronglyMeasurable.integral_prod_right'
        (f := fun p : ℝ × ξ.Ω => f (ξ.X p.1.toNNReal p.2) -
          f 1 * kimuraFixation γ (ξ.X p.1.toNNReal p.2))
        (hgm.comp ξ.measurable_uncurry).stronglyMeasurable
    refine (intervalIntegrable_const (c := C + |f 1|)).mono_fun hm.aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    have hle : ‖∫ ω, (f (ξ.X u.toNNReal ω) - f 1 * kimuraFixation γ (ξ.X u.toNNReal ω)) ∂ξ.μ‖ ≤
        C + |f 1| :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact hgC _ (ξ.mem_Icc _ _)) |>.trans (by simp)
    simpa [Real.norm_eq_abs] using hle.trans (le_abs_self _)
  rw [intervalIntegral.integral_add hA intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

end WrightFisherStart

-- **The two forms of the limit agree** (Kaj and Mugal 2016, Theorem 1, Eqs. (8) and (9)): for
-- every family `η` of Wright–Fisher diffusions with selection `γ`, `η x` started at `x`, every
-- real `ν`, every `f` and every `t`,
-- `ν ω_γ ∫₀¹ f(y) ℙ*_{1-y}(τ₁ ≤ t) π_γ(y) dy = ν ∫₀¹ f(y) ℙ_{1-y}(τ₁ ≤ t) / (1 - y) π_0(y) dy`.
theorem integral_conditionedFixationCDF_eq {γ : ℝ} (ν : ℝ)
    (η : ∀ x : I, WrightFisherStart.{u} γ x) (t : ℝ≥0) (f : ℝ → ℝ) :
    ν * kimuraSlope γ *
        ∫ y : I, f y * conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t * afsKernel γ y =
      ν * ∫ y : I, f y *
        ((η (σ y)).μ.real {ω | hittingAfter (η (σ y)).X {1} 0 ω ≤ t} / (1 - y)) *
          afsKernel 0 y := by
  rw [mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : I), Measure.ae_ne volume (1 : I)] with y h0 h1
  have hy : (y : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨lt_of_le_of_ne y.2.1 fun h => h0 (Subtype.ext h.symm),
      lt_of_le_of_ne y.2.2 fun h => h1 (Subtype.ext h)⟩
  rw [(η (σ y)).conditionedFixationCDF_eq t]
  have key := kimuraSlope_mul_afsKernel_div_kimuraFixation γ hy
  have hq : kimuraFixation γ ((σ y : I) : ℝ) = kimuraFixation γ (1 - y) :=
    congrArg _ (unitInterval.coe_symm_eq y)
  rw [hq]
  set P := (η (σ y)).μ.real {ω | hittingAfter (η (σ y)).X {1} 0 ω ≤ t}
  calc kimuraSlope γ * (f y * (P / kimuraFixation γ (1 - y)) * afsKernel γ y)
      = f y * P * (kimuraSlope γ * afsKernel γ y / kimuraFixation γ (1 - y)) := by ring
    _ = f y * P * (afsKernel 0 y / (1 - y)) := by rw [key]
    _ = f y * (P / (1 - y)) * afsKernel 0 y := by ring

/-! ### The class `𝓕₀` and the limit for `f ∈ 𝓕` -/

-- `0 ≤ q_γ(y) / y ≤ ω_γ e^{2|γ|}` on `(0, 1]`, by the mean value theorem.
private theorem kimuraFixation_div_mem_Icc (γ : ℝ) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    kimuraFixation γ y / y ∈ Icc 0 (kimuraSlope γ * exp (2 * |γ|)) := by
  refine ⟨div_nonneg (kimuraFixation_nonneg γ hy.1.le) hy.1.le, ?_⟩
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (kimuraFixation γ)
    (fun z => kimuraSlope γ * exp (-2 * γ * z)) hy.1 (continuous_kimuraFixation γ).continuousOn
    (fun z _ => hasDerivAt_kimuraFixation γ z)
  rw [kimuraFixation_zero_right, sub_zero, sub_zero] at hcd
  rw [← hcd]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (kimuraSlope_pos γ).le
  have hc1 : c ≤ 1 := hc.2.le.trans hy.2
  have := neg_abs_le γ
  have := abs_nonneg γ
  nlinarith [hc.1]

-- For `f ∈ 𝓕`, `f - f(1) q_γ ∈ 𝓕₀`: it is in `𝓕` (this lemma) and vanishes at `1`
-- (`sub_kimuraFixation_one`).
theorem IsSpectrumTest.sub_kimuraFixation {f : ℝ → ℝ} (hf : IsSpectrumTest f) (γ : ℝ) :
    IsSpectrumTest fun y => f y - f 1 * kimuraFixation γ y where
  measurable := hf.measurable.sub (measurable_const.mul (continuous_kimuraFixation γ).measurable)
  bounded := by
    obtain ⟨C, hC⟩ := hf.bounded
    exact ⟨C + |f 1|, abs_sub_kimuraFixation_le hC γ⟩
  map_zero := by simp [hf.map_zero, kimuraFixation_zero_right]
  integrableOn := by
    have h2 : IntegrableOn (fun y => kimuraFixation γ y / y) (Ioc 0 1) :=
      IntegrableOn.of_bound measure_Ioc_lt_top
        ((continuous_kimuraFixation γ).measurable.div measurable_id).aestronglyMeasurable
        (kimuraSlope γ * exp (2 * |γ|))
        ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun y hy => by
          have h := kimuraFixation_div_mem_Icc γ hy
          rw [Real.norm_eq_abs, abs_of_nonneg h.1]
          exact h.2))
    refine (hf.integrableOn.sub (h2.const_mul (f 1))).congr_fun
      (fun y _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioc

-- `f(1) - f(1) q_γ(1) = 0`.
theorem sub_kimuraFixation_one (f : ℝ → ℝ) (γ : ℝ) : f 1 - f 1 * kimuraFixation γ 1 = 0 := by
  simp [kimuraFixation_one_right]

-- **Kaj and Mugal (2016), Theorem 1, for `f ∈ 𝓕`, from the case `𝓕₀`.** For Wright–Fisher
-- diffusions `ξ M` started at `1 / M` and `η x` started at `x`, every `ν`, `t` and `f ∈ 𝓕`: if, for
-- `g = f - f(1) q_γ ∈ 𝓕₀` (`IsSpectrumTest.sub_kimuraFixation`, `sub_kimuraFixation_one`),
-- `𝔼⟨𝒳^M_t, g⟩ → ν ω_γ ∫₀¹ g(y) ℙ*_{1-y}(τ₁ ≤ t) π_γ(y) dy`, the limit of the `𝓕₀` case, then
-- `𝔼⟨𝒳^M_t, f⟩ → ν ω_γ ∫₀¹ g(y) ℙ*_{1-y}(τ₁ ≤ t) π_γ(y) dy + ν f(1) ω_γ t`, by
-- `WrightFisherStart.expectedField_eq_sub` and `M q_γ(1 / M) → ω_γ` (Kaj and Mugal 2016,
-- Eq. (2)).
theorem tendsto_expectedField_of_tendsto_sub {γ : ℝ} (ν t : ℝ≥0)
    (ξ : ∀ M : ℕ, WrightFisherStart.{u} γ (1 / M)) (η : ∀ x : I, WrightFisherStart.{v} γ x)
    {f : ℝ → ℝ} (hf : IsSpectrumTest f)
    (h₀ : Tendsto (fun M : ℕ => expectedField M ν t (ξ M).μ (ξ M).X
        (fun y => f y - f 1 * kimuraFixation γ y)) atTop
      (𝓝 (ν * kimuraSlope γ * ∫ y : I, (f y - f 1 * kimuraFixation γ y) *
        conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t * afsKernel γ y))) :
    Tendsto (fun M : ℕ => expectedField M ν t (ξ M).μ (ξ M).X f) atTop
      (𝓝 (ν * kimuraSlope γ * (∫ y : I, (f y - f 1 * kimuraFixation γ y) *
          conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t * afsKernel γ y) +
        ν * f 1 * kimuraSlope γ * t)) := by
  obtain ⟨C, hC⟩ := hf.bounded
  simp_rw [fun M => (ξ M).expectedField_eq_sub ν t hf.measurable hC]
  refine h₀.add ?_
  exact ((tendsto_natCast_mul_kimuraFixation_one_div γ).const_mul ((ν : ℝ) * f 1)).mul_const
    (t : ℝ)

end Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum
