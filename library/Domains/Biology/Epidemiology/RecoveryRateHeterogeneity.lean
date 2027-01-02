/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIR
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# SIR and SEIR models with heterogeneous recovery rates

Individuals carry a trait $x$ in a probability space $\Omega$; the trait sets their recovery rate
$\gamma(x)$ and, with the trait $y$ of an infective, the transmission rate $\beta(x, y)$. The
probabilities $S(t, x)$, $I(t, x)$, $R(t, x)$ that an individual of trait $x$ is susceptible,
infectious or recovered at time $t$ solve a system of differential equations in $t$, one for each
trait, coupled through the force of infection $\int_\Omega \beta(x, y) I(t, y)\,dy$.

* `IsSIRSolution`, `IsSEIRSolution`: solutions of the trait-heterogeneous SIR and SEIR models.
* `HasHerdImmunity`: the average $\int_\Omega S(t, x)\,d\mu(x)$ of the susceptibles, their
  population average for a probability measure $\mu$, has a positive limit.
* `IsSIRSolution.homogeneous`: for a one-point trait space with constant rates, a solution is a
  solution of the Kermack–McKendrick SIR system of population size $1$, so, when its removal rate
  is nonzero, $R(0) = 0$, $S(t)$ converges and $I(t) \to 0$, it obeys the Kermack–McKendrick
  final-size equation.
* `recoveryRate_examples`: the page's four recovery-rate profiles, constant $\gamma = 1/6$, two
  equally likely groups with $\gamma \in \{0, 1/3\}$, and $\gamma(x) = x/3$ and
  $\gamma(x) = \sqrt x/4$ on $[0, 1]$, all have mean recovery rate $1/6$, and their mean recovery
  times are $6$, $\infty$, $\infty$ and $8$.
-/

public section

open MeasureTheory Filter Topology Set

namespace Domains.Biology.Epidemiology.RecoveryRateHeterogeneity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Trait-heterogeneous SIR model.** Let $\mu$ be a measure on a space $\Omega$ of individual
traits, a probability measure in the model. Individuals with trait $x$ recover at rate $\gamma(x)$,
and a susceptible with trait $x$ is infected by infectives with trait $y$ at rate $\beta(x, y)$.
Functions $S$, $I$, $R$ of a time $t$ and a trait $x$ solve the model when, for every trait $x$ and
every time $t \ge 0$:

1. $S(t, x)$, $I(t, x)$ and $R(t, x)$ are nonnegative with $S(t, x) + I(t, x) + R(t, x) = 1$: they
   are the probabilities that an individual of trait $x$ is susceptible, infectious or recovered;
2. the three functions of the trait at time $t$ are measurable;
3. as functions of time,

    $$\partial_t S(t,x) = -S(t,x)\int_\Omega \beta(x,y)I(t,y)\,d\mu(y), \qquad
    \partial_t R(t,x) = \gamma(x)I(t,x),$$

    $$\partial_t I(t,x) = S(t,x)\int_\Omega \beta(x,y)I(t,y)\,d\mu(y) - \gamma(x)I(t,x).$$

This solution notion (an arbitrary measure $\mu$, values in the probability simplex, measurability
in the trait and derivatives at every time $t \ge 0$) is introduced here.

Source: as defined on the repository page [Herd immunity in trait-heterogeneous SIR and SEIR models
holds iff the mean recovery time is
finite](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-models-with-heterogeneous-recovery-rates/herd-immunity-iff-finite-mean-recovery-time.md),
which credits [G. Turinici, *The impact of recovery rate heterogeneity in achieving herd immunity*
(Definition 1, Lemma 2, Propositions 3 and 5)][turinici2025impact]
(not read; unverified). -/
structure IsSIRSolution (μ : Measure Ω) (β : Ω → Ω → ℝ) (γ : Ω → ℝ) (S I R : ℝ → Ω → ℝ) :
    Prop where
  /-- The susceptible probabilities are nonnegative. -/
  susceptible_nonneg : ∀ t, 0 ≤ t → ∀ x, 0 ≤ S t x
  /-- The infectious probabilities are nonnegative. -/
  infected_nonneg : ∀ t, 0 ≤ t → ∀ x, 0 ≤ I t x
  /-- The recovered probabilities are nonnegative. -/
  recovered_nonneg : ∀ t, 0 ≤ t → ∀ x, 0 ≤ R t x
  /-- The three probabilities of each trait add up to one. -/
  sum_eq_one : ∀ t, 0 ≤ t → ∀ x, S t x + I t x + R t x = 1
  /-- The susceptible probabilities are measurable in the trait. -/
  measurable_susceptible : ∀ t, 0 ≤ t → Measurable (S t)
  /-- The infectious probabilities are measurable in the trait. -/
  measurable_infected : ∀ t, 0 ≤ t → Measurable (I t)
  /-- The recovered probabilities are measurable in the trait. -/
  measurable_recovered : ∀ t, 0 ≤ t → Measurable (R t)
  /-- Susceptibles are infected at the rate given by the force of infection. -/
  hasDerivAt_susceptible : ∀ x, ∀ t, 0 ≤ t →
    HasDerivAt (fun s => S s x) (-(S t x * ∫ y, β x y * I t y ∂μ)) t
  /-- Infectives gain the new infections and recover at their recovery rate. -/
  hasDerivAt_infected : ∀ x, ∀ t, 0 ≤ t →
    HasDerivAt (fun s => I s x) (S t x * ∫ y, β x y * I t y ∂μ - γ x * I t x) t
  /-- Recovered individuals accumulate at the recovery rate times the infectious probability. -/
  hasDerivAt_recovered : ∀ x, ∀ t, 0 ≤ t → HasDerivAt (fun s => R s x) (γ x * I t x) t

/-- **Trait-heterogeneous SEIR model.** Let $\mu$ be a measure on a space $\Omega$ of individual
traits, a probability measure in the model. Individuals with trait $x$ leave the exposed class at
rate $\alpha(x)$ and recover at rate $\gamma(x)$, and a susceptible with trait $x$ is infected by
infectives with trait $y$ at rate $\beta(x, y)$. Functions $S$, $E$, $I$, $R$ of a time $t$ and a
trait $x$ solve the model when, for every trait $x$ and every time $t \ge 0$:

1. $S(t, x)$, $E(t, x)$, $I(t, x)$ and $R(t, x)$ are nonnegative and add up to $1$: they are the
   probabilities that an individual of trait $x$ is susceptible, exposed, infectious or recovered;
2. the four functions of the trait at time $t$ are measurable;
3. as functions of time, with the force of infection
   $\lambda(t, x) = \int_\Omega \beta(x,y)I(t,y)\,d\mu(y)$,

    $$\partial_t S = -S\lambda, \qquad \partial_t E = S\lambda - \alpha E, \qquad
    \partial_t I = \alpha E - \gamma I, \qquad \partial_t R = \gamma I.$$

These equations, in which the exposed leave for the infectious class, and the solution notion (an
arbitrary measure $\mu$, values in the probability simplex, measurability in the trait and
derivatives at every time $t \ge 0$) are introduced here.

Source: as defined on the repository page [Herd immunity in trait-heterogeneous SIR and SEIR models
holds iff the mean recovery time is
finite](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-models-with-heterogeneous-recovery-rates/herd-immunity-iff-finite-mean-recovery-time.md),
which credits [G. Turinici, *The impact of recovery rate heterogeneity in achieving herd immunity*
(Definition 1, Lemma 2, Propositions 3 and 5)][turinici2025impact]
(not read; unverified). -/
structure IsSEIRSolution (μ : Measure Ω) (β : Ω → Ω → ℝ) (α γ : Ω → ℝ)
    (S E I R : ℝ → Ω → ℝ) : Prop where
  /-- The susceptible probabilities are nonnegative. -/
  susceptible_nonneg : ∀ t, 0 ≤ t → ∀ x, 0 ≤ S t x
  /-- The exposed probabilities are nonnegative. -/
  exposed_nonneg : ∀ t, 0 ≤ t → ∀ x, 0 ≤ E t x
  /-- The infectious probabilities are nonnegative. -/
  infected_nonneg : ∀ t, 0 ≤ t → ∀ x, 0 ≤ I t x
  /-- The recovered probabilities are nonnegative. -/
  recovered_nonneg : ∀ t, 0 ≤ t → ∀ x, 0 ≤ R t x
  /-- The four probabilities of each trait add up to one. -/
  sum_eq_one : ∀ t, 0 ≤ t → ∀ x, S t x + E t x + I t x + R t x = 1
  /-- The susceptible probabilities are measurable in the trait. -/
  measurable_susceptible : ∀ t, 0 ≤ t → Measurable (S t)
  /-- The exposed probabilities are measurable in the trait. -/
  measurable_exposed : ∀ t, 0 ≤ t → Measurable (E t)
  /-- The infectious probabilities are measurable in the trait. -/
  measurable_infected : ∀ t, 0 ≤ t → Measurable (I t)
  /-- The recovered probabilities are measurable in the trait. -/
  measurable_recovered : ∀ t, 0 ≤ t → Measurable (R t)
  /-- Susceptibles are infected at the rate given by the force of infection. -/
  hasDerivAt_susceptible : ∀ x, ∀ t, 0 ≤ t →
    HasDerivAt (fun s => S s x) (-(S t x * ∫ y, β x y * I t y ∂μ)) t
  /-- The exposed gain the new infections and leave at their exit rate. -/
  hasDerivAt_exposed : ∀ x, ∀ t, 0 ≤ t →
    HasDerivAt (fun s => E s x) (S t x * ∫ y, β x y * I t y ∂μ - α x * E t x) t
  /-- Infectives gain the exposed who leave their class and recover at their recovery rate. -/
  hasDerivAt_infected : ∀ x, ∀ t, 0 ≤ t →
    HasDerivAt (fun s => I s x) (α x * E t x - γ x * I t x) t
  /-- Recovered individuals accumulate at the recovery rate times the infectious probability. -/
  hasDerivAt_recovered : ∀ x, ∀ t, 0 ≤ t → HasDerivAt (fun s => R s x) (γ x * I t x) t

/-- **Herd immunity property.** For a measure $\mu$ on a space $\Omega$ of traits and functions $S$
of a time $t$ and a trait $x$, the herd immunity property holds when
$S(t) = \int_\Omega S(t, x)\,d\mu(x)$, the population average of the susceptibles when $\mu$ is a
probability measure, has a positive limit $S(\infty) = \lim_{t \to \infty} S(t) > 0$: the
epidemic burns out before infecting everyone.

Allowing an arbitrary measure $\mu$ is introduced here.

Source: as defined on the repository page [Herd immunity in trait-heterogeneous SIR and SEIR models
holds iff the mean recovery time is
finite](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-models-with-heterogeneous-recovery-rates/herd-immunity-iff-finite-mean-recovery-time.md),
which credits [G. Turinici, *The impact of recovery rate heterogeneity in achieving herd immunity*
(Definition 1, Lemma 2, Propositions 3 and 5)][turinici2025impact]
(not read; unverified). -/
def HasHerdImmunity (μ : Measure Ω) (S : ℝ → Ω → ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ Tendsto (fun t => ∫ x, S t x ∂μ) atTop (𝓝 L)

-- Unfolds the unexposed definition, for computations in the tests.
theorem hasHerdImmunity_iff {μ : Measure Ω} {S : ℝ → Ω → ℝ} :
    HasHerdImmunity μ S ↔ ∃ L : ℝ, 0 < L ∧ Tendsto (fun t => ∫ x, S t x ∂μ) atTop (𝓝 L) := by
  rw [HasHerdImmunity]

-- The homogeneous case: on a one-point trait space with constant rates `b` and `g`, a solution
-- of the trait-heterogeneous SIR model is a solution of the Kermack–McKendrick SIR system with
-- transmission rate `b`, removal rate `g` and population size `1`, so for `g ≠ 0`, `R(0) = 0`,
-- `S(t) → S∞` and `I(t) → 0` it obeys the Kermack–McKendrick final-size equation
-- `S∞ = S(0) * exp (-(b / g) * (1 - S∞))`.
theorem IsSIRSolution.homogeneous {S I R : ℝ → Unit → ℝ} {b g : ℝ}
    (h : IsSIRSolution (Measure.dirac ()) (fun _ _ => b) (fun _ => g) S I R) :
    MathlibExt.Biology.Epidemiology.SIR.IsSolution b g 1 (fun t => S t ()) (fun t => I t ())
        (fun t => R t ()) ∧
      (g ≠ 0 → R 0 () = 0 → ∀ Sinf : ℝ, Tendsto (fun t => S t ()) atTop (𝓝 Sinf) →
        Tendsto (fun t => I t ()) atTop (𝓝 0) →
        Sinf = S 0 () * Real.exp (-(b / g * (1 - Sinf) / 1))) := by
  have hforce : ∀ t, ∫ y, (fun _ _ => b : Unit → Unit → ℝ) () y * I t y ∂(Measure.dirac ()) =
      b * I t () := fun t => by
    rw [integral_dirac]
  have hsol : MathlibExt.Biology.Epidemiology.SIR.IsSolution b g 1 (fun t => S t ())
      (fun t => I t ()) (fun t => R t ()) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => h.hasDerivAt_recovered () t ht⟩
    · have := h.hasDerivAt_susceptible () t ht
      rw [hforce] at this
      convert this using 1
      ring
    · have := h.hasDerivAt_infected () t ht
      rw [hforce] at this
      convert this using 1
      ring
  refine ⟨hsol, fun hg hR0 Sinf hS hI => ?_⟩
  have hN : S 0 () + I 0 () + R 0 () = 1 := h.sum_eq_one 0 le_rfl ()
  exact hsol.final_size_eq hg hN hR0 hS hI

-- The page's four recovery-rate profiles: constant `γ = 1/6` on a one-point trait space, two
-- equally likely groups with `γ ∈ {0, 1/3}`, and `γ x = x / 3` and `γ x = √x / 4` on `[0, 1]`
-- with Lebesgue measure. Each has mean recovery rate `1/6`; the mean recovery times
-- `∫ 1 / γ` (with `1 / 0 = ∞`) are `6`, `∞`, `∞` and `8`.
theorem recoveryRate_examples :
    ((∫ _x, (1 / 6 : ℝ) ∂(Measure.dirac ())) = 1 / 6 ∧
      ∫⁻ _x, (ENNReal.ofReal (1 / 6))⁻¹ ∂(Measure.dirac ()) = 6) ∧
    ((∫ x, (if x then (1 / 3 : ℝ) else 0) ∂((1 / 2 : ENNReal) •
        (Measure.dirac false + Measure.dirac true))) = 1 / 6 ∧
      ∫⁻ x, (ENNReal.ofReal (if x then (1 / 3 : ℝ) else 0))⁻¹ ∂((1 / 2 : ENNReal) •
        (Measure.dirac false + Measure.dirac true)) = ⊤) ∧
    (∫ x in Icc (0 : ℝ) 1, x / 3 = 1 / 6 ∧
      ∫⁻ x in Icc (0 : ℝ) 1, (ENNReal.ofReal (x / 3))⁻¹ = ⊤) ∧
    (∫ x in Icc (0 : ℝ) 1, Real.sqrt x / 4 = 1 / 6 ∧
      ∫⁻ x in Icc (0 : ℝ) 1, (ENNReal.ofReal (Real.sqrt x / 4))⁻¹ = 8) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp
  · rw [lintegral_dirac, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  · rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac]
    norm_num
  · rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    simp
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp [intervalIntegral.integral_div, integral_id]
    norm_num
  · have hnot : ¬ IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 1) := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      norm_num
    have hmeas : AEStronglyMeasurable (fun x : ℝ => x ^ (-1 : ℝ)) (volume.restrict (Ioo 0 1)) :=
      (ContinuousOn.rpow_const (s := Ioo (0 : ℝ) 1) continuousOn_id
        fun x hx => Or.inl (ne_of_gt hx.1)).aestronglyMeasurable measurableSet_Ioo
    have hinf : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ)) = ⊤ := by
      by_contra h
      apply hnot
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal]
      · exact lt_top_iff_ne_top.2 h
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact Real.rpow_nonneg hx.1.le _
    refine eq_top_iff.2 (le_trans (le_of_eq hinf.symm) ?_)
    calc ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ))
        ≤ ∫⁻ x in Ioo (0 : ℝ) 1, (ENNReal.ofReal (x / 3))⁻¹ := by
          refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
          rw [← ENNReal.ofReal_inv_of_pos (by linarith [hx.1]), Real.rpow_neg_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_div, le_div_iff₀ hx.1, inv_mul_cancel₀ hx.1.ne']
          norm_num
      _ ≤ ∫⁻ x in Icc (0 : ℝ) 1, (ENNReal.ofReal (x / 3))⁻¹ :=
          lintegral_mono_set Ioo_subset_Icc_self
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_div]
    have h := integral_rpow (a := 0) (b := 1) (r := 1 / 2) (Or.inl (by norm_num))
    simp_rw [← Real.sqrt_eq_rpow] at h
    rw [h]
    norm_num
  · have hint : IntegrableOn (fun x : ℝ => 4 * x ^ (-(1 / 2) : ℝ)) (Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2))
        (by norm_num)).1).const_mul 4
    have hval : ∫ x in Ioc (0 : ℝ) 1, 4 * x ^ (-(1 / 2) : ℝ) = 8 := by
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num))]
      norm_num
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      setLIntegral_congr_fun measurableSet_Ioc
        (g := fun x => ENNReal.ofReal (4 * x ^ (-(1 / 2) : ℝ))) (fun x hx => by
          have hx0 : 0 < x := hx.1
          rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
          congr 1
          rw [Real.sqrt_eq_rpow, Real.rpow_neg hx0.le, inv_div]
          ring),
      ← ofReal_integral_eq_lintegral_ofReal hint, hval]
    · norm_num
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg hx.1.le _)

end Domains.Biology.Epidemiology.RecoveryRateHeterogeneity
