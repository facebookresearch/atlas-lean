/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIR
public import MathlibExt.Probability.Distributions.StudentT
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Domains.Biology.Epidemiology.SIRExistence
import MathlibExt.MeasureTheory.Measure.PiWithDensity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Discrete-time SIR model with change points and a reporting delay

This module defines the discrete-time SIR inference model of Dehning et al. and constructs it
(`discreteTimeSIRModel`). The counts follow one-day forward Euler updates of the SIR equations,
with a spreading rate that moves linearly between its values over ramps centred at the change
points. The reports are the new incidence delayed by the reporting delay, interpolated linearly
between days and modulated weekly. The observations are independent Student-`t₄` reports, and
the posterior updates a prior by their product likelihood.

## Main definitions

* `Params`, `Input`: the parameters and the admissible inputs.
* `ramp`, `transmission`: the ramps and the joined spreading rate.
* `weekly`, `dailyAt`, `observationDay`: the weekly multiplier, the linear interpolation of daily
  values and the observation days.
* `studentTReportLaw`, `reportLikelihood`, `windowLikelihood`: the report law, its density and
  the product likelihood of a window of observations.
* `Model`: the model's objects, laws and properties.
* `discreteTimeSIRModel`: the model.

## Construction

The counts are `eulerCounts` and the reports are `modelReports`. The base functions are the
forward-global solutions of the SIR system that
`MathlibExt.Biology.Epidemiology.SIR.exists_isSolution_nonneg` provides. The image of Student's
`t` law with four degrees of freedom under `z ↦ C + σ √C z` has density `reportLikelihood C σ`,
and its variance is `2 σ² C`, as that `t` law has mean `0` and second moment `2`. The
observations are the products of the report laws, and the posterior is the prior with density
likelihood divided by evidence. The transient dip holds for `dipInput`: population `1`, initial
counts `(9/10, 1/10, 0)`, rates `1` and `1/2`, one change at `1/2` with duration `1/2`, and
recovery rate `1/10`; the new incidence on day `2` is below those on days `1` and `3`.

## References

* [J. Dehning, J. Zierenberg, F. P. Spitzner, M. Wibral, J. P. Neto, M. Wilczek and
  V. Priesemann, *Inferring change points in the spread of COVID-19 reveals the effectiveness of
  interventions* (Materials and Methods, Eqs. (1)–(5) and the likelihood in "MCMC sampling
  details")][dehning2020inferring].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace WantedExt.Biology.DiscreteTimeSIRChangePointsWanted

/-- Parameters of the model, with time in days: `n + 1` spreading rates `rates 0, …, rates n`,
change-point times `times i` and ramp durations `durations i` for `i < n`, the recovery rate
`recovery`, the reporting delay `delay`, the noise scale `noise`, the initial number of infected
`infected0`, the weekly amplitude `weekend` and the weekly phase `phase`. -/
structure Params (n : ℕ) where
  rates : Fin (n + 1) → ℝ
  times : Fin n → ℝ
  durations : Fin n → ℝ
  recovery : ℝ
  delay : ℝ
  noise : ℝ
  infected0 : ℝ
  weekend : ℝ
  phase : ℝ

/-- `ramp c Δ t = max 0 (min 1 ((t - (c - Δ / 2)) / Δ))`: for `Δ > 0` it is `0` up to `c - Δ / 2`,
rises linearly to `1` at `c + Δ / 2` and stays `1`; with `x / 0 = 0` it is `0` everywhere when
`Δ = 0`. -/
noncomputable def ramp (center duration t : ℝ) : ℝ :=
  max 0 (min 1 ((t - (center - duration / 2)) / duration))

/-- The joined spreading rate
`rates 0 + ∑_{i < n} (rates (i + 1) - rates i) * ramp (times i) (durations i) t`: for
`durations i > 0`, each change moves the rate from `rates i` to `rates (i + 1)` over a window of
length `durations i` centred at `times i`, and changes whose windows overlap are added. -/
noncomputable def transmission (n : ℕ) (p : Params n) (t : ℝ) : ℝ :=
  p.rates 0 + ∑ i, (p.rates i.succ - p.rates i.castSucc) *
    ramp (p.times i) (p.durations i) t

/-- An input: a number `n` of change points, parameters `Params n`, a population `N > 0` and initial
counts `S₀, I₀, R₀ ≥ 0` with `S₀ + I₀ + R₀ = N` (`I₀` is `params.infected0`), positive rates,
strictly increasing change-point times, positive durations, a joined rate
`transmission n params t > 0` for every `t`, recovery rate `μ > 0`, delay `D ≥ 0`, noise `σ > 0` and
weekly amplitude in `[0, 1]`. -/
structure Input where
  changes : ℕ
  params : Params changes
  population : ℝ
  susceptible0 : ℝ
  recovered0 : ℝ
  population_pos : 0 < population
  initial_nonneg : 0 ≤ susceptible0 ∧ 0 ≤ params.infected0 ∧ 0 ≤ recovered0
  initial_total : susceptible0 + params.infected0 + recovered0 = population
  rates_pos : ∀ i, 0 < params.rates i
  times_ordered : StrictMono params.times
  durations_pos : ∀ i, 0 < params.durations i
  transmission_pos : ∀ t, 0 < transmission changes params t
  recovery_pos : 0 < params.recovery
  delay_nonneg : 0 ≤ params.delay
  noise_pos : 0 < params.noise
  weekend_mem : params.weekend ∈ Set.Icc (0 : ℝ) 1

/-- The weekly reporting multiplier `1 - f(t)`, where
`f(t) = (1 - f_w) (1 - |sin (π t / 7 - Φ_w / 2)|)` with `f_w` the input's weekly amplitude and `Φ_w`
its weekly phase. -/
noncomputable def weekly (a : Input) (t : ℝ) : ℝ :=
  1 - (1 - a.params.weekend) *
    (1 - |sin (π / 7 * t - a.params.phase / 2)|)

/-- Linear interpolation of a sequence `daily` recorded on days `k + 1`: `daily 0` for `t ≤ 1`, and
otherwise `(1 - w) daily k + w daily (k + 1)` with `k = ⌊t - 1⌋` and `w = t - 1 - k`. Before day
`1`, the first value is held constant; no independent prehistory is supplied. -/
noncomputable def dailyAt (daily : ℕ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 1 then daily 0 else
    let k := Nat.floor (t - 1)
    let weight := t - 1 - (k : ℝ)
    (1 - weight) * daily k + weight * daily (k + 1)

/-- The `i`-th observation day `start + i + 1`, as a real number; observations start on day
`start + 1`. -/
def observationDay (start i : ℕ) : ℝ :=
  (start + i + 1 : ℕ)

/-- The law of `mean + scale * Z` for `Z` with Student's `t` law with four degrees of freedom
(`studentTMeasure 4`, density `(3/8) (1 + z² / 4)^(-5/2)`): the image of that law under
`z ↦ mean + scale * z`. -/
noncomputable def studentTReportLaw (mean scale : ℝ) : Measure ℝ :=
  (studentTMeasure 4).map (fun z => mean + scale * z)

/-- The Student-`t₄` report density with location `mean` and scale `s = noise * √mean`,
`3 / (8 s) * (1 + ((observation - mean) / s)² / 4)^(-5/2)`, when `mean > 0` and `noise > 0`, and `0`
otherwise. -/
noncomputable def reportLikelihood (mean noise observation : ℝ) : ℝ≥0∞ :=
  if 0 < mean ∧ 0 < noise then
    ENNReal.ofReal (3 / (8 * (noise * sqrt mean)) *
      (1 + ((observation - mean) / (noise * sqrt mean)) ^ 2 / 4) ^ (-(5 : ℝ) / 2))
  else 0

/-- The product likelihood of `m` observations `observed i` on the days `start + i + 1`, `i < m`:
the product over `i` of `reportLikelihood (reports a (start + i + 1)) σ (observed i)`, with `σ` the
input's noise. -/
noncomputable def windowLikelihood (reports : Input → ℝ → ℝ) (a : Input)
    (start m : ℕ) (observed : Fin m → ℝ) : ℝ≥0∞ :=
  ∏ i : Fin m, reportLikelihood (reports a (observationDay start i.val))
    a.params.noise (observed i)

/-- The model's objects and laws, with time in days. Counts `S_k`, `I_k`, `R_k` start from the
input's initial counts; the incidence `incidence a k = λ(k) S_k I_k / N` is the new incidence on day
`k + 1`, with the joined rate `λ` read at day `k`; the removals are `μ I_k`; the Euler updates are
`S_{k+1} = S_k - incidence a k`, `R_{k+1} = R_k + μ I_k`, `I_{k+1} = I_k + incidence a k - μ I_k`;
and `S_k + I_k + R_k = N`. Base functions solve the SIR system with rate `rates 0`, recovery rate
`μ` and population `N` (`SIR.IsSolution`) from the same counts. The unmodulated reports are
`dailyAt (incidence a) (t - D)` and the reports are `weekly a t` times them. The report, observation
and posterior fields and the five property fields (linearised growth, delay locality, the two
turning fields and the transient dip) hold under the hypotheses stated in the docstring of
`discreteTimeSIRModel`. The observations, the posterior and the base functions for `t < 0` are not
constrained outside those hypotheses. -/
structure Model where
  susceptible : Input → ℕ → ℝ
  infected : Input → ℕ → ℝ
  recovered : Input → ℕ → ℝ
  incidence : Input → ℕ → ℝ
  removals : Input → ℕ → ℝ
  initial : ∀ a, susceptible a 0 = a.susceptible0 ∧
    infected a 0 = a.params.infected0 ∧ recovered a 0 = a.recovered0
  incidence_eq : ∀ a k, incidence a k =
    transmission a.changes a.params k * (susceptible a k / a.population) * infected a k
  removals_eq : ∀ a k, removals a k = a.params.recovery * infected a k
  susceptible_step : ∀ a k, susceptible a (k + 1) = susceptible a k - incidence a k
  recovered_step : ∀ a k, recovered a (k + 1) = recovered a k + removals a k
  infected_step : ∀ a k, infected a (k + 1) = infected a k + incidence a k - removals a k
  closed : ∀ a k, susceptible a k + infected a k + recovered a k = a.population
  baseSusceptible : Input → ℝ → ℝ
  baseInfected : Input → ℝ → ℝ
  baseRecovered : Input → ℝ → ℝ
  base_solution : ∀ a, MathlibExt.Biology.Epidemiology.SIR.IsSolution
    (a.params.rates 0) a.params.recovery a.population
    (baseSusceptible a) (baseInfected a) (baseRecovered a)
  base_initial : ∀ a, baseSusceptible a 0 = a.susceptible0 ∧
    baseInfected a 0 = a.params.infected0 ∧ baseRecovered a 0 = a.recovered0
  linearized_growth : ∀ (a : Input) (f : ℝ → ℝ), a.changes = 0 →
    f 0 = a.params.infected0 →
    (∀ t, 0 ≤ t → HasDerivAt f ((a.params.rates 0 - a.params.recovery) * f t) t) →
    ∀ t, 0 ≤ t →
      f t = a.params.infected0 * exp ((a.params.rates 0 - a.params.recovery) * t) ∧
      (0 < a.params.infected0 →
        (0 < deriv f t ↔ a.params.recovery < a.params.rates 0) ∧
        (deriv f t < 0 ↔ a.params.rates 0 < a.params.recovery))
  unmodulated : Input → ℝ → ℝ
  reports : Input → ℝ → ℝ
  unmodulated_eq : ∀ a t, unmodulated a t = dailyAt (incidence a) (t - a.params.delay)
  reports_eq : ∀ a t, reports a t = weekly a t * unmodulated a t
  delay_locality : ∀ (a b : Input) (cutoff t : ℝ),
    a.population = b.population → a.susceptible0 = b.susceptible0 →
    a.params.infected0 = b.params.infected0 → a.recovered0 = b.recovered0 →
    a.params.recovery = b.params.recovery → a.params.delay = b.params.delay →
    (∀ k : ℕ, (k : ℝ) < cutoff →
      transmission a.changes a.params k = transmission b.changes b.params k) →
    a.params.delay < t → t < cutoff + a.params.delay →
      unmodulated a t = unmodulated b t ∧
      (a.params.weekend = b.params.weekend → a.params.phase = b.params.phase →
        reports a t = reports b t)
  infected_turning : ∀ (a : Input) (cutoff : ℕ),
    (∀ k, cutoff ≤ k → transmission a.changes a.params k < a.params.recovery) →
    (∀ k, cutoff ≤ k → 0 ≤ susceptible a k ∧
      susceptible a k ≤ a.population ∧ 0 < infected a k) →
    ∀ k, cutoff ≤ k → infected a (k + 1) < infected a k
  incidence_turning : ∀ (a : Input) (cutoff : ℕ),
    (∀ k, cutoff ≤ k → transmission a.changes a.params k < a.params.recovery ∧
      transmission a.changes a.params (k + 1) ≤ transmission a.changes a.params k) →
    (∀ k, cutoff ≤ k → 0 < susceptible a k ∧ 0 < infected a k ∧ 0 ≤ recovered a k) →
    (∀ k, cutoff ≤ k → incidence a (k + 1) < incidence a k) ∧
    (∀ s t : ℝ, (cutoff : ℝ) + 1 + a.params.delay ≤ s → s < t →
      unmodulated a t < unmodulated a s)
  local_density : ∀ a t, a.params.delay < t → 0 < reports a t →
    studentTReportLaw (reports a t) (a.params.noise * sqrt (reports a t)) =
      volume.withDensity (reportLikelihood (reports a t) a.params.noise)
  local_variance : ∀ a t, a.params.delay < t → 0 < reports a t →
    variance (fun x : ℝ => x)
      (studentTReportLaw (reports a t) (a.params.noise * sqrt (reports a t))) =
        2 * a.params.noise ^ 2 * reports a t
  observations : (a : Input) → (start m : ℕ) → Measure (Fin m → ℝ)
  observations_eq : ∀ a start m, a.params.delay < observationDay start 0 →
    (∀ i : Fin m, 0 < reports a (observationDay start i.val)) →
    observations a start m = Measure.pi (fun i : Fin m =>
      studentTReportLaw (reports a (observationDay start i.val))
        (a.params.noise * sqrt (reports a (observationDay start i.val))))
  observations_independent : ∀ a start m, a.params.delay < observationDay start 0 →
    (∀ i : Fin m, 0 < reports a (observationDay start i.val)) →
    iIndepFun (fun i : Fin m => fun x : Fin m → ℝ => x i) (observations a start m)
  observations_density : ∀ a start m, a.params.delay < observationDay start 0 →
    (∀ i : Fin m, 0 < reports a (observationDay start i.val)) →
    observations a start m = (Measure.pi (fun _ : Fin m => (volume : Measure ℝ))).withDensity
      (windowLikelihood reports a start m)
  posterior : (Θ : Type) → [MeasurableSpace Θ] →
    (Θ → Input) → Measure Θ → (start m : ℕ) → (Fin m → ℝ) → Measure Θ
  posterior_eq : ∀ (Θ : Type) [MeasurableSpace Θ] (parameters : Θ → Input)
    (prior : Measure Θ) (start m : ℕ) (observed : Fin m → ℝ),
    let likelihood := fun θ => windowLikelihood reports (parameters θ) start m observed
    let evidence := ∫⁻ θ, likelihood θ ∂prior
    IsProbabilityMeasure prior →
    (∀ᵐ θ ∂prior, (parameters θ).params.delay < observationDay start 0 ∧
      ∀ i : Fin m, 0 < reports (parameters θ) (observationDay start i.val)) →
    Measurable likelihood → 0 < evidence → evidence ≠ ⊤ →
    posterior Θ parameters prior start m observed =
      prior.withDensity (fun θ => likelihood θ / evidence)
  transient_dip : ∃ a : Input, a.changes = 1 ∧
    (∀ t, a.params.recovery < transmission a.changes a.params t) ∧
    ∃ i : Fin a.changes, a.params.durations i < 1 ∧
      ∃ k : ℕ, ramp (a.params.times i) (a.params.durations i) k = 0 ∧
        ramp (a.params.times i) (a.params.durations i) (k + 1) = 1 ∧
        (∀ j, j ≤ k + 3 →
          0 < susceptible a j ∧ 0 < infected a j ∧ 0 ≤ recovered a j) ∧
        incidence a (k + 1) < incidence a k ∧
        incidence a (k + 1) < incidence a (k + 2)


/-! ### The Euler updates -/

-- The counts `(S_k, I_k, R_k)` of the one-day forward Euler updates from the input's initial
-- counts, with the joined spreading rate read at day `k`: the new incidence
-- `λ(k) S_k I_k / N` leaves `S`, the removals `μ I_k` leave `I` for `R`.
noncomputable def eulerCounts (a : Input) : ℕ → ℝ × ℝ × ℝ
  | 0 => (a.susceptible0, a.params.infected0, a.recovered0)
  | k + 1 =>
    let x := eulerCounts a k
    let new := transmission a.changes a.params k * (x.1 / a.population) * x.2.1
    (x.1 - new, x.2.1 + new - a.params.recovery * x.2.1, x.2.2 + a.params.recovery * x.2.1)

-- The new incidence `λ(k) S_k I_k / N` of day `k + 1`.
noncomputable def newIncidence (a : Input) (k : ℕ) : ℝ :=
  transmission a.changes a.params k * ((eulerCounts a k).1 / a.population) *
    (eulerCounts a k).2.1

-- The reports: the weekly multiplier times the new incidence interpolated at `t - D`.
noncomputable def modelReports (a : Input) (t : ℝ) : ℝ :=
  weekly a t * dailyAt (newIncidence a) (t - a.params.delay)

private theorem eulerCounts_succ (a : Input) (k : ℕ) :
    eulerCounts a (k + 1) = ((eulerCounts a k).1 - newIncidence a k,
      (eulerCounts a k).2.1 + newIncidence a k - a.params.recovery * (eulerCounts a k).2.1,
      (eulerCounts a k).2.2 + a.params.recovery * (eulerCounts a k).2.1) :=
  rfl

private theorem eulerCounts_total (a : Input) (k : ℕ) :
    (eulerCounts a k).1 + (eulerCounts a k).2.1 + (eulerCounts a k).2.2 = a.population := by
  induction k with
  | zero => exact a.initial_total
  | succ k ih =>
    rw [eulerCounts_succ]
    dsimp only
    linarith

-- Inputs with the same population, initial counts and recovery rate, whose joined rates agree on
-- the days `k < cutoff`, have the same counts on the days `k < cutoff + 1`.
private theorem eulerCounts_congr {a b : Input} {cutoff : ℝ} (hN : a.population = b.population)
    (hS : a.susceptible0 = b.susceptible0) (hI : a.params.infected0 = b.params.infected0)
    (hR : a.recovered0 = b.recovered0) (hμ : a.params.recovery = b.params.recovery)
    (hrate : ∀ k : ℕ, (k : ℝ) < cutoff →
      transmission a.changes a.params k = transmission b.changes b.params k) :
    ∀ k : ℕ, (k : ℝ) < cutoff + 1 → eulerCounts a k = eulerCounts b k := by
  intro k
  induction k with
  | zero =>
    intro _
    change (a.susceptible0, a.params.infected0, a.recovered0) =
      (b.susceptible0, b.params.infected0, b.recovered0)
    rw [hS, hI, hR]
  | succ k ih =>
    intro hk
    have hk' : (k : ℝ) < cutoff := by push_cast at hk; linarith
    have hx := ih (by linarith)
    have hnew : newIncidence a k = newIncidence b k := by
      simp only [newIncidence, hx, hrate k hk', hN]
    rw [eulerCounts_succ, eulerCounts_succ, hx, hnew, hμ]

private theorem newIncidence_pos (a : Input) {k : ℕ} (hS : 0 < (eulerCounts a k).1)
    (hI : 0 < (eulerCounts a k).2.1) : 0 < newIncidence a k :=
  mul_pos (mul_pos (a.transmission_pos k) (div_pos hS a.population_pos)) hI

-- Below the recovery rate, with `S_k ≤ N` and `I_k > 0`, the infected decrease.
private theorem infected_succ_lt (a : Input) {k : ℕ}
    (hrate : transmission a.changes a.params k < a.params.recovery)
    (hSN : (eulerCounts a k).1 ≤ a.population)
    (hI : 0 < (eulerCounts a k).2.1) :
    (eulerCounts a (k + 1)).2.1 < (eulerCounts a k).2.1 := by
  have hfrac : transmission a.changes a.params k * ((eulerCounts a k).1 / a.population) ≤
      transmission a.changes a.params k :=
    mul_le_of_le_one_right (a.transmission_pos k).le ((div_le_one a.population_pos).2 hSN)
  have hlt := mul_lt_mul_of_pos_right (hfrac.trans_lt hrate) hI
  rw [eulerCounts_succ]
  dsimp only
  rw [newIncidence]
  linarith

/-! ### Linear interpolation -/

-- Sequences that agree at the indices `k < c` have the same interpolation on `(0, c)`.
private theorem dailyAt_congr {d d' : ℕ → ℝ} {c u : ℝ} (h : ∀ k : ℕ, (k : ℝ) < c → d k = d' k)
    (hu0 : 0 < u) (huc : u < c) : dailyAt d u = dailyAt d' u := by
  unfold dailyAt
  split_ifs with hu1
  · exact h 0 (by rw [Nat.cast_zero]; linarith)
  · rw [not_le] at hu1
    have hfl : (Nat.floor (u - 1) : ℝ) ≤ u - 1 := Nat.floor_le (by linarith)
    dsimp only
    rw [h _ (by linarith), h _ (by push_cast; linarith)]

private theorem dailyAt_of_one_le (d : ℕ → ℝ) {u : ℝ} (hu : 1 ≤ u) :
    dailyAt d u = (1 - (u - 1 - (Nat.floor (u - 1) : ℝ))) * d (Nat.floor (u - 1)) +
      (u - 1 - (Nat.floor (u - 1) : ℝ)) * d (Nat.floor (u - 1) + 1) := by
  unfold dailyAt
  split_ifs with hu1
  · obtain rfl : u = 1 := le_antisymm hu1 hu
    simp
  · rfl

-- The interpolation of a sequence decreasing strictly from index `c` on decreases strictly on
-- `[c + 1, ∞)`.
private theorem dailyAt_lt {d : ℕ → ℝ} {c : ℕ} (hd : ∀ k, c ≤ k → d (k + 1) < d k) {s t : ℝ}
    (hs : (c : ℝ) + 1 ≤ s) (hst : s < t) : dailyAt d t < dailyAt d s := by
  have hanti : ∀ i j, c ≤ i → i ≤ j → d j ≤ d i := by
    intro i j hci hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (hd j (hci.trans hij)).le.trans ih
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rw [dailyAt_of_one_le d (by linarith), dailyAt_of_one_le d (by linarith)]
  have hks : c ≤ Nat.floor (s - 1) := Nat.le_floor (by linarith)
  have hkst : Nat.floor (s - 1) ≤ Nat.floor (t - 1) := Nat.floor_le_floor (by linarith)
  have hs0 : (Nat.floor (s - 1) : ℝ) ≤ s - 1 := Nat.floor_le (by linarith)
  have hs1 : s - 1 < Nat.floor (s - 1) + 1 := Nat.lt_floor_add_one (s - 1)
  have ht0 : (Nat.floor (t - 1) : ℝ) ≤ t - 1 := Nat.floor_le (by linarith)
  have ht1 : t - 1 < Nat.floor (t - 1) + 1 := Nat.lt_floor_add_one (t - 1)
  rcases eq_or_lt_of_le hkst with heq | hlt
  · rw [← heq]
    have hdec := hd _ hks
    nlinarith [mul_pos (sub_pos.2 hst) (sub_pos.2 hdec)]
  · have h1 := mul_pos (show 0 < 1 - (s - 1 - (Nat.floor (s - 1) : ℝ)) by linarith)
      (sub_pos.2 (hd _ hks))
    have h2 := mul_nonneg (show 0 ≤ t - 1 - (Nat.floor (t - 1) : ℝ) by linarith)
      (sub_nonneg.2 (hd _ (hks.trans hkst)).le)
    have h3 : d (Nat.floor (t - 1)) ≤ d (Nat.floor (s - 1) + 1) := hanti _ _ (by omega) hlt
    nlinarith

/-! ### Student's `t` law with four degrees of freedom -/

private theorem studentTMeasure_four :
    studentTMeasure 4 = volume.withDensity fun z =>
      ENNReal.ofReal (3 / 8 * (1 + z ^ 2 / 4) ^ (-(5 : ℝ) / 2)) := by
  have hG : Gamma (5 / 2) = 3 * √π / 4 := by
    rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have hsq : √((4 : ℝ) * π) = 2 * √π := by
    rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hc : Gamma ((4 + 1) / 2) / (√(4 * π) * Gamma (4 / 2)) = (3 / 8 : ℝ) := by
    rw [show ((4 : ℝ) + 1) / 2 = 5 / 2 by norm_num, show (4 : ℝ) / 2 = 2 by norm_num, hG, hsq,
      Gamma_two]
    field_simp [(sqrt_pos.2 pi_pos).ne']
    ring
  rw [studentTMeasure]
  congr 1
  funext z
  simp only [Nat.cast_ofNat]
  rw [hc, show -((4 : ℝ) + 1) / 2 = -(5 : ℝ) / 2 by norm_num]

private theorem measurable_studentTFourDensity :
    Measurable fun z : ℝ => ENNReal.ofReal (3 / 8 * (1 + z ^ 2 / 4) ^ (-(5 : ℝ) / 2)) := by
  fun_prop

private theorem map_withDensity_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (e : α ≃ᵐ β) (ν : Measure α) (g : α → ℝ≥0∞) :
    (ν.withDensity g).map e = (ν.map e).withDensity (g ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, e.restrict_map, lintegral_map_equiv]
  simp

-- The report law with location `C > 0` and scale `σ √C`, `σ > 0`, has density
-- `reportLikelihood C σ`.
private theorem studentTReportLaw_eq_withDensity {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) :
    studentTReportLaw C (σ * √C) = volume.withDensity (reportLikelihood C σ) := by
  set s := σ * √C with hs_def
  have hs : 0 < s := mul_pos hσ (sqrt_pos.2 hC)
  let e : ℝ ≃ᵐ ℝ :=
    ((Homeomorph.mulLeft₀ s hs.ne').trans (Homeomorph.addLeft C)).toMeasurableEquiv
  have he : (e : ℝ → ℝ) = fun z => C + s * z := rfl
  have hesymm : ∀ x, e.symm x = (x - C) / s := fun x =>
    e.symm_apply_eq.2 (by rw [he]; field_simp; ring)
  have hvol : volume.map e = ENNReal.ofReal s⁻¹ • (volume : Measure ℝ) := by
    have h1 : (volume : Measure ℝ).map (fun z => s * z) = ENNReal.ofReal s⁻¹ • volume := by
      rw [Real.map_volume_mul_left hs.ne', abs_of_pos (inv_pos.2 hs)]
    have h2 : (volume : Measure ℝ).map e =
        ((volume : Measure ℝ).map (fun z => s * z)).map (fun y => C + y) := by
      rw [Measure.map_map (measurable_const_add C) (measurable_const_mul s), he]
      rfl
    rw [h2, h1, Measure.map_smul, Measure.IsAddLeftInvariant.map_add_left_eq_self C]
    exact (measurable_const_add C).aemeasurable
  rw [studentTReportLaw, studentTMeasure_four, ← he, map_withDensity_measurableEquiv, hvol,
    withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, hesymm, reportLikelihood, hC, hσ,
    and_self, ite_true]
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hs.le)]
  congr 1
  rw [← hs_def]
  field_simp

private theorem lintegral_sq_studentTMeasure_four :
    ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂studentTMeasure 4 = ENNReal.ofReal 2 := by
  have hG : Gamma (5 / 2) = 3 * √π / 4 := by
    rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have hG' : Gamma (3 / 2) = √π / 2 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have hsq : √((4 : ℝ) * π) = 2 * √π := by
    rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hπ : 0 < √π := sqrt_pos.2 pi_pos
  have h5 : ∫⁻ z : ℝ, ENNReal.ofReal ((1 + z ^ 2 / 4) ^ (-(5 / 2 : ℝ))) =
      ENNReal.ofReal (8 / 3) := by
    rw [lintegral_one_add_sq_div_rpow_neg (by norm_num) (by norm_num),
      show (5 / 2 : ℝ) - 1 / 2 = 2 by norm_num, Gamma_two, hG, hsq]
    congr 1
    field_simp
    ring
  have h3 : ∫⁻ z : ℝ, ENNReal.ofReal ((1 + z ^ 2 / 4) ^ (-(3 / 2 : ℝ))) = ENNReal.ofReal 4 := by
    rw [lintegral_one_add_sq_div_rpow_neg (by norm_num) (by norm_num),
      show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Gamma_one, hG', hsq]
    congr 1
    field_simp
    ring
  have hpt : ∀ z : ℝ, ENNReal.ofReal (z ^ 2 * (1 + z ^ 2 / 4) ^ (-(5 / 2 : ℝ))) +
      ENNReal.ofReal (4 * (1 + z ^ 2 / 4) ^ (-(5 / 2 : ℝ))) =
        ENNReal.ofReal (4 * (1 + z ^ 2 / 4) ^ (-(3 / 2 : ℝ))) := by
    intro z
    have hb : 0 < 1 + z ^ 2 / 4 := by positivity
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [show -(3 / 2 : ℝ) = -(5 / 2) + 1 by norm_num, rpow_add_one hb.ne']
    ring
  have hsum : (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2 * (1 + z ^ 2 / 4) ^ (-(5 / 2 : ℝ)))) +
      ENNReal.ofReal (32 / 3) = ENNReal.ofReal 16 := by
    have hadd := lintegral_add_right (μ := volume)
      (fun z : ℝ => ENNReal.ofReal (z ^ 2 * (1 + z ^ 2 / 4) ^ (-(5 / 2 : ℝ))))
      (show Measurable fun z : ℝ => ENNReal.ofReal (4 * (1 + z ^ 2 / 4) ^ (-(5 / 2 : ℝ))) by
        fun_prop)
    simp_rw [hpt] at hadd
    have h4 : ∫⁻ z : ℝ, ENNReal.ofReal (4 * (1 + z ^ 2 / 4) ^ (-(5 / 2 : ℝ))) =
        ENNReal.ofReal (32 / 3) := by
      simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num)]
      rw [lintegral_const_mul _ (by fun_prop), h5, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have h16 : ∫⁻ z : ℝ, ENNReal.ofReal (4 * (1 + z ^ 2 / 4) ^ (-(3 / 2 : ℝ))) =
        ENNReal.ofReal 16 := by
      simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num)]
      rw [lintegral_const_mul _ (by fun_prop), h3, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [← h4, ← h16, hadd]
  have hval : ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2 * (1 + z ^ 2 / 4) ^ (-(5 / 2 : ℝ))) =
      ENNReal.ofReal (16 / 3) := by
    have := (ENNReal.cancel_of_ne ENNReal.ofReal_ne_top).eq_tsub_of_add_eq hsum
    rw [this, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  rw [studentTMeasure_four, lintegral_withDensity_eq_lintegral_mul _
    measurable_studentTFourDensity (by fun_prop)]
  have hpt' : ∀ z : ℝ, (ENNReal.ofReal (3 / 8 * (1 + z ^ 2 / 4) ^ (-(5 : ℝ) / 2)) *
      ENNReal.ofReal (z ^ 2)) =
        ENNReal.ofReal (3 / 8) * ENNReal.ofReal (z ^ 2 * (1 + z ^ 2 / 4) ^ (-(5 / 2 : ℝ))) := by
    intro z
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [show -(5 : ℝ) / 2 = -(5 / 2) by ring]
    ring
  simp only [Pi.mul_apply, hpt']
  rw [lintegral_const_mul _ (by fun_prop), hval, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private theorem memLp_id_studentTMeasure_four :
    MemLp (fun z : ℝ => z) 2 (studentTMeasure 4) :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
    ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun z => sq_nonneg z)).1
      (by rw [lintegral_sq_studentTMeasure_four]; exact ENNReal.ofReal_ne_top))

private theorem integral_id_studentTMeasure_four : ∫ z, z ∂studentTMeasure 4 = 0 := by
  have hsymm : (studentTMeasure 4).map Neg.neg = studentTMeasure 4 := by
    rw [studentTMeasure_four]
    have h := map_withDensity_measurableEquiv (MeasurableEquiv.neg ℝ) volume
      (fun z : ℝ => ENNReal.ofReal (3 / 8 * (1 + z ^ 2 / 4) ^ (-(5 : ℝ) / 2)))
    have hneg : ((MeasurableEquiv.neg ℝ : ℝ ≃ᵐ ℝ) : ℝ → ℝ) = Neg.neg := rfl
    rw [hneg, Measure.map_neg_eq_self (volume : Measure ℝ)] at h
    rw [h]
    congr 1
    funext z
    simp [MeasurableEquiv.neg]
  have h := integral_map (μ := studentTMeasure 4) measurable_neg.aemeasurable
    (f := fun z : ℝ => z) aestronglyMeasurable_id
  rw [hsymm, integral_neg] at h
  linarith

-- The report law with location `C` and scale `s` has variance `2 s²`.
private theorem variance_studentTReportLaw (C s : ℝ) :
    variance (fun x : ℝ => x) (studentTReportLaw C s) = 2 * s ^ 2 := by
  have := isProbabilityMeasure_studentTMeasure (k := 4) (by norm_num)
  rw [studentTReportLaw, variance_map (by fun_prop) (by fun_prop), Function.comp_def,
    variance_const_add (by fun_prop) C, variance_const_mul s (fun z : ℝ => z),
    variance_eq_sub memLp_id_studentTMeasure_four, integral_id_studentTMeasure_four]
  have hsq : ∫ z, ((fun z : ℝ => z) ^ 2) z ∂studentTMeasure 4 = 2 := by
    simp only [Pi.pow_apply]
    rw [integral_eq_lintegral_of_nonneg_ae (μ := studentTMeasure 4)
      (ae_of_all _ fun z => sq_nonneg z) (by fun_prop), lintegral_sq_studentTMeasure_four,
      ENNReal.toReal_ofReal (by norm_num)]
  rw [hsq]
  ring

private instance isProbabilityMeasure_studentTReportLaw (C s : ℝ) :
    IsProbabilityMeasure (studentTReportLaw C s) := by
  have := isProbabilityMeasure_studentTMeasure (k := 4) (by norm_num)
  rw [studentTReportLaw]
  infer_instance

/-! ### The constant-rate base -/

-- A solution of the SIR system with rate `rates 0`, recovery rate `μ` and population `N`, from
-- the input's initial counts.
theorem exists_baseCounts (a : Input) : ∃ x : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ),
    MathlibExt.Biology.Epidemiology.SIR.IsSolution (a.params.rates 0) a.params.recovery
      a.population x.1 x.2.1 x.2.2 ∧
    x.1 0 = a.susceptible0 ∧ x.2.1 0 = a.params.infected0 ∧ x.2.2 0 = a.recovered0 := by
  obtain ⟨S, I, R, h, h0, h1, h2, -⟩ :=
    MathlibExt.Biology.Epidemiology.SIR.exists_isSolution_nonneg (β := a.params.rates 0)
      (N := a.population) a.recovery_pos.le a.initial_nonneg.1 a.initial_nonneg.2.1
      a.initial_nonneg.2.2
  exact ⟨(S, I, R), h, h0, h1, h2⟩

-- The chosen base functions.
noncomputable def baseCounts (a : Input) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  (exists_baseCounts a).choose

-- A function with `f 0 = y₀` and `f' = c f` on `[0, ∞)` is `y₀ e^{c t}` there.
private theorem eq_mul_exp_of_hasDerivAt {f : ℝ → ℝ} {c y₀ : ℝ} (h0 : f 0 = y₀)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (c * f t) t) {t : ℝ} (ht : 0 ≤ t) :
    f t = y₀ * exp (c * t) := by
  rw [MathlibExt.Biology.Epidemiology.SIR.eq_mul_exp_integral_of_hasDerivAt (u := f)
    (g := fun _ => c) (T := t) continuousOn_const (fun s hs => hd s hs.1) t ⟨ht, le_rfl⟩, h0,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t c]

/-! ### The transient dip -/

private theorem ramp_mem_Icc (c Δ t : ℝ) : ramp c Δ t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

-- Parameters of the transient dip.
noncomputable def dipParams : Params 1 where
  rates := ![1, 1 / 2]
  times := ![1 / 2]
  durations := ![1 / 2]
  recovery := 1 / 10
  delay := 0
  noise := 1
  infected0 := 1 / 10
  weekend := 1
  phase := 0

private theorem transmission_dipParams (t : ℝ) :
    transmission 1 dipParams t = 1 - ramp (1 / 2) (1 / 2) t / 2 := by
  simp only [transmission, Fin.sum_univ_one, dipParams]
  norm_num
  ring

-- The input of the transient dip.
noncomputable def dipInput : Input where
  changes := 1
  params := dipParams
  population := 1
  susceptible0 := 9 / 10
  recovered0 := 0
  population_pos := one_pos
  initial_nonneg := by norm_num [dipParams]
  initial_total := by norm_num [dipParams]
  rates_pos := by
    intro i
    fin_cases i <;> norm_num [dipParams]
  times_ordered := fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  durations_pos := by
    intro i
    fin_cases i
    norm_num [dipParams]
  transmission_pos := by
    intro t
    rw [transmission_dipParams]
    have := (ramp_mem_Icc (1 / 2) (1 / 2) t).2
    linarith
  recovery_pos := by norm_num [dipParams]
  delay_nonneg := le_rfl
  noise_pos := one_pos
  weekend_mem := ⟨zero_le_one, le_rfl⟩

private theorem ramp_dip_zero : ramp (1 / 2) (1 / 2) ((0 : ℕ) : ℝ) = 0 := by
  norm_num [ramp]

private theorem ramp_dip_of_one_le {t : ℝ} (ht : 1 ≤ t) : ramp (1 / 2) (1 / 2) t = 1 := by
  have h : (t - (1 / 2 - 1 / 2 / 2)) / (1 / 2) = 2 * t - 1 / 2 := by ring
  rw [ramp, h, min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem transmission_dip_zero :
    transmission dipInput.changes dipInput.params ((0 : ℕ) : ℝ) = 1 := by
  change transmission 1 dipParams _ = 1
  rw [transmission_dipParams, ramp_dip_zero]
  norm_num

private theorem transmission_dip_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    transmission dipInput.changes dipInput.params (k : ℝ) = 1 / 2 := by
  change transmission 1 dipParams _ = 1 / 2
  rw [transmission_dipParams, ramp_dip_of_one_le (by exact_mod_cast hk)]
  norm_num

private theorem dip_counts :
    eulerCounts dipInput 0 = (9 / 10, 1 / 10, 0) ∧
    eulerCounts dipInput 1 = (81 / 100, 9 / 50, 1 / 100) ∧
    eulerCounts dipInput 2 = (7371 / 10000, 2349 / 10000, 7 / 250) ∧
    eulerCounts dipInput 3 = (7371 / 10000 - 17314479 / 200000000,
      2349 / 10000 + 17314479 / 200000000 - 2349 / 100000, 7 / 250 + 2349 / 100000) := by
  have h0 : eulerCounts dipInput 0 = (9 / 10, 1 / 10, 0) := rfl
  have h1 : eulerCounts dipInput 1 = (81 / 100, 9 / 50, 1 / 100) := by
    rw [eulerCounts_succ, newIncidence, h0, transmission_dip_zero]
    simp only [dipInput, dipParams]
    norm_num
  have h2 : eulerCounts dipInput 2 = (7371 / 10000, 2349 / 10000, 7 / 250) := by
    rw [eulerCounts_succ, newIncidence, h1, transmission_dip_of_one_le le_rfl]
    simp only [dipInput, dipParams]
    norm_num
  have h3 : eulerCounts dipInput 3 = (7371 / 10000 - 17314479 / 200000000,
      2349 / 10000 + 17314479 / 200000000 - 2349 / 100000, 7 / 250 + 2349 / 100000) := by
    rw [eulerCounts_succ, newIncidence, h2, transmission_dip_of_one_le (by norm_num)]
    simp only [dipInput, dipParams]
    norm_num
  exact ⟨h0, h1, h2, h3⟩

private theorem dip_incidence :
    newIncidence dipInput 0 = 9 / 100 ∧ newIncidence dipInput 1 = 729 / 10000 ∧
    newIncidence dipInput 2 = 17314479 / 200000000 := by
  obtain ⟨h0, h1, h2, -⟩ := dip_counts
  refine ⟨?_, ?_, ?_⟩
  · rw [newIncidence, h0, transmission_dip_zero]
    simp only [dipInput]
    norm_num
  · rw [newIncidence, h1, transmission_dip_of_one_le le_rfl]
    simp only [dipInput]
    norm_num
  · rw [newIncidence, h2, transmission_dip_of_one_le (by norm_num)]
    simp only [dipInput]
    norm_num

-- The observation-likelihood factors are measurable in the observation.
private theorem measurable_reportLikelihood (C σ : ℝ) : Measurable (reportLikelihood C σ) := by
  by_cases h : 0 < C ∧ 0 < σ
  · have hfun : reportLikelihood C σ = fun x => ENNReal.ofReal (3 / (8 * (σ * √C)) *
        (1 + ((x - C) / (σ * √C)) ^ 2 / 4) ^ (-(5 : ℝ) / 2)) := by
      funext x
      simp only [reportLikelihood, h, and_self, ite_true]
    rw [hfun]
    fun_prop
  · have hfun : reportLikelihood C σ = fun _ => 0 := by
      funext x
      simp only [reportLikelihood, h, ite_false]
    rw [hfun]
    exact measurable_const

/-- Construct the discrete-time SIR inference model of Dehning et al.: one-day forward Euler
updates in a closed population, positive transmission regimes joined by centered linear ramps,
real reporting delay, weekly modulation, independent Student-`t₄` observations with location
`C` and scale `σ √C`, and Bayesian updating by their product likelihood.
Transmission is sampled at each Euler interval's left endpoint; `incidence a k` represents
`I^{new}_{k+1}`. Overlapping ramps are superposed. Fractional delayed times use `dailyAt`'s
linear interpolation, holding the first simulated incidence constant before day `1`.
All observation laws and posterior factors use days `start + i + 1 > D`; for estimated delays,
the start condition holds for prior-almost-every parameter. No observation uses free prehistory.

The continuous constant-rate base reuses `SIR.IsSolution`: for every input, functions solving the
SIR system with rate `rates 0`, recovery rate `μ` and population `N` on `t ≥ 0`, starting from the
input's counts. With no change point, every `f` with `f 0 = I₀` and `f' t = (rates 0 - μ) f t` for
`t ≥ 0` equals `I₀ exp ((rates 0 - μ) t)` for `t ≥ 0`, and when `I₀ > 0` its derivative at such `t`
is positive exactly when `μ < rates 0` and negative exactly when `rates 0 < μ`. Delay locality: for
two inputs with equal population, initial counts, recovery rate and delay `D` whose joined rates
agree on every day `k < cutoff`, the unmodulated reports agree at every `t` with
`D < t < cutoff + D`, and so do the reports when the weekly amplitudes and phases also agree. If
from day `cutoff` on the joined rate is below `μ` and `0 ≤ S_k ≤ N`, `0 < I_k`, then `I_{k+1} < I_k`
for every `k ≥ cutoff`. If from day `cutoff` on the joined rate is below `μ` and non-increasing, and
`0 < S_k`, `0 < I_k`, `0 ≤ R_k`, then the incidence decreases strictly from day `cutoff` on and the
unmodulated reports decrease strictly on `[cutoff + 1 + D, ∞)`. Some input with one change point,
joined rate above `μ` at all times, and a ramp of duration below `1` that is `0` on some day `k` and
`1` on day `k + 1` has `0 < S_j`, `0 < I_j`, `0 ≤ R_j` for `j ≤ k + 3` and `incidence a (k + 1)`
below both `incidence a k` and `incidence a (k + 2)`.

At every time `t > D` with positive modelled report `C`, the report law (location `C`, scale `σ √C`)
has density `reportLikelihood C σ` and variance `2 σ² C`. For a window whose first day `start + 1`
exceeds `D`, with positive modelled reports on its days, the observations have the product of these
laws, their coordinates are independent, and their joint law has density `windowLikelihood`. For a
probability prior under which almost every parameter satisfies these window conditions, with a
measurable likelihood and evidence in `(0, ∞)`, the posterior is the prior with density likelihood
divided by evidence.

Source: J. Dehning, J. Zierenberg, F. P. Spitzner, M. Wibral, J. P. Neto, M. Wilczek and V.
Priesemann, "Inferring change points in the spread of COVID-19 reveals the effectiveness of
interventions", Science 369 (2020), eabb9789, Materials and Methods, Eqs. (1)–(5) and the likelihood
specification, and, for the transient dip, the caption of Fig. 2C and the section "Magnitude and
timing of interventions matter for the mitigation of the outbreak",
https://doi.org/10.1126/science.abb9789. The source does not prove the left-endpoint, interpolation
and superposition conventions, delay locality, the turning statements in the form given here, or the
variance `2 σ² C`; it states that the variance is proportional to the mean. -/
noncomputable def discreteTimeSIRModel : Model where
  susceptible a k := (eulerCounts a k).1
  infected a k := (eulerCounts a k).2.1
  recovered a k := (eulerCounts a k).2.2
  incidence := newIncidence
  removals a k := a.params.recovery * (eulerCounts a k).2.1
  initial _ := ⟨rfl, rfl, rfl⟩
  incidence_eq _ _ := rfl
  removals_eq _ _ := rfl
  susceptible_step _ _ := rfl
  recovered_step _ _ := rfl
  infected_step _ _ := rfl
  closed a k := by exact eulerCounts_total a k
  baseSusceptible a := (baseCounts a).1
  baseInfected a := (baseCounts a).2.1
  baseRecovered a := (baseCounts a).2.2
  base_solution a := by exact (exists_baseCounts a).choose_spec.1
  base_initial a := by exact (exists_baseCounts a).choose_spec.2
  linearized_growth a f _ hf0 hf t ht := by
    have hft := eq_mul_exp_of_hasDerivAt hf0 hf ht
    refine ⟨hft, fun hI => ?_⟩
    rw [(hf t ht).deriv, hft]
    have hp : 0 < a.params.infected0 * exp ((a.params.rates 0 - a.params.recovery) * t) :=
      mul_pos hI (exp_pos _)
    rw [mul_pos_iff_of_pos_right hp, sub_pos]
    refine ⟨Iff.rfl, fun h => ?_, fun h => ?_⟩
    · by_contra h'
      have := mul_nonneg (sub_nonneg.2 (not_lt.1 h')) hp.le
      linarith
    · exact mul_neg_of_neg_of_pos (sub_neg.2 h) hp
  unmodulated a t := dailyAt (newIncidence a) (t - a.params.delay)
  reports := modelReports
  unmodulated_eq _ _ := rfl
  reports_eq _ _ := rfl
  delay_locality a b cutoff t hN hS hI hR hμ hD hrate ht₁ ht₂ := by
    have hcounts := eulerCounts_congr hN hS hI hR hμ hrate
    have hinc : ∀ k : ℕ, (k : ℝ) < cutoff → newIncidence a k = newIncidence b k := by
      intro k hk
      simp only [newIncidence, hcounts k (by linarith), hrate k hk, hN]
    have hunmod : dailyAt (newIncidence a) (t - a.params.delay) =
        dailyAt (newIncidence b) (t - b.params.delay) := by
      rw [← hD]
      exact dailyAt_congr hinc (by linarith) (by linarith)
    refine ⟨hunmod, fun hw hφ => ?_⟩
    change weekly a t * _ = weekly b t * _
    rw [hunmod]
    simp only [weekly, hw, hφ]
  infected_turning a cutoff hrate hcounts k hk := by
    exact infected_succ_lt a (hrate k hk) (hcounts k hk).2.1 (hcounts k hk).2.2
  incidence_turning a cutoff hrate hcounts := by
    have hdec : ∀ k, cutoff ≤ k → newIncidence a (k + 1) < newIncidence a k := by
      intro k hk
      obtain ⟨hS, hI, hR⟩ := hcounts k hk
      obtain ⟨hS', hI', -⟩ := hcounts (k + 1) (by omega)
      obtain ⟨hrk, hmono⟩ := hrate k hk
      have hmono' : transmission a.changes a.params ((k + 1 : ℕ) : ℝ) ≤
          transmission a.changes a.params k := by
        push_cast
        exact hmono
      have htot := eulerCounts_total a k
      have hN := a.population_pos
      have hIlt := infected_succ_lt a hrk (by linarith) hI
      have hSlt : (eulerCounts a (k + 1)).1 < (eulerCounts a k).1 := by
        rw [eulerCounts_succ]
        linarith [newIncidence_pos a hS hI]
      have h1 : transmission a.changes a.params ((k + 1 : ℕ) : ℝ) *
          ((eulerCounts a (k + 1)).1 / a.population) ≤
            transmission a.changes a.params k * ((eulerCounts a k).1 / a.population) :=
        mul_le_mul hmono' (div_le_div_of_nonneg_right hSlt.le hN.le) (div_nonneg hS'.le hN.le)
          (a.transmission_pos k).le
      have h2 : 0 < transmission a.changes a.params ((k + 1 : ℕ) : ℝ) *
          ((eulerCounts a (k + 1)).1 / a.population) :=
        mul_pos (a.transmission_pos _) (div_pos hS' hN)
      unfold newIncidence
      calc _ < transmission a.changes a.params ((k + 1 : ℕ) : ℝ) *
            ((eulerCounts a (k + 1)).1 / a.population) * (eulerCounts a k).2.1 :=
            mul_lt_mul_of_pos_left hIlt h2
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hI.le
    exact ⟨hdec, fun s t hs hst => dailyAt_lt hdec (by linarith) (by linarith)⟩
  local_density a _ _ hC := by exact studentTReportLaw_eq_withDensity hC a.noise_pos
  local_variance a _ _ hC := by
    rw [variance_studentTReportLaw, mul_pow, sq_sqrt hC.le]
    ring
  observations a start m := Measure.pi fun i : Fin m =>
    studentTReportLaw (modelReports a (observationDay start i.val))
      (a.params.noise * sqrt (modelReports a (observationDay start i.val)))
  observations_eq _ _ _ _ _ := rfl
  observations_independent _ _ _ _ _ := by
    exact iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  observations_density a start m _ hpos := by
    have hlaw : ∀ i : Fin m, studentTReportLaw (modelReports a (observationDay start i.val))
        (a.params.noise * sqrt (modelReports a (observationDay start i.val))) =
          volume.withDensity
            (reportLikelihood (modelReports a (observationDay start i.val)) a.params.noise) :=
      fun i => studentTReportLaw_eq_withDensity (hpos i) a.noise_pos
    have : ∀ i : Fin m, SigmaFinite (volume.withDensity
        (reportLikelihood (modelReports a (observationDay start i.val)) a.params.noise)) :=
      fun i => by rw [← hlaw i]; infer_instance
    change Measure.pi _ = _
    simp_rw [hlaw]
    exact Measure.pi_withDensity fun i => measurable_reportLikelihood _ _
  posterior _ _ parameters prior start m observed := prior.withDensity fun θ =>
    windowLikelihood modelReports (parameters θ) start m observed /
      ∫⁻ θ', windowLikelihood modelReports (parameters θ') start m observed ∂prior
  posterior_eq _ _ _ _ _ _ _ := by
    intro _ _ _ _ _ _ _
    rfl
  transient_dip := by
    obtain ⟨h0, h1, h2, h3⟩ := dip_counts
    obtain ⟨i0, i1, i2⟩ := dip_incidence
    refine ⟨dipInput, rfl, fun t => ?_, (⟨0, Nat.one_pos⟩ : Fin 1), ?_, 0, ?_, ?_, ?_, ?_, ?_⟩
    · change (1 / 10 : ℝ) < transmission 1 dipParams t
      rw [transmission_dipParams]
      have := (ramp_mem_Icc (1 / 2) (1 / 2) t).2
      linarith
    · change ![(1 / 2 : ℝ)] 0 < 1
      norm_num
    · exact ramp_dip_zero
    · exact ramp_dip_of_one_le (by norm_num)
    · intro j hj
      interval_cases j
      · rw [h0]
        norm_num
      · rw [h1]
        norm_num
      · rw [h2]
        norm_num
      · rw [h3]
        norm_num
    · change newIncidence dipInput 1 < newIncidence dipInput 0
      rw [i0, i1]
      norm_num
    · change newIncidence dipInput 1 < newIncidence dipInput 2
      rw [i1, i2]
      norm_num

end WantedExt.Biology.DiscreteTimeSIRChangePointsWanted
