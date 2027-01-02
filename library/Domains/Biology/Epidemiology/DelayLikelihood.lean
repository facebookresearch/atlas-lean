/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import MathlibExt.MeasureTheory.Measure.PiWithDensity

/-!
# Censored and truncated likelihood for epidemiological delays

A delay `V`, such as the time from symptom onset to death or the serial interval between the
symptom onsets of an infector and an infectee, has density `f(· | θ)` and distribution function
`F(· | θ)` on `[0, ∞)`. Observations are independent, and each contributes one factor to the
likelihood of `θ`, according to what is known about its delay: its exact value `V = v`, a lower
bound `V > vL` (right censoring) or a range `vL < V ≤ vU` (interval censoring). If, in addition,
the observation is included only because `V > v*` (left truncation at `v*`), its factor is the
probability, or for an exact value the density, of the observed event conditional on the
selection event `V > v*`:

* an exact value `v > v*` contributes `f(v | θ) / (1 - F(v* | θ))`;
* a lower bound `vL` contributes `(1 - F(max vL v* | θ)) / (1 - F(v* | θ))`;
* a range `(vL, vU]` with `vL ≤ vU` and `vU > v*` contributes
  `(F(vU | θ) - F(max vL v* | θ)) / (1 - F(v* | θ))`.

For an exact value `v ≤ v*`, a range with `vU ≤ v*` or one with `vU < vL`, the observation's
conditional density or probability given its selection is `0`, which these formulas, read by
`DelayObservation.factor` for all real arguments, need not give.

A delay on `[0, ∞)` with a density has `F(0 | θ) = 0`, so the truncation point `v* = 0` imposes
nothing: the denominator is `1`, and the factors are the untruncated `f(v | θ)`, `1 - F(vL | θ)`
and `F(vU | θ) - F(vL | θ)`.

The two likelihoods of J. T. Wu, K. Leung, M. Bushman, et al., *Estimating clinical severity of
COVID-19 from the transmission dynamics in Wuhan, China*, Nature Medicine 26 (2020), 506–510
(doi:10.1038/s41591-020-0822-7), Methods, are of this form: the onset-to-death likelihood `L₇`,
with exact delays and lower bounds, untruncated, and the serial-interval likelihood `L₈`, with
exact values and ranges truncated at bounds that the infectors' travel histories impose. The source
writes `F(s_j^L | θ)` in the numerator of `L₈`, which is `F(max s_j^L s_j^* | θ)` whenever the
range lies above the truncation point.

## Main definitions

* `DelayObservation`: what one observation records about its delay: `exact v`,
  `rightCensored vL` or `intervalCensored vL vU`.
* `DelayObservation.factor f F vstar o`: the factor of the observation `o` truncated at `vstar`,
  for a density `f` and a distribution function `F`.
* `DelayObservation.event o`: the observed event, `{v}`, `Ioi vL` or `Ioc vL vU`.
* `delayLikelihood f F obs vstar θ`: the likelihood `∏ j, (obs j).factor (f θ) (F θ) (vstar j)`
  of a finite family of observations `obs` with truncation points `vstar`.

## Main results

* `delayLikelihood_onsetToDeath`, `delayLikelihood_serialInterval`: the onset-to-death and
  serial-interval likelihoods as instances.
* `cond_eq_delayLikelihood`: each factor is the conditional probability of the observed
  event given the selection event, or for an exact value the value of the conditional density;
  the truncation point `0` imposes nothing for a delay on `[0, ∞)`; and for independent delays the
  likelihood is the density of the exactly observed delays, jointly with the censored events,
  conditional on every observation being selected.
* `untruncated_div_eq_cond_iff`: dividing the untruncated factor of a lower bound or a range by
  `1 - F(v*)` gives the conditional probability exactly when `vL ≥ v*`, for a distribution
  function that is strictly increasing on `[0, ∞)`.

## Implementation notes

* An observation without a truncation bound has the truncation point `0`. This is a convention:
  the source defines a truncation bound `s_j^*` only for the pairs whose infector's travel history
  imposes one. For a delay on `[0, ∞)` with a density, `F(0 | θ) = 0`, and conditioning on `V > 0`
  changes nothing (item 4 of `cond_eq_delayLikelihood`), so the convention gives the untruncated
  factors.
* The density and the distribution function are real functions of `θ` and of the delay, as in the
  source. `cond_eq_delayLikelihood` ties them to the law of the delays: a probability measure `μ`
  on `ℝ` with density `f θ` with respect to Lebesgue measure and distribution function
  `F θ = cdf μ`.
* In the joint statement the observations are indexed by `A ⊕ B`, as the source's sets `A` and
  `B`: exact values for `A`, whose density the likelihood is, and censored observations for `B`.

The statistical properties of estimators built from the likelihood, such as the consistency of the
maximum likelihood estimator or the bias from treating lower bounds as exact delays, are not
modelled in this file.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.Epidemiology.DelayLikelihood

open MeasureTheory ProbabilityTheory Set

/-- **Observation of an epidemiological delay.** What one observation records about its delay $V$:
its exact value ($V = v$), only a lower bound ($V > v^{L}$, right censoring), or only a range
($v^{L} < V \le v^{U}$, interval censoring).

Source: as defined on the repository page
`censored-and-truncated-likelihood-for-epidemiological-delays.md` in the folder
`delay-adjusted-case-fatality-risk/` of
`graph/roadmap/Biology/epidemiology/burden-surveillance-and-intervention-effects/`, which credits
[J. T. Wu, K. Leung, M. Bushman, et al., *Estimating clinical severity of COVID-19 from the
transmission dynamics in Wuhan, China*][wu2020estimating] (Methods, likelihood components for
onset-to-death delays and serial intervals) (not read; unverified). -/
inductive DelayObservation where
  /-- The delay is observed exactly: `V = v`. -/
  | exact (v : ℝ)
  /-- Only a lower bound is observed: `V > vL` (right censoring). -/
  | rightCensored (vL : ℝ)
  /-- Only a range is observed: `vL < V ≤ vU` (interval censoring). -/
  | intervalCensored (vL vU : ℝ)

namespace DelayObservation

/-- **Likelihood factor of a left-truncated observation.** For a density $f$ and a distribution
function $F$ of the delay $V$ (the page's $f(\cdot \mid \theta)$ and $F(\cdot \mid \theta)$ at a
fixed parameter $\theta$), an observation that is included only because $V > v^{*}$ contributes
the probability, or for an exact value the density, that its observed event and the selection
event $V > v^{*}$ both occur, divided by $1 - F(v^{*})$: the factor is $f(v) / (1 - F(v^{*}))$ for
an exact value $v$, $(1 - F(\max(v^{L}, v^{*}))) / (1 - F(v^{*}))$ for a lower bound $v^{L}$, and
$(F(v^{U}) - F(\max(v^{L}, v^{*}))) / (1 - F(v^{*}))$ for a range $(v^{L}, v^{U}]$. The truncation
point $v^{*} = 0$ imposes nothing on a delay on $[0, \infty)$ with a density, since then
$F(0) = 0$.

Allowing exact values $v \le v^{*}$ and ranges with $v^{U} \le v^{*}$ or $v^{U} < v^{L}$ is
introduced here: for them the conditional density or probability is $0$, which these formulas need
not give; the page's observations have $v > v^{*}$, and its ranges have $v^{L} \le v^{U}$ and
$v^{U} > v^{*}$. Allowing $F(v^{*}) = 1$ is introduced here as well, where every factor is $0$ by
the convention $x / 0 = 0$; the page's selection probability $1 - F(v^{*})$ is positive.

Source: as defined on the repository page
`censored-and-truncated-likelihood-for-epidemiological-delays.md` in the folder
`delay-adjusted-case-fatality-risk/` of
`graph/roadmap/Biology/epidemiology/burden-surveillance-and-intervention-effects/`, which credits
[J. T. Wu, K. Leung, M. Bushman, et al., *Estimating clinical severity of COVID-19 from the
transmission dynamics in Wuhan, China*][wu2020estimating] (Methods, likelihood components for
onset-to-death delays and serial intervals) (not read; unverified). -/
noncomputable def factor (f F : ℝ → ℝ) (vstar : ℝ) : DelayObservation → ℝ
  | exact v => f v / (1 - F vstar)
  | rightCensored vL => (1 - F (max vL vstar)) / (1 - F vstar)
  | intervalCensored vL vU => (F vU - F (max vL vstar)) / (1 - F vstar)

/-- **Observed event of a delay observation.** The set of delays consistent with what an
observation records: $\{v\}$ for an exact value $v$, the interval $(v^{L}, \infty)$ for a lower
bound $v^{L}$, and $(v^{L}, v^{U}]$ for a range.

Source: as defined on the repository page
`censored-and-truncated-likelihood-for-epidemiological-delays.md` in the folder
`delay-adjusted-case-fatality-risk/` of
`graph/roadmap/Biology/epidemiology/burden-surveillance-and-intervention-effects/`, which credits
[J. T. Wu, K. Leung, M. Bushman, et al., *Estimating clinical severity of COVID-19 from the
transmission dynamics in Wuhan, China*][wu2020estimating] (Methods, likelihood components for
onset-to-death delays and serial intervals) (not read; unverified). -/
def event : DelayObservation → Set ℝ
  | exact v => {v}
  | rightCensored vL => Ioi vL
  | intervalCensored vL vU => Ioc vL vU

@[simp]
theorem factor_exact (f F : ℝ → ℝ) (vstar v : ℝ) :
    (exact v).factor f F vstar = f v / (1 - F vstar) :=
  rfl

@[simp]
theorem factor_rightCensored (f F : ℝ → ℝ) (vstar vL : ℝ) :
    (rightCensored vL).factor f F vstar = (1 - F (max vL vstar)) / (1 - F vstar) :=
  rfl

@[simp]
theorem factor_intervalCensored (f F : ℝ → ℝ) (vstar vL vU : ℝ) :
    (intervalCensored vL vU).factor f F vstar = (F vU - F (max vL vstar)) / (1 - F vstar) :=
  rfl

@[simp]
theorem event_exact (v : ℝ) : (exact v).event = {v} :=
  rfl

@[simp]
theorem event_rightCensored (vL : ℝ) : (rightCensored vL).event = Ioi vL :=
  rfl

@[simp]
theorem event_intervalCensored (vL vU : ℝ) : (intervalCensored vL vU).event = Ioc vL vU :=
  rfl

theorem measurableSet_event (o : DelayObservation) : MeasurableSet o.event := by
  cases o <;> simp [measurableSet_Ioc]

-- The maximum in the factor of a lower bound or a range matters only for one that crosses the
-- truncation point.
theorem factor_rightCensored_of_le (f F : ℝ → ℝ) {vstar vL : ℝ} (h : vstar ≤ vL) :
    (rightCensored vL).factor f F vstar = (1 - F vL) / (1 - F vstar) := by
  rw [factor_rightCensored, max_eq_left h]

-- With a distribution function that vanishes on `(-∞, 0]`, truncation at `0` leaves the
-- untruncated factors.
section Zero

variable {f F : ℝ → ℝ} (hF : ∀ x ≤ 0, F x = 0)
include hF

theorem factor_exact_zero (v : ℝ) : (exact v).factor f F 0 = f v := by
  simp [hF 0 le_rfl]

theorem factor_rightCensored_zero (vL : ℝ) : (rightCensored vL).factor f F 0 = 1 - F vL := by
  rcases le_total vL 0 with h | h
  · simp [max_eq_right h, hF 0 le_rfl, hF vL h]
  · simp [max_eq_left h, hF 0 le_rfl]

theorem factor_intervalCensored_zero (vL vU : ℝ) :
    (intervalCensored vL vU).factor f F 0 = F vU - F vL := by
  rcases le_total vL 0 with h | h
  · simp [max_eq_right h, hF 0 le_rfl, hF vL h]
  · simp [max_eq_left h, hF 0 le_rfl]

end Zero

end DelayObservation

open DelayObservation

/-- **Censored and truncated likelihood for epidemiological delays.** Let a delay `V`, such as
the time from symptom onset to death or the serial interval between the symptom onsets of an
infector and an infectee, have density `f θ` and distribution function `F θ` on `[0, ∞)` under the
parameter `θ`. A finite family of independent observations `j : ι` records what `obs j` says about
its delay: an exact value `V = v` (`exact v`), a lower bound `V > vL` (`rightCensored vL`) or a
range `vL < V ≤ vU` (`intervalCensored vL vU`), and observation `j` is included only because
`V > vstar j` (left truncation at `vstar j`, with `vstar j = 0` when no bound applies). Its factor
is

* `f θ v / (1 - F θ (vstar j))` for an exact value `v > vstar j`;
* `(1 - F θ (max vL (vstar j))) / (1 - F θ (vstar j))` for a lower bound `vL`;
* `(F θ vU - F θ (max vL (vstar j))) / (1 - F θ (vstar j))` for a range `(vL, vU]` with
  `vL ≤ vU` and `vU > vstar j`;

and the likelihood of `θ` is the product of the factors,
`delayLikelihood f F obs vstar θ = ∏ j, (obs j).factor (f θ) (F θ) (vstar j)`. The formulas are
read for all real arguments, with `x / 0 = 0`. Outside the conditions on exact values and ranges
above they need not be conditional densities or probabilities: for an exact value `v ≤ vstar j`, a
range with `vU ≤ vstar j` or one with `vU < vL`, the conditional density or probability of the
observation given its selection is `0`, while the formulas can give nonzero values. When `F θ`
vanishes on `(-∞, 0]`, as for a delay on `[0, ∞)` with a density, the factors for `vstar j = 0` are
the untruncated `f θ v`, `1 - F θ vL` and `F θ vU - F θ vL`. With `ι = A ⊕ B` for finite types `A`
and `B`, exact values for `A` and censored observations for `B`, the onset-to-death likelihood
`(∏ a, f θ (v a)) * ∏ b, (1 - F θ (vL b))` of exact delays `v a` and lower bounds `vL b`,
untruncated (`vstar = 0`, for `F θ` vanishing on `(-∞, 0]`), and the serial-interval likelihood
`(∏ a, f θ (s a) / (1 - F θ (sstar (inl a)))) *
∏ b, (F θ (sU b) - F θ (max (sL b) (sstar (inr b)))) / (1 - F θ (sstar (inr b)))` of exact values
`s a` and ranges `(sL b, sU b]` truncated at `sstar` are instances.

Source: J. T. Wu, K. Leung, M. Bushman, et al., *Estimating clinical severity of COVID-19 from the
transmission dynamics in Wuhan, China*, Nature Medicine 26 (2020), 506–510, Methods, likelihoods
of the onset-to-death delays and of the serial intervals, where the factor of a range is written
with `F(s_j^L | θ)`, which is the factor here when `s_j^L ≥ s_j^*`. -/
noncomputable def delayLikelihood {Θ ι : Type*} [Fintype ι] (f F : Θ → ℝ → ℝ)
    (obs : ι → DelayObservation) (vstar : ι → ℝ) (θ : Θ) : ℝ :=
  ∏ j, (obs j).factor (f θ) (F θ) (vstar j)

section Instances

variable {Θ A B : Type*} [Fintype A] [Fintype B] {f F : Θ → ℝ → ℝ} {θ : Θ}

theorem delayLikelihood_sum_elim (f F : Θ → ℝ → ℝ) (oA : A → DelayObservation)
    (oB : B → DelayObservation) (vstar : A ⊕ B → ℝ) (θ : Θ) :
    delayLikelihood f F (Sum.elim oA oB) vstar θ =
      (∏ a, (oA a).factor (f θ) (F θ) (vstar (.inl a))) *
        ∏ b, (oB b).factor (f θ) (F θ) (vstar (.inr b)) := by
  simp [delayLikelihood, Fintype.prod_sum_type]

-- The onset-to-death likelihood: exact delays `v j` for the cases `j ∈ A` and lower bounds
-- `vL j` for the cases `j ∈ B`, untruncated.
theorem delayLikelihood_onsetToDeath (hF : ∀ x ≤ 0, F θ x = 0) (v : A → ℝ) (vL : B → ℝ) :
    delayLikelihood f F (Sum.elim (fun a ↦ exact (v a)) fun b ↦ rightCensored (vL b)) 0 θ =
      (∏ a, f θ (v a)) * ∏ b, (1 - F θ (vL b)) := by
  rw [delayLikelihood_sum_elim]
  simp only [Pi.zero_apply, factor_exact_zero hF, factor_rightCensored_zero hF]

-- The serial-interval likelihood: exact serial intervals `s j` for the pairs `j ∈ A`, ranges
-- `(sL j, sU j]` for the pairs `j ∈ B`, and truncation points `sstar j`.
theorem delayLikelihood_serialInterval (s : A → ℝ) (sL sU : B → ℝ) (sstar : A ⊕ B → ℝ) :
    delayLikelihood f F (Sum.elim (fun a ↦ exact (s a)) fun b ↦ intervalCensored (sL b) (sU b))
        sstar θ =
      (∏ a, f θ (s a) / (1 - F θ (sstar (.inl a)))) *
        ∏ b, (F θ (sU b) - F θ (max (sL b) (sstar (.inr b)))) / (1 - F θ (sstar (.inr b))) := by
  rw [delayLikelihood_sum_elim]
  simp

end Instances

/-! ### The factors as conditional probabilities and densities -/

section Law

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {F : ℝ → ℝ}

private theorem inv_ofReal_mul_ofReal {d n : ℝ} (hd : 0 ≤ d) (hn : d = 0 → n ≤ 0) :
    (ENNReal.ofReal d)⁻¹ * ENNReal.ofReal n = ENNReal.ofReal (n / d) := by
  rcases hd.lt_or_eq with hd | hd
  · rw [ENNReal.ofReal_div_of_pos hd, div_eq_mul_inv, mul_comm]
  · rw [← hd, ENNReal.ofReal_of_nonpos (hn hd.symm)]
    simp

variable (hF : ∀ x, F x = cdf μ x)
include hF

omit [IsProbabilityMeasure μ] in
private theorem one_sub_nonneg_of_eq_cdf (x : ℝ) : 0 ≤ 1 - F x := by
  rw [hF]
  exact sub_nonneg.2 (cdf_le_one μ x)

omit [IsProbabilityMeasure μ] in
private theorem monotone_of_eq_cdf : Monotone F := by
  intro x y hxy
  rw [hF, hF]
  exact monotone_cdf μ hxy

private theorem measure_Ioi_eq_ofReal (x : ℝ) : μ (Ioi x) = ENNReal.ofReal (1 - F x) := by
  have h := (cdf μ).measure_Ioi (tendsto_cdf_atTop μ) x
  rwa [measure_cdf, ← hF] at h

private theorem measure_Ioc_eq_ofReal (a b : ℝ) : μ (Ioc a b) = ENNReal.ofReal (F b - F a) := by
  have h := (cdf μ).measure_Ioc a b
  rwa [measure_cdf, ← hF, ← hF] at h

private theorem cond_Ioi_apply (vstar : ℝ) (t : Set ℝ) :
    μ[t | Ioi vstar] = (ENNReal.ofReal (1 - F vstar))⁻¹ * μ (Ioi vstar ∩ t) := by
  rw [cond_apply measurableSet_Ioi, measure_Ioi_eq_ofReal hF]

-- A lower bound: the conditional probability of `V > vL` given `V > vstar`.
theorem cond_Ioi_Ioi (f : ℝ → ℝ) (vstar vL : ℝ) :
    μ[Ioi vL | Ioi vstar] = ENNReal.ofReal ((rightCensored vL).factor f F vstar) := by
  rw [cond_Ioi_apply hF, Ioi_inter_Ioi, measure_Ioi_eq_ofReal hF, factor_rightCensored,
    max_comm vstar vL]
  refine inv_ofReal_mul_ofReal (one_sub_nonneg_of_eq_cdf hF vstar) fun h ↦ ?_
  have := monotone_of_eq_cdf hF (le_max_right vL vstar)
  linarith

-- A range: the conditional probability of `vL < V ≤ vU` given `V > vstar`.
theorem cond_Ioi_Ioc (f : ℝ → ℝ) (vstar vL vU : ℝ) :
    μ[Ioc vL vU | Ioi vstar] = ENNReal.ofReal ((intervalCensored vL vU).factor f F vstar) := by
  have hset : Ioi vstar ∩ Ioc vL vU = Ioc (max vL vstar) vU := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc, max_lt_iff]
    tauto
  rw [cond_Ioi_apply hF, hset, measure_Ioc_eq_ofReal hF, factor_intervalCensored]
  refine inv_ofReal_mul_ofReal (one_sub_nonneg_of_eq_cdf hF vstar) fun h ↦ ?_
  have h1 := monotone_of_eq_cdf hF (le_max_right vL vstar)
  have h2 := one_sub_nonneg_of_eq_cdf hF vU
  linarith

theorem cond_event (f : ℝ → ℝ) (vstar : ℝ) {o : DelayObservation} (ho : ∀ v, o ≠ exact v) :
    μ[o.event | Ioi vstar] = ENNReal.ofReal (o.factor f F vstar) := by
  cases o with
  | exact v => exact absurd rfl (ho v)
  | rightCensored vL => exact cond_Ioi_Ioi hF f vstar vL
  | intervalCensored vL vU => exact cond_Ioi_Ioc hF f vstar vL vU

-- An exact value: the conditional law given `V > vstar` has the density
-- `x ↦ f x / (1 - F vstar)` on `Ioi vstar`, and `0` elsewhere.
theorem cond_Ioi_eq_withDensity {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (vstar : ℝ) :
    μ[|Ioi vstar] = volume.withDensity fun x ↦
      ENNReal.ofReal ((Ioi vstar).indicator (fun x ↦ (exact x).factor f F vstar) x) := by
  by_cases h0 : μ (Ioi vstar) = 0
  · have hd : 1 - F vstar = 0 := by
      have h := measure_Ioi_eq_ofReal hF vstar
      rw [h0, eq_comm, ENNReal.ofReal_eq_zero] at h
      exact le_antisymm h (one_sub_nonneg_of_eq_cdf hF vstar)
    rw [cond_eq_zero_of_meas_eq_zero h0]
    simp [hd]
  · have hd : 0 < 1 - F vstar := by
      refine (one_sub_nonneg_of_eq_cdf hF vstar).lt_of_ne fun h ↦ h0 ?_
      rw [measure_Ioi_eq_ofReal hF, ← h, ENNReal.ofReal_zero]
    have hr : μ.restrict (Ioi vstar) =
        volume.withDensity ((Ioi vstar).indicator fun x ↦ ENNReal.ofReal (f x)) := by
      rw [hμ, restrict_withDensity measurableSet_Ioi, withDensity_indicator measurableSet_Ioi]
    rw [ProbabilityTheory.cond, hr, ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 h0),
      measure_Ioi_eq_ofReal hF]
    congr 1
    funext x
    by_cases hx : x ∈ Ioi vstar
    · simp only [Pi.smul_apply, indicator_of_mem hx, smul_eq_mul, factor_exact]
      exact inv_ofReal_mul_ofReal hd.le fun h ↦ absurd h hd.ne'
    · simp [indicator_of_notMem hx]

end Law

section RandomVariable

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E} {P : Measure Ω}
  {ν : Measure E} {X : Ω → E}

private theorem cond_preimage_apply (hX : HasLaw X ν P) {s t : Set E} (hs : MeasurableSet s)
    (ht : MeasurableSet t) : P[X ⁻¹' t | X ⁻¹' s] = ν[t | s] := by
  have hXm := hX.aemeasurable
  rw [ProbabilityTheory.cond, smul_apply, Measure.restrict_apply₀' (hXm.nullMeasurable hs),
    ← preimage_inter, ← Measure.map_apply_of_aemeasurable hXm (ht.inter hs),
    ← Measure.map_apply_of_aemeasurable hXm hs, hX.map_eq, cond_apply hs, inter_comm,
    smul_eq_mul]

private theorem map_cond_preimage (hX : HasLaw X ν P) {s : Set E} (hs : MeasurableSet s) :
    (P[|X ⁻¹' s]).map X = ν[|s] := by
  ext t ht
  rw [Measure.map_apply_of_aemeasurable (hX.aemeasurable.mono_ac cond_absolutelyContinuous) ht,
    cond_preimage_apply hX hs ht]

end RandomVariable

/-! ### Independent observations -/

section Joint

private theorem cond_pi_univ_pi {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (ν i)] {s : ι → Set ℝ} (hs : ∀ i, MeasurableSet (s i)) :
    (Measure.pi ν)[|univ.pi s] = Measure.pi fun i ↦ (ν i)[|s i] := by
  symm
  refine Measure.pi_eq fun t ht ↦ ?_
  rw [cond_apply (MeasurableSet.univ_pi hs), ← pi_inter_distrib, Measure.pi_pi, Measure.pi_pi]
  simp_rw [cond_apply (hs _)]
  rw [Finset.prod_mul_distrib, ENNReal.prod_inv_distrib]
  intro i _ j _ _
  exact Or.inr (measure_ne_top _ _)

variable {Θ A B : Type*} [Fintype A] [Fintype B] {f F : Θ → ℝ → ℝ} {θ : Θ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ]

-- The event that the exactly observed delays lie in `E` and the censored ones in their events.
omit [Fintype A] [Fintype B] in
private theorem jointEvent_eq (E : Set (A → ℝ)) (c : B → DelayObservation) :
    {x : A ⊕ B → ℝ | (fun a ↦ x (.inl a)) ∈ E ∧ ∀ b, x (.inr b) ∈ (c b).event} =
      MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ) ⁻¹' (E ×ˢ univ.pi fun b ↦ (c b).event) := by
  ext x
  simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

omit [Fintype A] [Fintype B] in
private theorem measurableSet_jointEvent [Countable B] {E : Set (A → ℝ)} (hE : MeasurableSet E)
    (c : B → DelayObservation) :
    MeasurableSet {x : A ⊕ B → ℝ | (fun a ↦ x (.inl a)) ∈ E ∧ ∀ b, x (.inr b) ∈ (c b).event} := by
  rw [jointEvent_eq]
  exact (MeasurableEquiv.sumPiEquivProdPi _).measurable
    (hE.prod (MeasurableSet.univ_pi fun b ↦ (c b).measurableSet_event))

-- The joint statement for the coordinates of the product law.
theorem pi_cond_eq_lintegral_delayLikelihood (hf : Measurable (f θ)) (hf₀ : ∀ x, 0 ≤ f θ x)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f θ x)) (hF : ∀ x, F θ x = cdf μ x)
    (vstar : A ⊕ B → ℝ) (c : B → DelayObservation) (hc : ∀ b v, c b ≠ exact v)
    (hcU : ∀ b vL vU, c b = intervalCensored vL vU → vL ≤ vU ∧ vstar (.inr b) < vU)
    {E : Set (A → ℝ)} (hE : MeasurableSet E) :
    (Measure.pi fun _ : A ⊕ B ↦ μ)[|univ.pi fun j ↦ Ioi (vstar j)]
        {x | (fun a ↦ x (.inl a)) ∈ E ∧ ∀ b, x (.inr b) ∈ (c b).event} =
      ∫⁻ v in E ∩ {v | ∀ a, vstar (.inl a) < v a},
        ENNReal.ofReal (delayLikelihood f F (Sum.elim (fun a ↦ exact (v a)) c) vstar θ) := by
  rw [cond_pi_univ_pi (fun _ ↦ μ) fun _ ↦ measurableSet_Ioi]
  set ρ : A ⊕ B → Measure ℝ := fun j ↦ μ[|Ioi (vstar j)] with hρ
  have hmeas : MeasurableSet (E ×ˢ univ.pi fun b ↦ (c b).event) :=
    hE.prod (MeasurableSet.univ_pi fun b ↦ (c b).measurableSet_event)
  rw [jointEvent_eq,
    (measurePreserving_sumPiEquivProdPi ρ).measure_preimage hmeas.nullMeasurableSet,
    Measure.prod_prod, Measure.pi_pi]
  -- The censored observations.
  have hB : ∀ b, ρ (.inr b) (c b).event =
      ENNReal.ofReal ((c b).factor (f θ) (F θ) (vstar (.inr b))) := fun b ↦
    cond_event hF (f θ) (vstar (.inr b)) (hc b)
  simp_rw [hB]
  -- The exact observations.
  set g : A → ℝ → ℝ := fun a x ↦
    (Ioi (vstar (.inl a))).indicator (fun x ↦ (exact x).factor (f θ) (F θ) (vstar (.inl a))) x
    with hg
  have hA : (Measure.pi fun a ↦ ρ (.inl a)) =
      (Measure.pi fun _ : A ↦ (volume : Measure ℝ)).withDensity fun y ↦
        ∏ a, ENNReal.ofReal (g a (y a)) := by
    have : (fun a ↦ ρ (.inl a)) = fun a ↦ volume.withDensity fun x ↦ ENNReal.ofReal (g a x) := by
      funext a
      exact cond_Ioi_eq_withDensity hF hμ (vstar (.inl a))
    rw [this]
    refine Measure.pi_withDensity fun a ↦ ?_
    exact (((hf.div_const _).indicator measurableSet_Ioi)).ennreal_ofReal
  rw [hA, withDensity_apply _ hE, ← lintegral_mul_const' _ _ (by simp [ENNReal.prod_ne_top]),
    ← volume_pi]
  have hSel : MeasurableSet {v : A → ℝ | ∀ a, vstar (.inl a) < v a} := by
    have : {v : A → ℝ | ∀ a, vstar (.inl a) < v a} = univ.pi fun a ↦ Ioi (vstar (.inl a)) := by
      ext v
      simp
    rw [this]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  rw [inter_comm, ← Measure.restrict_restrict hSel, ← lintegral_indicator hSel]
  congr 1
  funext v
  have hfac : ∀ a x, 0 ≤ (exact x).factor (f θ) (F θ) (vstar (.inl a)) := fun a x ↦
    div_nonneg (hf₀ x) (one_sub_nonneg_of_eq_cdf hF _)
  have hcfac : ∀ b, 0 ≤ (c b).factor (f θ) (F θ) (vstar (.inr b)) := by
    intro b
    rcases hcb : c b with v | vL | ⟨vL, vU⟩
    · exact absurd hcb (hc b v)
    · exact div_nonneg (one_sub_nonneg_of_eq_cdf hF _) (one_sub_nonneg_of_eq_cdf hF _)
    · obtain ⟨h1, h2⟩ := hcU b vL vU hcb
      refine div_nonneg (sub_nonneg.2 (monotone_of_eq_cdf hF (max_le h1 h2.le)))
        (one_sub_nonneg_of_eq_cdf hF _)
  by_cases hv : v ∈ {v : A → ℝ | ∀ a, vstar (.inl a) < v a}
  · rw [indicator_of_mem hv, delayLikelihood_sum_elim,
      ENNReal.ofReal_mul (Finset.prod_nonneg fun a _ ↦ hfac a (v a)),
      ENNReal.ofReal_prod_of_nonneg fun a _ ↦ hfac a (v a),
      ENNReal.ofReal_prod_of_nonneg fun b _ ↦ hcfac b]
    congr 1
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [hg]
    simp only
    rw [indicator_of_mem (hv a)]
  · rw [indicator_of_notMem hv]
    obtain ⟨a, ha⟩ : ∃ a, ¬ vstar (.inl a) < v a := by simpa using hv
    rw [Finset.prod_eq_zero (Finset.mem_univ a), zero_mul]
    rw [hg]
    simp only
    rw [indicator_of_notMem ha, ENNReal.ofReal_zero]

/-- **The censored and truncated likelihood of delays is the exact likelihood.** For finite index
types `A` and `B`, let `V j`, `j : A ⊕ B`, be independent delays on a probability space `(Ω, P)`,
each with law `μ`, where `μ` has the measurable density `f θ ≥ 0` with respect to Lebesgue measure
and `F θ` is its distribution function `cdf μ`, so that `F θ x = P(V j ≤ x)`. The factor of each
observation is the probability, or for an exact value the density, of the observed event
conditional on the selection event:

1. for every truncation point `v*` and lower bound `vL`, `P(V j > vL | V j > v*)` is the factor
   `(1 - F θ (max vL v*)) / (1 - F θ v*)` of `rightCensored vL`;
2. for every range with `vL ≤ vU` and `v* < vU`, `P(vL < V j ≤ vU | V j > v*)` is the factor
   `(F θ vU - F θ (max vL v*)) / (1 - F θ v*)` of `intervalCensored vL vU`;
3. the law of `V j` conditional on `V j > v*` has the density that is the factor
   `f θ x / (1 - F θ v*)` of `exact x` at every `x > v*`, and `0` at every `x ≤ v*`;
4. if `f θ` vanishes on `(-∞, 0)`, so that the delays lie in `[0, ∞)`, then `F θ` vanishes on
   `(-∞, 0]`, so that `1 - F θ 0 = 1`, and conditioning on `V j > 0` leaves `P` as it is: the
   truncation point `0` imposes no truncation;
5. for truncation points `vstar : A ⊕ B → ℝ`, lower bounds or ranges `c b` of the delays `b : B`,
   each range `intervalCensored vL vU` with `vL ≤ vU` and `vstar (inr b) < vU`, and every
   measurable set `E` of values `v : A → ℝ` of the other delays, the probability that
   `(V (inl a))_a ∈ E` and that every `V (inr b)` lies in the event that `c b` records
   (`V (inr b) > vL` or `vL < V (inr b) ≤ vU`), conditional on `V j > vstar j` for every `j`, is
   the integral over `E ∩ {v | ∀ a, vstar (inl a) < v a}`, against Lebesgue measure, of the
   likelihood `delayLikelihood f F obs vstar θ` of the exact values `obs (inl a) = exact (v a)` and
   the censored observations `obs (inr b) = c b`.

So the likelihood, as a function of the exactly observed values, is the density of the data
conditional on every observation being selected, the exact likelihood of independent censored and
truncated observations. With `x / 0 = 0`, items 1, 2, 3 and 5 hold also when a selection event
has probability `0`, both sides being `0`.

Source: J. T. Wu, K. Leung, M. Bushman, et al., *Estimating clinical severity of COVID-19 from the
transmission dynamics in Wuhan, China*, Nature Medicine 26 (2020), 506–510, Methods, likelihoods
of the onset-to-death delays and of the serial intervals, products of such factors, where the
factor of a range is written with `F(s_j^L | θ)`, the factor here when `s_j^L ≥ s_j^*`. -/
theorem cond_eq_delayLikelihood {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {V : A ⊕ B → Ω → ℝ} (hf : Measurable (f θ)) (hf₀ : ∀ x, 0 ≤ f θ x)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f θ x)) (hF : ∀ x, F θ x = cdf μ x)
    (hV : ∀ j, HasLaw (V j) μ P) (hind : iIndepFun V P) :
    (∀ j vstar vL, (P[|V j ⁻¹' Ioi vstar]).real (V j ⁻¹' Ioi vL) =
        (rightCensored vL).factor (f θ) (F θ) vstar) ∧
    (∀ j vstar vL vU, vL ≤ vU → vstar < vU →
        (P[|V j ⁻¹' Ioi vstar]).real (V j ⁻¹' Ioc vL vU) =
          (intervalCensored vL vU).factor (f θ) (F θ) vstar) ∧
    (∀ j vstar, (P[|V j ⁻¹' Ioi vstar]).map (V j) = volume.withDensity fun x ↦
        ENNReal.ofReal ((Ioi vstar).indicator (fun x ↦ (exact x).factor (f θ) (F θ) vstar) x)) ∧
    ((∀ x < 0, f θ x = 0) → (∀ x ≤ 0, F θ x = 0) ∧ ∀ j, P[|V j ⁻¹' Ioi 0] = P) ∧
    ∀ (vstar : A ⊕ B → ℝ) (c : B → DelayObservation), (∀ b v, c b ≠ exact v) →
      (∀ b vL vU, c b = intervalCensored vL vU → vL ≤ vU ∧ vstar (.inr b) < vU) →
      ∀ E : Set (A → ℝ), MeasurableSet E →
        P[|{ω | ∀ j, vstar j < V j ω}]
            {ω | (fun a ↦ V (.inl a) ω) ∈ E ∧ ∀ b, V (.inr b) ω ∈ (c b).event} =
          ∫⁻ v in E ∩ {v | ∀ a, vstar (.inl a) < v a},
            ENNReal.ofReal (delayLikelihood f F (Sum.elim (fun a ↦ exact (v a)) c) vstar θ) := by
  refine ⟨fun j vstar vL ↦ ?_, fun j vstar vL vU hLU hU ↦ ?_, fun j vstar ↦ ?_, fun hneg ↦ ?_,
    fun vstar c hc hcU E hE ↦ ?_⟩
  · rw [measureReal_def, cond_preimage_apply (hV j) measurableSet_Ioi measurableSet_Ioi,
      cond_Ioi_Ioi hF, ENNReal.toReal_ofReal]
    exact div_nonneg (one_sub_nonneg_of_eq_cdf hF _) (one_sub_nonneg_of_eq_cdf hF _)
  · rw [measureReal_def, cond_preimage_apply (hV j) measurableSet_Ioi measurableSet_Ioc,
      cond_Ioi_Ioc hF, ENNReal.toReal_ofReal]
    exact div_nonneg (sub_nonneg.2 (monotone_of_eq_cdf hF (max_le hLU hU.le)))
      (one_sub_nonneg_of_eq_cdf hF _)
  · rw [map_cond_preimage (hV j) measurableSet_Ioi, cond_Ioi_eq_withDensity hF hμ]
  · -- The delays lie in `[0, ∞)`.
    have hIio : μ (Iio 0) = 0 := by
      rw [hμ, withDensity_apply _ measurableSet_Iio]
      rw [setLIntegral_congr_fun measurableSet_Iio fun x hx ↦ by rw [hneg x hx]]
      simp
    have hzero : μ {0} = 0 := by
      have hac : μ ≪ volume := hμ ▸ withDensity_absolutelyContinuous _ _
      exact hac (measure_singleton 0)
    have hIic : μ (Iic 0) = 0 := by
      refine le_antisymm ?_ zero_le
      calc μ (Iic 0) = μ (Iio 0 ∪ {0}) := by rw [Iio_union_right]
        _ ≤ μ (Iio 0) + μ {0} := measure_union_le _ _
        _ = 0 := by rw [hIio, hzero, add_zero]
    refine ⟨fun x hx ↦ ?_, fun j ↦ ?_⟩
    · refine le_antisymm ?_ (hF x ▸ cdf_nonneg μ x)
      rw [hF, cdf_eq_real, measureReal_def, measure_mono_null (Iic_subset_Iic.2 hx) hIic,
        ENNReal.toReal_zero]
    · have hcompl : P (V j ⁻¹' Iic 0) = 0 := by
        rw [← Measure.map_apply_of_aemeasurable (hV j).aemeasurable measurableSet_Iic,
          (hV j).map_eq, hIic]
      have hP : P (V j ⁻¹' Ioi 0) = 1 := by
        rw [← Measure.map_apply_of_aemeasurable (hV j).aemeasurable measurableSet_Ioi,
          (hV j).map_eq, ← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, hIic, tsub_zero]
      have hae : ∀ᵐ ω ∂P, ω ∈ V j ⁻¹' Ioi 0 := by
        rw [ae_iff]
        convert hcompl using 2
        ext ω
        simp
      rw [ProbabilityTheory.cond, hP, inv_one, one_smul, Measure.restrict_eq_self_of_ae_mem hae]
  · -- Independent delays: the joint law is the product law.
    have hW : HasLaw (fun ω j ↦ V j ω) (Measure.pi fun _ : A ⊕ B ↦ μ) P := by
      refine ⟨AEMeasurable.of_eval fun j ↦ (hV j).aemeasurable, ?_⟩
      rw [(iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hV j).aemeasurable).1 hind]
      congr
      funext j
      exact (hV j).map_eq
    have hS : {ω | ∀ j, vstar j < V j ω} =
        (fun ω j ↦ V j ω) ⁻¹' univ.pi fun j ↦ Ioi (vstar j) := by
      ext ω
      simp
    have hT : {ω | (fun a ↦ V (.inl a) ω) ∈ E ∧ ∀ b, V (.inr b) ω ∈ (c b).event} =
        (fun ω j ↦ V j ω) ⁻¹'
          {x : A ⊕ B → ℝ | (fun a ↦ x (.inl a)) ∈ E ∧ ∀ b, x (.inr b) ∈ (c b).event} :=
      rfl
    rw [hS, hT, cond_preimage_apply hW (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
      (measurableSet_jointEvent hE c)]
    exact pi_cond_eq_lintegral_delayLikelihood hf hf₀ hμ hF vstar c hc hcU hE

end Joint

/-! ### Dividing the untruncated factor by the selection probability -/

section Naive

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Ω → ℝ} {μ : Measure ℝ} {F : ℝ → ℝ}

/-- **Dividing the untruncated factor by the selection probability is right only inside the
selection event.** Let `V` be a delay on a probability space `(Ω, P)` with law `μ` and
distribution function `F = cdf μ`, so that `F x = P(V ≤ x)`, strictly increasing on `[0, ∞)`, and
let an observation be included only because `V > v*`. For a lower bound `vL ≥ 0`, the untruncated
factor `1 - F vL` divided by `1 - F v*` is the conditional probability `P(V > vL | V > v*)` if and
only if `v* ≤ vL`, that is, if and only if the observed event `V > vL` lies inside the selection
event `V > v*`. For a range with `0 ≤ vL ≤ vU` and `v* < vU`, likewise,
`(F vU - F vL) / (1 - F v*)` is `P(vL < V ≤ vU | V > v*)` if and only if `v* ≤ vL`. For example,
if inclusion requires `V > 2`, the observation `V > 1` has conditional probability `1`, whereas
`(1 - F 1) / (1 - F 2) > 1`.

Source: J. T. Wu, K. Leung, M. Bushman, et al., *Estimating clinical severity of COVID-19 from the
transmission dynamics in Wuhan, China*, Nature Medicine 26 (2020), 506–510, Methods, likelihood of
the serial intervals, which divides the untruncated factor `F(s_j^U | θ) - F(s_j^L | θ)` of each
range by `1 - F(s_j^* | θ)`. -/
theorem untruncated_div_eq_cond_iff (hV : HasLaw V μ P) (hF : ∀ x, F x = cdf μ x)
    (hF_mono : StrictMonoOn F (Ici 0)) :
    (∀ vstar vL, 0 ≤ vL →
      ((1 - F vL) / (1 - F vstar) = (P[|V ⁻¹' Ioi vstar]).real (V ⁻¹' Ioi vL) ↔
        vstar ≤ vL)) ∧
    (∀ vstar vL vU, 0 ≤ vL → vL ≤ vU → vstar < vU →
      ((F vU - F vL) / (1 - F vstar) = (P[|V ⁻¹' Ioi vstar]).real (V ⁻¹' Ioc vL vU) ↔
        vstar ≤ vL)) ∧
    (P[|V ⁻¹' Ioi 2]).real (V ⁻¹' Ioi 1) = 1 ∧ 1 < (1 - F 1) / (1 - F 2) := by
  have : IsProbabilityMeasure μ := hV.isProbabilityMeasure_iff.1 inferInstance
  -- `F` is below `1` on `[0, ∞)`.
  have hlt : ∀ x, 0 ≤ x → F x < 1 := fun x hx ↦
    (hF_mono (mem_Ici.2 hx) (mem_Ici.2 (by linarith)) (lt_add_one x)).trans_le
      (hF (x + 1) ▸ cdf_le_one μ (x + 1))
  have hR : ∀ vstar vL, (P[|V ⁻¹' Ioi vstar]).real (V ⁻¹' Ioi vL) =
      (rightCensored vL).factor 0 F vstar := fun vstar vL ↦ by
    rw [measureReal_def, cond_preimage_apply hV measurableSet_Ioi measurableSet_Ioi,
      cond_Ioi_Ioi hF, ENNReal.toReal_ofReal]
    exact div_nonneg (one_sub_nonneg_of_eq_cdf hF _) (one_sub_nonneg_of_eq_cdf hF _)
  refine ⟨fun vstar vL hL ↦ ?_, fun vstar vL vU hL hLU hU ↦ ?_, ?_, ?_⟩
  · rw [hR, factor_rightCensored]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [max_eq_left h]⟩
    by_contra hlt'
    rw [not_le] at hlt'
    have hpos : 0 < 1 - F vstar := sub_pos.2 (hlt vstar (hL.trans hlt'.le))
    rw [max_eq_right hlt'.le, div_left_inj₀ hpos.ne'] at h
    exact (hF_mono (mem_Ici.2 hL) (mem_Ici.2 (hL.trans hlt'.le)) hlt').ne (by linarith)
  · rw [measureReal_def, cond_preimage_apply hV measurableSet_Ioi measurableSet_Ioc,
      cond_Ioi_Ioc hF 0, ENNReal.toReal_ofReal, factor_intervalCensored]
    · refine ⟨fun h ↦ ?_, fun h ↦ by rw [max_eq_left h]⟩
      by_contra hlt'
      rw [not_le] at hlt'
      have hpos : 0 < 1 - F vstar := sub_pos.2 (hlt vstar (hL.trans hlt'.le))
      rw [max_eq_right hlt'.le, div_left_inj₀ hpos.ne'] at h
      exact (hF_mono (mem_Ici.2 hL) (mem_Ici.2 (hL.trans hlt'.le)) hlt').ne (by linarith)
    · exact div_nonneg (sub_nonneg.2 (monotone_of_eq_cdf hF (max_le hLU hU.le)))
        (one_sub_nonneg_of_eq_cdf hF _)
  · rw [hR, factor_rightCensored, max_eq_right (by norm_num : (1 : ℝ) ≤ 2)]
    exact div_self (sub_pos.2 (hlt 2 (by norm_num))).ne'
  · rw [one_lt_div (sub_pos.2 (hlt 2 (by norm_num)))]
    have := hF_mono (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1)) (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 2))
      (by norm_num)
    linarith

end Naive

end Domains.Biology.Epidemiology.DelayLikelihood
