/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr
import MathlibExt.Probability.Reliability.HazardRate
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Equilibrium social distancing as a pointwise best response

A closed population of size `N` follows SIR dynamics in which the transmission rate `b` is scaled
by the relative risk `β(κ̄)` of the population's daily investment `κ̄` in social distancing
(`IsDistancingEpidemic`); for a constant investment `k` this is the Kermack–McKendrick system with
transmission rate `b β(k)` (`isDistancingEpidemic_const_iff`). One susceptible individual with
investment `κ(t)` is infected at the hazard `b β(κ(t)) I(t) / N` (`infectionHazard`) and takes the
prevalence `I` as given. Distancing costs `κ` per day; an infection costs `c_I` per day and lasts an
exponential time of mean `1 / g`, after which the individual has the value `V_R`, so the value of
the infected state is `V_I = V_R - c_I / g` (`infectedValue`). Over an infinite horizon without
discounting, the value `V_S(t)` of the susceptible state (`susceptibleValue`) is the expected
payoff from `t` on: the cost of distancing while susceptible, and `V_I` at infection.

## Main definitions

* `DistancingGameParams`: the parameters `b`, `g`, `N`, `c_I` and `V_R`.
* `IsRelativeRisk`: `β(0) = 1`, `β ≥ 0`, antitone and convex on `[0, ∞)`.
* `IsPrevalenceCourse`: a prevalence that is nonnegative and integrable on bounded intervals.
* `infectionHazard`, `escapeProb`, `susceptiblePayoffRate`: the hazard, the escape from infection
  `P(t) = exp (-∫₀ᵗ hazard)` and the payoff rate `-κ + hazard · V_I` of the susceptible state.
* `infectedValue`, `susceptibleValue`: the values `V_I` and `V_S`.
* `IsAdmissibleInvestment`, `IsBestInvestment`: the investments with finite expected cost, for a
  nonnegative hazard, and the best responses to a given prevalence.
* `valueAtStake`, `distancingLoss`: `Δ(t) = b (I(t) / N) (V_S(t) - V_I)` and the instantaneous
  expected loss `k + β(k) Δ`.
* `IsDistancingEpidemic`, `IsDistancingNash`, `IsSubgamePerfectDistancing`: the epidemic under a
  population investment, and Nash and subgame-perfect equilibria in feedback form `κ⋆(S, I)`.

## Main results

* `IsAdmissibleInvestment.ae_hasDerivAt_susceptibleValue`, `hasDerivAt_infectedValue`: the adjoint
  equations `-V_S' = -κ + b β(κ) (I / N) (V_I - V_S)`, at almost every `t > 0`, and
  `-V_I' = -c_I + g (V_R - V_I)`.
* `IsBestInvestment.ae_isMinOn_distancingLoss`: a best response minimizes `k ↦ k + β(k) Δ(t)` over
  `k ≥ 0` at almost every `t > 0`; `IsDistancingNash.ae_isMinOn_distancingLoss`: so does a Nash
  equilibrium along its own epidemic.
* `isMinOn_distancingLoss_iff`: for a differentiable relative risk and every real `Δ`, `k ≥ 0` is a
  minimizer exactly when `k = 0` and `-β'(0) Δ ≤ 1`, or `k > 0` and `-β'(k) Δ = 1`.
* `existsUnique_isMinOn_distancingLoss`, `eq_zero_iff_of_isMinOn_distancingLoss`: for a strictly
  convex one the minimizer is unique, and it is `0` exactly when `-β'(0) Δ ≤ 1`.
* `le_of_isMinOn_distancingLoss`, `le_of_isMinOn_distancingLoss_of_le`,
  `eq_zero_of_isMinOn_distancingLoss_of_le`: the minimizer increases with `Δ`, so with the
  prevalence and with the value at stake `V_S - V_I`, and it is `0` when `-β'(0) b i v ≤ 1` for the
  prevalence `i` and the value at stake `v`.

## Implementation notes

* **Horizon.** The horizon is infinite, without discounting, with the terminal value `V_S(∞) = 0`;
  `V_I` is the constant bounded solution of its adjoint equation. The finite horizon of the
  reference, ending with a free vaccine at `t_f`, is the case `I(t) = 0` for `t > t_f`, when the
  hazard vanishes after `t_f`.
* **Admissible investments** are measurable and nonnegative on `[0, ∞)`, with
  `∫₀^∞ P(t) κ(t) dt < ∞`. For a nonnegative hazard, `P(t)` is the probability of being still
  susceptible at `t`, so this is the expected cost of distancing; `∫₀^∞ P(t) hazard(t) dt ≤ 1` (by
  `ProbabilityTheory.integral_mul_exp_neg_integral` on every `[0, T]`), so the expected payoff
  `V_S(0)` is finite. Only values at times `t ≥ 0` enter the definitions.
* **The loss.** `distancingLoss β Δ` is defined for every real `Δ`, and the minimizers are
  characterized without a sign condition on `Δ`; with `V_S ≥ V_I` and `I ≥ 0`, as on the page,
  `Δ ≥ 0`. The relative risk is asked to be nonnegative, as in the reference; `β ≤ 1` on
  `[0, ∞)` follows from `β(0) = 1` and monotonicity.
* **Proof of the pointwise best response** (`IsBestInvestment.ae_isMinOn_distancingLoss`).
  Replacing `κ` by `k` on `[t₀, t₀ + ε)` changes `V_S(0)` by `P(t₀)` times the change of `V_S(t₀)`.
  At Lebesgue points of the contact rate `b I / N`, of the hazard and of the payoff density, this
  change divided by `ε` tends to `P(t₀) (κ(t₀) + β(κ(t₀)) Δ(t₀) - k - β(k) Δ(t₀))`, which is `≤ 0`
  when `κ` is a best response.
* **Units.** The reference works with time in disease generations `γ t`, costs in units of `c_I`
  and populations scaled by `β / γ`, and writes the transmission as `σ(c̄) β X Y` for the numbers
  `X` and `Y` of susceptible and infected people; here `b = β N`.
* **Not formalized.** The comparison of the equilibrium with the community-optimal policy, which
  the page does not define; the existence and uniqueness of equilibria, which the reference leaves
  open; and the numerical results for `σ(c) = 1 / (1 + m c)`.

## References

* T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS Computational
  Biology 6 (2010), e1000793, sections "Model" (Eqs. (1a)–(1c)), "The Social Distancing Game"
  (Eqs. (7)–(12d)) and "Game Analysis" (Eqs. (13) and (14)).
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace Domains.Biology.Epidemiology.SocialDistancingGame

/-- **Parameters of the social distancing game.** The baseline transmission rate $b$, the removal
rate $g$, the population size $N$, the cost $c_I$ of a day of illness and the value $V_R$ of the
removed state. Any real values are allowed.

Source: introduced here, for the parameters of T. C. Reluga, "Game theory of social distancing in
response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, sections "Model" and "The
Social Distancing Game", which are stated there as the transmission rate $\beta$ of the term
$\sigma(\bar c) \beta X Y$ for the numbers $X$ and $Y$ of susceptible and infected people, so that
$b = \beta N$, the removal rate $\gamma$, the population size $N = X(0) + Y(0)$, the daily cost
$c_I$ of each infection and the value $V_R$ of the removed state, with a discount rate $h$. -/
structure DistancingGameParams where
  /-- The baseline transmission rate $b$. -/
  transmission : ℝ
  /-- The removal rate $g$. -/
  removal : ℝ
  /-- The population size $N$. -/
  size : ℝ
  /-- The cost $c_I$ of a day of illness. -/
  illnessCost : ℝ
  /-- The value $V_R$ of the removed state. -/
  removedValue : ℝ

/-- **Relative risk of infection.** A function $\beta : \mathbb{R} \to \mathbb{R}$ is a relative
risk when, on $[0, \infty)$, $\beta(0) = 1$, $\beta \ge 0$, and $\beta$ is antitone and convex.

Source: introduced here, for the relative risk $\sigma$ of T. C. Reluga, "Game theory of social
distancing in response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, section
"Model", which is stated there as a function of the daily investment in social distancing with
$\sigma(0) = 1$ that decreases, is bounded below by $0$ and is convex. -/
structure IsRelativeRisk (β : ℝ → ℝ) : Prop where
  /-- No investment leaves the risk unchanged. -/
  map_zero : β 0 = 1
  /-- The relative risk is bounded below by $0$. -/
  nonneg : ∀ k, 0 ≤ k → 0 ≤ β k
  /-- The relative risk decreases with the investment. -/
  antitoneOn : AntitoneOn β (Ici 0)
  /-- Diminishing returns. -/
  convexOn : ConvexOn ℝ (Ici 0) β

/-- **Epidemic course.** A prevalence $I : \mathbb{R} \to \mathbb{R}$ that is nonnegative on
$[0, \infty)$ and integrable on every interval $(0, T]$.

Source: introduced here, for the infection prevalence of T. C. Reluga, "Game theory of social
distancing in response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, section "The
Social Distancing Game", which is stated there as the prevalence of the epidemic under the
population strategy, through which the values of an individual depend on that strategy. -/
structure IsPrevalenceCourse (I : ℝ → ℝ) : Prop where
  /-- The prevalence is nonnegative on $[0, \infty)$. -/
  nonneg : ∀ t, 0 ≤ t → 0 ≤ I t
  /-- The prevalence is integrable on bounded intervals. -/
  integrableOn : ∀ T, IntegrableOn I (Ioc 0 T)

namespace DistancingGameParams

variable (P : DistancingGameParams) (β : ℝ → ℝ) (I κ : ℝ → ℝ)

/-- **Hazard of infection.** For parameters $P$, a relative risk $\beta$, a prevalence $I$
and an investment $\kappa$, the hazard $b \beta(\kappa(t)) I(t) / N$, with $x / 0$ read as $0$.

Source: introduced here, for the rate $\sigma(c) I$ at which an individual leaves the susceptible
state in the transition-rate matrix of T. C. Reluga, "Game theory of social distancing in
response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, section "The Social
Distancing Game", Eq. (8), which is stated there with time in disease generations and the
prevalence $I$ scaled by $\beta / \gamma$. -/
noncomputable def infectionHazard (t : ℝ) : ℝ :=
  P.transmission * β (κ t) * I t / P.size

/-- **Escape from infection up to time $t$.** For parameters $P$, a relative risk $\beta$, a
prevalence $I$ and an investment $\kappa$, the value
$\exp(-\int_0^t b \beta(\kappa(s)) I(s) / N \, ds)$, with $x / 0$ read as $0$ and the
integral read as $0$ when the hazard is not integrable between $0$ and $t$.

Source: introduced here, for the probability of the susceptible state in the Markov process of T. C.
Reluga, "Game theory of social distancing in response to an epidemic", PLoS Computational Biology 6
(2010), e1000793, section "The Social Distancing Game", Eq. (7), which is stated there for one
individual with the transition-rate matrix of Eq. (8). -/
noncomputable def escapeProb (t : ℝ) : ℝ :=
  Real.exp (-∫ s in (0 : ℝ)..t, P.infectionHazard β I κ s)

/-- **Value of the infected state.** For parameters $P$, the value $V_I = V_R - c_I / g$, with
$c_I / 0$ read as $0$.

Source: introduced here, for the value $V_I$ of the infected state of T. C. Reluga, "Game theory of
social distancing in response to an epidemic", PLoS Computational Biology 6 (2010), e1000793,
section "The Social Distancing Game", Eqs. (10b) and (11), which is stated there as $V_I = -1$ with
costs in units of $c_I$, time in disease generations, no discounting and $V_R = 0$. -/
noncomputable def infectedValue : ℝ :=
  P.removedValue - P.illnessCost / P.removal

/-- **Payoff rate of the susceptible state.** For parameters $P$, a relative risk $\beta$, a
prevalence $I$ and an investment $\kappa$, the value
$-\kappa(t) + b \beta(\kappa(t)) I(t) / N \cdot V_I$, with $x / 0$ read as $0$, where $V_I$
is the value of the infected state (`infectedValue`).

Source: introduced here, for the flow payoff $-c$ of the susceptible state and its transition to the
infected state in T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS
Computational Biology 6 (2010), e1000793, section "The Social Distancing Game", Eqs. (9) and (10a),
which are stated there with the payoff vector $(-c, -1, 0)$ and the transition rate
$\sigma(c) I$. -/
noncomputable def susceptiblePayoffRate (t : ℝ) : ℝ :=
  -κ t + P.infectionHazard β I κ t * P.infectedValue

/-- **Value of the susceptible state.** For parameters $P$, a relative risk $\beta$,
a prevalence $I$ and an investment $\kappa$, the value
$V_S(t) = \int_{s > t} \exp(-\int_t^s b \beta(\kappa(r)) I(r) / N \, dr) \, u(s) \, ds$,
where $u$ is the payoff rate of the susceptible state (`susceptiblePayoffRate`), with $x / 0$ read
as $0$ and the integral of a function that is not integrable read as $0$.

Source: introduced here, for the expected present value $V_S$ of the susceptible state of T. C.
Reluga, "Game theory of social distancing in response to an epidemic", PLoS Computational Biology 6
(2010), e1000793, section "The Social Distancing Game", Eqs. (9)–(12d), which is stated there as the
solution of the adjoint equations over an infinite horizon with $V_S(\infty) = 0$ when there
is no discounting. -/
noncomputable def susceptibleValue (t : ℝ) : ℝ :=
  ∫ s in Ioi t, Real.exp (-∫ r in t..s, P.infectionHazard β I κ r) *
    P.susceptiblePayoffRate β I κ s

/-- **Admissible investment.** For parameters $P$, a relative risk $\beta$ and a prevalence
$I$, an investment $\kappa$ that is almost everywhere measurable on $(0, \infty)$ and
nonnegative on $[0, \infty)$, with $t \mapsto P(t) \kappa(t)$ integrable on $(0, \infty)$ for
$P(t)$ the escape from infection up to $t$ (`escapeProb`).

Source: introduced here, for the strategies of T. C. Reluga, "Game theory of social distancing in
response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, section "The Social
Distancing Game", which are stated there as daily investments $c(t) \ge 0$ in social
distancing. -/
structure IsAdmissibleInvestment : Prop where
  /-- The investment is measurable on $(0, \infty)$, up to a null set. -/
  aemeasurable : AEMeasurable κ (volume.restrict (Ioi 0))
  /-- The investment is nonnegative on $[0, \infty)$. -/
  nonneg : ∀ t, 0 ≤ t → 0 ≤ κ t
  /-- The expected cost of distancing is finite, for a nonnegative hazard:
  $t \mapsto P(t) \kappa(t)$ is integrable on $(0, \infty)$. -/
  integrableOn : IntegrableOn (fun t => P.escapeProb β I κ t * κ t) (Ioi 0)

/-- **Best response.** For parameters $P$, a relative risk $\beta$ and a prevalence $I$, an
admissible investment $\kappa$ (`IsAdmissibleInvestment`) whose value $V_S(0)$
(`susceptibleValue`) is at least that of every admissible investment.

Source: introduced here, for the best responses of T. C. Reluga, "Game theory of social distancing
in response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, section "Game Analysis",
which are stated there by comparing $V_S(0; c, \bar c)$ over the strategies $c$ of an individual
for a fixed population strategy $\bar c$. -/
def IsBestInvestment : Prop :=
  P.IsAdmissibleInvestment β I κ ∧
    ∀ κ', P.IsAdmissibleInvestment β I κ' → P.susceptibleValue β I κ' 0 ≤ P.susceptibleValue β I κ 0

/-- **Value at stake.** For parameters $P$, a relative risk $\beta$, a prevalence $I$ and an
investment $\kappa$, the value $\Delta(t) = b (I(t) / N) (V_S(t) - V_I)$,
with $x / 0$ read as $0$, where $V_S$ is the value of the susceptible state (`susceptibleValue`)
and $V_I$ that of the infected state (`infectedValue`).

Source: introduced here, for the factor $I (1 + V_S)$ of Eq. (14) of T. C. Reluga, "Game theory of
social distancing in response to an epidemic", PLoS Computational Biology 6 (2010), e1000793,
section "Game Analysis", which is stated there with $V_I = -1$, costs in units of $c_I$ and time in
disease generations. -/
noncomputable def valueAtStake (t : ℝ) : ℝ :=
  P.transmission * (I t / P.size) * (P.susceptibleValue β I κ t - P.infectedValue)

end DistancingGameParams

/-- **Instantaneous expected loss.** For a relative risk $\beta$ and a real $\Delta$, the value
$k + \beta(k) \Delta$ of the investment $k$.

Source: introduced here, for the objective $-(1 + V_S) \sigma(c) I - c$ of the maximum
principle (13) of T. C. Reluga, "Game theory of social distancing in response to an epidemic",
PLoS Computational Biology 6 (2010), e1000793, section "Game Analysis", which is stated there
as a quantity to maximize over $c \ge 0$. -/
noncomputable def distancingLoss (β : ℝ → ℝ) (Δ k : ℝ) : ℝ :=
  k + β k * Δ

/-! ### Basic properties -/

namespace IsRelativeRisk

variable {β : ℝ → ℝ}

private theorem le_one (hβ : IsRelativeRisk β) {k : ℝ} (hk : 0 ≤ k) : β k ≤ 1 :=
  hβ.map_zero ▸ hβ.antitoneOn (le_refl (0 : ℝ)) hk hk

end IsRelativeRisk

namespace DistancingGameParams

variable {P : DistancingGameParams} {β : ℝ → ℝ} {I κ : ℝ → ℝ}

-- The hazard factors as `β(κ(t))` times the contact hazard `b I(t) / N`.
private theorem infectionHazard_eq (t : ℝ) :
    P.infectionHazard β I κ t = β (κ t) * (P.transmission * I t / P.size) := by
  unfold infectionHazard
  ring

private theorem contact_nonneg (hb : 0 ≤ P.transmission) (hN : 0 < P.size)
    (hI : IsPrevalenceCourse I) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ P.transmission * I t / P.size :=
  div_nonneg (mul_nonneg hb (hI.nonneg t ht)) hN.le

private theorem integrableOn_contact (hI : IsPrevalenceCourse I) (T : ℝ) :
    IntegrableOn (fun t => P.transmission * I t / P.size) (Ioc 0 T) :=
  ((hI.integrableOn T).const_mul P.transmission).div_const P.size

private theorem infectionHazard_nonneg (hβ : IsRelativeRisk β) (hb : 0 ≤ P.transmission)
    (hN : 0 < P.size) (hI : IsPrevalenceCourse I) (hκ : ∀ t, 0 ≤ t → 0 ≤ κ t) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ P.infectionHazard β I κ t := by
  rw [infectionHazard_eq]
  exact mul_nonneg (hβ.nonneg _ (hκ t ht)) (contact_nonneg hb hN hI ht)

private theorem infectionHazard_le (hβ : IsRelativeRisk β) (hb : 0 ≤ P.transmission)
    (hN : 0 < P.size) (hI : IsPrevalenceCourse I) (hκ : ∀ t, 0 ≤ t → 0 ≤ κ t) {t : ℝ}
    (ht : 0 ≤ t) : P.infectionHazard β I κ t ≤ P.transmission * I t / P.size := by
  rw [infectionHazard_eq]
  exact mul_le_of_le_one_left (contact_nonneg hb hN hI ht) (hβ.le_one (hκ t ht))

-- `β ∘ κ` is measurable on `(0, ∞)`, up to a null set.
private theorem aemeasurable_comp (hβ : IsRelativeRisk β)
    (hκm : AEMeasurable κ (volume.restrict (Ioi 0))) (hκ : ∀ t, 0 ≤ t → 0 ≤ κ t) :
    AEMeasurable (fun t => β (κ t)) (volume.restrict (Ioi 0)) := by
  have hanti : Antitone fun x : ℝ => β (max x 0) := fun x y hxy =>
    hβ.antitoneOn (le_max_right x 0 : (0 : ℝ) ≤ max x 0) (le_max_right y 0) (max_le_max hxy le_rfl)
  refine (hanti.measurable.comp_aemeasurable hκm).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp [Function.comp, max_eq_left (hκ t (le_of_lt ht))]

private theorem integrableOn_infectionHazard (hβ : IsRelativeRisk β) (hb : 0 ≤ P.transmission)
    (hN : 0 < P.size) (hI : IsPrevalenceCourse I) (hκm : AEMeasurable κ (volume.restrict (Ioi 0)))
    (hκ : ∀ t, 0 ≤ t → 0 ≤ κ t) (T : ℝ) :
    IntegrableOn (P.infectionHazard β I κ) (Ioc 0 T) := by
  refine Integrable.mono' (integrableOn_contact (P := P) hI T) ?_ ?_
  · have h1 : AEMeasurable (fun t => β (κ t)) (volume.restrict (Ioc 0 T)) :=
      (aemeasurable_comp hβ hκm hκ).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
    have h2 := (integrableOn_contact (P := P) hI T).aestronglyMeasurable
    exact (h1.aestronglyMeasurable.mul h2).congr (ae_of_all _ fun t => (infectionHazard_eq t).symm)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (infectionHazard_nonneg hβ hb hN hI hκ ht.1.le)]
    exact infectionHazard_le hβ hb hN hI hκ ht.1.le

private theorem intervalIntegrable_infectionHazard (hβ : IsRelativeRisk β)
    (hb : 0 ≤ P.transmission) (hN : 0 < P.size) (hI : IsPrevalenceCourse I)
    (hκm : AEMeasurable κ (volume.restrict (Ioi 0))) (hκ : ∀ t, 0 ≤ t → 0 ≤ κ t) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) : IntervalIntegrable (P.infectionHazard β I κ) volume a c := by
  have h : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → IntegrableOn (P.infectionHazard β I κ) (Ioc x y) :=
    fun hx _ => (integrableOn_infectionHazard hβ hb hN hI hκm hκ _).mono_set
      (Ioc_subset_Ioc_left hx)
  rcases le_total a c with hac | hca
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hac).2 (h ha hac)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hca).2 (h hc hca)).symm

private theorem escapeProb_pos (t : ℝ) : 0 < P.escapeProb β I κ t :=
  Real.exp_pos _

private theorem escapeProb_le_one (hβ : IsRelativeRisk β) (hb : 0 ≤ P.transmission)
    (hN : 0 < P.size) (hI : IsPrevalenceCourse I) (hκ : ∀ t, 0 ≤ t → 0 ≤ κ t) {t : ℝ}
    (ht : 0 ≤ t) : P.escapeProb β I κ t ≤ 1 := by
  rw [escapeProb, Real.exp_le_one_iff, neg_nonpos]
  exact intervalIntegral.integral_nonneg ht fun s hs =>
    infectionHazard_nonneg hβ hb hN hI hκ hs.1

private theorem continuousOn_escapeProb (hβ : IsRelativeRisk β) (hb : 0 ≤ P.transmission)
    (hN : 0 < P.size) (hI : IsPrevalenceCourse I) (hκm : AEMeasurable κ (volume.restrict (Ioi 0)))
    (hκ : ∀ t, 0 ≤ t → 0 ≤ κ t) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (P.escapeProb β I κ) (Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_infectionHazard hβ hb hN hI hκm hκ le_rfl hT) left_mem_uIcc
  rw [uIcc_of_le hT] at h
  exact Real.continuous_exp.comp_continuousOn h.neg

-- The relative escape probability from `t` to `s` is a ratio of escape probabilities.
private theorem exp_neg_integral_eq_div (hβ : IsRelativeRisk β) (hb : 0 ≤ P.transmission)
    (hN : 0 < P.size) (hI : IsPrevalenceCourse I) (hκm : AEMeasurable κ (volume.restrict (Ioi 0)))
    (hκ : ∀ t, 0 ≤ t → 0 ≤ κ t) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Real.exp (-∫ r in t..s, P.infectionHazard β I κ r) =
      P.escapeProb β I κ s / P.escapeProb β I κ t := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_infectionHazard hβ hb hN hI hκm hκ le_rfl ht)
    (intervalIntegrable_infectionHazard hβ hb hN hI hκm hκ ht hs)
  rw [escapeProb, escapeProb, ← Real.exp_sub, ← hadd]
  congr 1
  ring

private theorem integrableOn_escapeProb_mul_hazard (hβ : IsRelativeRisk β)
    (hb : 0 ≤ P.transmission) (hN : 0 < P.size) (hI : IsPrevalenceCourse I)
    (hκm : AEMeasurable κ (volume.restrict (Ioi 0))) (hκ : ∀ t, 0 ≤ t → 0 ≤ κ t) :
    IntegrableOn (fun t => P.escapeProb β I κ t * P.infectionHazard β I κ t) (Ioi 0) := by
  have hint : ∀ n : ℕ, IntegrableOn
      (fun t => P.escapeProb β I κ t * P.infectionHazard β I κ t) (Ioc 0 n) := fun n => by
    refine Integrable.mono' (integrableOn_infectionHazard hβ hb hN hI hκm hκ n) ?_ ?_
    · have hc := ((continuousOn_escapeProb hβ hb hN hI hκm hκ (Nat.cast_nonneg n)).mono
        Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      exact hc.mul (integrableOn_infectionHazard hβ hb hN hI hκm hκ n).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h0 := infectionHazard_nonneg hβ hb hN hI hκ ht.1.le
      rw [norm_mul, Real.norm_of_nonneg (escapeProb_pos t).le, Real.norm_of_nonneg h0]
      exact mul_le_of_le_one_left h0 (escapeProb_le_one hβ hb hN hI hκ ht.1.le)
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (μ := volume) 1 0 hint
    tendsto_natCast_atTop_atTop (Eventually.of_forall fun n => ?_)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have heq : (∫ x in (0 : ℝ)..n, ‖P.escapeProb β I κ x * P.infectionHazard β I κ x‖) =
      ∫ x in (0 : ℝ)..n, P.infectionHazard β I κ x *
        Real.exp (-∫ v in (0 : ℝ)..x, P.infectionHazard β I κ v) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hn] at hx
    rw [Real.norm_of_nonneg (mul_nonneg (escapeProb_pos x).le
      (infectionHazard_nonneg hβ hb hN hI hκ hx.1)), escapeProb, mul_comm]
  rw [heq, ProbabilityTheory.integral_mul_exp_neg_integral
    (intervalIntegrable_infectionHazard hβ hb hN hI hκm hκ le_rfl hn)]
  linarith [Real.exp_pos (-∫ v in (0 : ℝ)..n, P.infectionHazard β I κ v)]

private theorem IsAdmissibleInvestment.integrableOn_payoff (hβ : IsRelativeRisk β)
    (hb : 0 ≤ P.transmission) (hN : 0 < P.size) (hI : IsPrevalenceCourse I)
    (hκ : P.IsAdmissibleInvestment β I κ) :
    IntegrableOn (fun t => P.escapeProb β I κ t * P.susceptiblePayoffRate β I κ t) (Ioi 0) := by
  have h := (hκ.integrableOn.neg.add ((integrableOn_escapeProb_mul_hazard hβ hb hN hI
    hκ.aemeasurable hκ.nonneg).mul_const P.infectedValue))
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [susceptiblePayoffRate, Pi.add_apply, Pi.neg_apply]
  ring

-- The value of the susceptible state is the expected future payoff divided by `P(t)`.
private theorem susceptibleValue_eq_div (hβ : IsRelativeRisk β) (hb : 0 ≤ P.transmission)
    (hN : 0 < P.size) (hI : IsPrevalenceCourse I) (hκ : P.IsAdmissibleInvestment β I κ) {t : ℝ}
    (ht : 0 ≤ t) :
    P.susceptibleValue β I κ t = (∫ s in Ioi t, P.escapeProb β I κ s *
      P.susceptiblePayoffRate β I κ s) / P.escapeProb β I κ t := by
  rw [susceptibleValue, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [exp_neg_integral_eq_div hβ hb hN hI hκ.aemeasurable hκ.nonneg ht (ht.trans hs.le)]
  ring

-- The value of the susceptible state splits at a later time `t₁`.
private theorem escapeProb_mul_susceptibleValue (hβ : IsRelativeRisk β) (hb : 0 ≤ P.transmission)
    (hN : 0 < P.size) (hI : IsPrevalenceCourse I) (hκ : P.IsAdmissibleInvestment β I κ)
    {t₀ t₁ : ℝ} (h₀ : 0 ≤ t₀) (h₁ : t₀ ≤ t₁) :
    P.escapeProb β I κ t₀ * P.susceptibleValue β I κ t₀ =
      (∫ s in t₀..t₁, P.escapeProb β I κ s * P.susceptiblePayoffRate β I κ s) +
        P.escapeProb β I κ t₁ * P.susceptibleValue β I κ t₁ := by
  have hint := hκ.integrableOn_payoff hβ hb hN hI
  rw [susceptibleValue_eq_div hβ hb hN hI hκ h₀, susceptibleValue_eq_div hβ hb hN hI hκ
    (h₀.trans h₁), mul_div_cancel₀ _ (escapeProb_pos t₀).ne',
    mul_div_cancel₀ _ (escapeProb_pos t₁).ne', intervalIntegral.integral_of_le h₁,
    ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi h₀)))
      (hint.mono_set (Ioi_subset_Ioi (h₀.trans h₁))), Ioc_union_Ioi_eq_Ioi h₁]

-- The value of the susceptible state at `t` depends only on the investment from `t` on.
private theorem susceptibleValue_congr {κ' : ℝ → ℝ} {t : ℝ} (h : ∀ s, t ≤ s → κ' s = κ s) :
    P.susceptibleValue β I κ' t = P.susceptibleValue β I κ t := by
  unfold susceptibleValue
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hlam : EqOn (P.infectionHazard β I κ') (P.infectionHazard β I κ) (uIcc t s) := fun r hr => by
    rw [uIcc_of_le hs.le] at hr
    simp only [infectionHazard, h r hr.1]
  rw [intervalIntegral.integral_congr hlam]
  simp only [susceptiblePayoffRate, infectionHazard, h s hs.le]

private theorem continuousOn_escapeProb_Ici (hβ : IsRelativeRisk β) (hb : 0 ≤ P.transmission)
    (hN : 0 < P.size) (hI : IsPrevalenceCourse I) (hκm : AEMeasurable κ (volume.restrict (Ioi 0)))
    (hκ : ∀ t, 0 ≤ t → 0 ≤ κ t) : ContinuousOn (P.escapeProb β I κ) (Ici 0) := by
  intro t ht
  have ht' : (0 : ℝ) ≤ t := ht
  have h := continuousOn_escapeProb hβ hb hN hI hκm hκ (T := t + 1) (by linarith)
  refine (h t ⟨ht', by linarith⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, by simp, fun x hx => ⟨hx.2, le_of_lt hx.1⟩⟩

private theorem escapeProb_zero : P.escapeProb β I κ 0 = 1 := by
  simp [escapeProb]

/-! ### Investments that agree on part of the horizon -/

-- Investments that agree before `t₀` have the same escape probability up to `t₀`.
private theorem escapeProb_congr_of_lt {κ' : ℝ → ℝ} {t₀ : ℝ}
    (h : ∀ s, 0 ≤ s → s < t₀ → κ' s = κ s) {t : ℝ} (ht : 0 ≤ t) (htt : t ≤ t₀) :
    P.escapeProb β I κ' t = P.escapeProb β I κ t := by
  unfold escapeProb
  congr 2
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton t₀)] with x hx hxI
  rw [uIoc_of_le ht] at hxI
  have hne : x ≠ t₀ := fun hx' => hx (by simp [hx'])
  simp only [infectionHazard, h x hxI.1.le (lt_of_le_of_ne (hxI.2.trans htt) hne)]

private theorem integral_payoff_congr_of_lt {κ' : ℝ → ℝ} {t₀ : ℝ}
    (h : ∀ s, 0 ≤ s → s < t₀ → κ' s = κ s) (ht₀ : 0 ≤ t₀) :
    ∫ s in (0 : ℝ)..t₀, P.escapeProb β I κ' s * P.susceptiblePayoffRate β I κ' s =
      ∫ s in (0 : ℝ)..t₀, P.escapeProb β I κ s * P.susceptiblePayoffRate β I κ s := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton t₀)] with x hx hxI
  rw [uIoc_of_le ht₀] at hxI
  have hne : x ≠ t₀ := fun hx' => hx (by simp [hx'])
  have hlt : x < t₀ := lt_of_le_of_ne hxI.2 hne
  rw [escapeProb_congr_of_lt h hxI.1.le hxI.2]
  simp only [susceptiblePayoffRate, infectionHazard, h x hxI.1.le hlt]

-- Investments that agree before `t₀` differ in `V_S(0)` by `P(t₀)` times their difference at `t₀`.
private theorem susceptibleValue_zero_sub_of_lt (hβ : IsRelativeRisk β)
    (hb : 0 ≤ P.transmission) (hN : 0 < P.size) (hI : IsPrevalenceCourse I) {κ' : ℝ → ℝ}
    (hκ : P.IsAdmissibleInvestment β I κ) (hκ' : P.IsAdmissibleInvestment β I κ') {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (h : ∀ s, 0 ≤ s → s < t₀ → κ' s = κ s) :
    P.susceptibleValue β I κ' 0 - P.susceptibleValue β I κ 0 =
      P.escapeProb β I κ t₀ * (P.susceptibleValue β I κ' t₀ - P.susceptibleValue β I κ t₀) := by
  have h1 := escapeProb_mul_susceptibleValue hβ hb hN hI hκ' le_rfl ht₀
  have h2 := escapeProb_mul_susceptibleValue hβ hb hN hI hκ le_rfl ht₀
  rw [escapeProb_zero, one_mul] at h1 h2
  rw [h1, h2, integral_payoff_congr_of_lt h ht₀, escapeProb_congr_of_lt h ht₀ le_rfl]
  ring

/-! ### Needle variations -/

-- The investment `k` on `[t₀, t₀ + ε)` and `κ` elsewhere.
private noncomputable def needle (κ : ℝ → ℝ) (t₀ ε k : ℝ) : ℝ → ℝ :=
  (Ico t₀ (t₀ + ε)).piecewise (fun _ => k) κ

private theorem needle_of_lt {t₀ ε k s : ℝ} (hs : s < t₀) : needle κ t₀ ε k s = κ s :=
  piecewise_eq_of_notMem _ _ _ fun h => absurd h.1 (not_le.2 hs)

private theorem needle_of_le {t₀ ε k s : ℝ} (hs : t₀ + ε ≤ s) : needle κ t₀ ε k s = κ s :=
  piecewise_eq_of_notMem _ _ _ fun h => absurd h.2 (not_lt.2 hs)

private theorem needle_of_mem {t₀ ε k s : ℝ} (hs : s ∈ Ico t₀ (t₀ + ε)) :
    needle κ t₀ ε k s = k :=
  piecewise_eq_of_mem _ _ _ hs

private theorem needle_aemeasurable (hκm : AEMeasurable κ (volume.restrict (Ioi 0)))
    (t₀ ε k : ℝ) : AEMeasurable (needle κ t₀ ε k) (volume.restrict (Ioi 0)) := by
  have hm : Measurable ((Ico t₀ (t₀ + ε)).piecewise (fun _ => k) (hκm.mk κ)) :=
    Measurable.piecewise measurableSet_Ico measurable_const hκm.measurable_mk
  refine hm.aemeasurable.congr ?_
  filter_upwards [hκm.ae_eq_mk] with t ht
  by_cases hs : t ∈ Ico t₀ (t₀ + ε)
  · simp only [needle, piecewise_eq_of_mem _ _ _ hs]
  · simp only [needle, piecewise_eq_of_notMem _ _ _ hs, ht]

private theorem needle_nonneg (hκ : ∀ t, 0 ≤ t → 0 ≤ κ t) {t₀ ε k : ℝ} (hk : 0 ≤ k) :
    ∀ t, 0 ≤ t → 0 ≤ needle κ t₀ ε k t := fun t ht => by
  by_cases hs : t ∈ Ico t₀ (t₀ + ε)
  · rw [needle_of_mem hs]
    exact hk
  · rw [needle, piecewise_eq_of_notMem _ _ _ hs]
    exact hκ t ht

-- The needle raises the escape probability by at most the factor `exp (∫₀^{t₀+ε} λ)`.
private theorem escapeProb_needle_le (hβ : IsRelativeRisk β) (hb : 0 ≤ P.transmission)
    (hN : 0 < P.size) (hI : IsPrevalenceCourse I) (hκ : P.IsAdmissibleInvestment β I κ)
    {t₀ ε k : ℝ} (ht₀ : 0 ≤ t₀) (hε : 0 ≤ ε) (hk : 0 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    P.escapeProb β I (needle κ t₀ ε k) t ≤
      Real.exp (∫ s in (0 : ℝ)..t₀ + ε, P.infectionHazard β I κ s) * P.escapeProb β I κ t := by
  have hm' := needle_aemeasurable hκ.aemeasurable t₀ ε k
  have hn' := needle_nonneg hκ.nonneg (t₀ := t₀) (ε := ε) hk
  have hT : 0 ≤ t₀ + ε := by linarith
  have hint := fun {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) =>
    intervalIntegrable_infectionHazard hβ hb hN hI hκ.aemeasurable hκ.nonneg ha hc
  have hint' := fun {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) =>
    intervalIntegrable_infectionHazard (κ := needle κ t₀ ε k) hβ hb hN hI hm' hn' ha hc
  rw [escapeProb, escapeProb, ← Real.exp_add, Real.exp_le_exp]
  rcases le_total t (t₀ + ε) with htT | hTt
  · have h1 : 0 ≤ ∫ s in (0 : ℝ)..t, P.infectionHazard β I (needle κ t₀ ε k) s :=
      intervalIntegral.integral_nonneg ht fun s hs =>
        infectionHazard_nonneg hβ hb hN hI hn' hs.1
    have h2 : ∫ s in (0 : ℝ)..t, P.infectionHazard β I κ s ≤
        ∫ s in (0 : ℝ)..t₀ + ε, P.infectionHazard β I κ s :=
      intervalIntegral.integral_mono_interval le_rfl ht htT
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
          infectionHazard_nonneg hβ hb hN hI hκ.nonneg hs.1.le) (hint le_rfl hT)
    linarith
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hT) (hint hT ht)
    have hsplit' := intervalIntegral.integral_add_adjacent_intervals (hint' le_rfl hT)
      (hint' hT ht)
    have htail : ∫ s in t₀ + ε..t, P.infectionHazard β I (needle κ t₀ ε k) s =
        ∫ s in t₀ + ε..t, P.infectionHazard β I κ s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hTt] at hs
      simp only [infectionHazard, needle_of_le hs.1]
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..t₀ + ε, P.infectionHazard β I (needle κ t₀ ε k) s :=
      intervalIntegral.integral_nonneg hT fun s hs =>
        infectionHazard_nonneg hβ hb hN hI hn' hs.1
    linarith

private theorem needle_admissible (hβ : IsRelativeRisk β) (hb : 0 ≤ P.transmission)
    (hN : 0 < P.size) (hI : IsPrevalenceCourse I) (hκ : P.IsAdmissibleInvestment β I κ)
    {t₀ ε k : ℝ} (ht₀ : 0 ≤ t₀) (hε : 0 ≤ ε) (hk : 0 ≤ k) :
    P.IsAdmissibleInvestment β I (needle κ t₀ ε k) where
  aemeasurable := needle_aemeasurable hκ.aemeasurable t₀ ε k
  nonneg := needle_nonneg hκ.nonneg hk
  integrableOn := by
    set C := Real.exp (∫ s in (0 : ℝ)..t₀ + ε, P.infectionHazard β I κ s)
    have hind : IntegrableOn ((Ico t₀ (t₀ + ε)).indicator fun _ => k) (Ioi 0) :=
      ((integrableOn_const measure_Ico_lt_top.ne).integrable_indicator
        measurableSet_Ico).integrableOn
    have hbound := (hκ.integrableOn.const_mul C).add hind
    refine Integrable.mono' hbound ?_ ?_
    · exact ((continuousOn_escapeProb_Ici hβ hb hN hI (needle_aemeasurable hκ.aemeasurable t₀ ε k)
        (needle_nonneg hκ.nonneg hk)).mono Ioi_subset_Ici_self).aestronglyMeasurable
          measurableSet_Ioi |>.mul (needle_aemeasurable hκ.aemeasurable t₀ ε k).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : (0 : ℝ) ≤ t := le_of_lt ht
      have hP' := escapeProb_needle_le hβ hb hN hI hκ ht₀ hε hk ht'
      have hP'1 := escapeProb_le_one (κ := needle κ t₀ ε k) hβ hb hN hI
        (needle_nonneg hκ.nonneg hk) ht'
      have hpos' := (escapeProb_pos (P := P) (β := β) (I := I) (κ := needle κ t₀ ε k) t).le
      have hCP : 0 ≤ C * (P.escapeProb β I κ t * κ t) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (escapeProb_pos t).le (hκ.nonneg t ht'))
      rw [Real.norm_of_nonneg (mul_nonneg hpos' (needle_nonneg hκ.nonneg hk t ht'))]
      by_cases hs : t ∈ Ico t₀ (t₀ + ε)
      · rw [needle_of_mem hs, Pi.add_apply, indicator_of_mem hs]
        nlinarith
      · rw [needle, piecewise_eq_of_notMem _ _ _ hs, Pi.add_apply, indicator_of_notMem hs]
        have hκt := hκ.nonneg t ht'
        calc P.escapeProb β I (needle κ t₀ ε k) t * κ t ≤ C * P.escapeProb β I κ t * κ t :=
              mul_le_mul_of_nonneg_right hP' hκt
          _ = C * (P.escapeProb β I κ t * κ t) + 0 := by ring

-- On `[t₀, t₀ + ε]` the needle escapes infection at the constant relative risk `β(k)`.
private theorem escapeProb_needle_eq (hβ : IsRelativeRisk β) (hb : 0 ≤ P.transmission)
    (hN : 0 < P.size) (hI : IsPrevalenceCourse I) (hκ : P.IsAdmissibleInvestment β I κ)
    {t₀ ε k : ℝ} (ht₀ : 0 ≤ t₀) (hε : 0 ≤ ε) (hk : 0 ≤ k) {s : ℝ} (hs : s ∈ Icc t₀ (t₀ + ε)) :
    P.escapeProb β I (needle κ t₀ ε k) s = P.escapeProb β I κ t₀ *
      Real.exp (-∫ r in t₀..s, β k * (P.transmission * I r / P.size)) := by
  have hadm := needle_admissible hβ hb hN hI hκ ht₀ hε hk
  have h1 := exp_neg_integral_eq_div hβ hb hN hI hadm.aemeasurable hadm.nonneg ht₀ (ht₀.trans hs.1)
  have h2 : ∫ r in t₀..s, P.infectionHazard β I (needle κ t₀ ε k) r =
      ∫ r in t₀..s, β k * (P.transmission * I r / P.size) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (t₀ + ε))] with x hx hxI
    rw [uIoc_of_le hs.1] at hxI
    have hne : x ≠ t₀ + ε := fun hx' => hx (by simp [hx'])
    rw [infectionHazard_eq, needle_of_mem ⟨hxI.1.le, lt_of_le_of_ne (hxI.2.trans hs.2) hne⟩]
  rw [h2, eq_div_iff (escapeProb_pos _).ne',
    escapeProb_congr_of_lt (fun s _ hs => needle_of_lt hs) ht₀ le_rfl] at h1
  rw [← h1]
  ring

-- The value of the needle at `t₀`, in terms of the value of `κ` at `t₀ + ε`.
private theorem susceptibleValue_needle (hβ : IsRelativeRisk β) (hb : 0 ≤ P.transmission)
    (hN : 0 < P.size) (hI : IsPrevalenceCourse I) (hκ : P.IsAdmissibleInvestment β I κ)
    {t₀ ε k : ℝ} (ht₀ : 0 ≤ t₀) (hε : 0 ≤ ε) (hk : 0 ≤ k) :
    P.susceptibleValue β I (needle κ t₀ ε k) t₀ =
      (∫ s in t₀..t₀ + ε, Real.exp (-∫ r in t₀..s, β k * (P.transmission * I r / P.size)) *
        (-k + β k * (P.transmission * I s / P.size) * P.infectedValue)) +
      Real.exp (-∫ r in t₀..t₀ + ε, β k * (P.transmission * I r / P.size)) *
        P.susceptibleValue β I κ (t₀ + ε) := by
  have hadm := needle_admissible hβ hb hN hI hκ ht₀ hε hk
  have hle : t₀ ≤ t₀ + ε := le_add_of_nonneg_right hε
  have hdec := escapeProb_mul_susceptibleValue hβ hb hN hI hadm ht₀ hle
  rw [susceptibleValue_congr (fun s hs => needle_of_le hs),
    escapeProb_needle_eq hβ hb hN hI hκ ht₀ hε hk ⟨hle, le_rfl⟩,
    escapeProb_congr_of_lt (fun s _ hs => needle_of_lt hs) ht₀ le_rfl] at hdec
  have hint : ∫ s in t₀..t₀ + ε, P.escapeProb β I (needle κ t₀ ε k) s *
      P.susceptiblePayoffRate β I (needle κ t₀ ε k) s =
      P.escapeProb β I κ t₀ * ∫ s in t₀..t₀ + ε,
        Real.exp (-∫ r in t₀..s, β k * (P.transmission * I r / P.size)) *
          (-k + β k * (P.transmission * I s / P.size) * P.infectedValue) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (t₀ + ε))] with x hx hxI
    rw [uIoc_of_le hle] at hxI
    have hne : x ≠ t₀ + ε := fun hx' => hx (by simp [hx'])
    have hmem : x ∈ Ico t₀ (t₀ + ε) := ⟨hxI.1.le, lt_of_le_of_ne hxI.2 hne⟩
    rw [escapeProb_needle_eq hβ hb hN hI hκ ht₀ hε hk ⟨hxI.1.le, hxI.2⟩]
    simp only [susceptiblePayoffRate, infectionHazard, needle_of_mem hmem]
    ring
  rw [hint] at hdec
  have hP := (escapeProb_pos (P := P) (β := β) (I := I) (κ := κ) t₀).ne'
  apply mul_left_cancel₀ hP
  rw [hdec]
  ring

-- The needle comparison at one width `ε`, from the optimality of `κ`.
private theorem needle_le (hβ : IsRelativeRisk β) (hb : 0 ≤ P.transmission) (hN : 0 < P.size)
    (hI : IsPrevalenceCourse I) (hopt : P.IsBestInvestment β I κ) {t₀ ε k : ℝ} (ht₀ : 0 ≤ t₀)
    (hε : 0 ≤ ε) (hk : 0 ≤ k) :
    P.escapeProb β I κ t₀ * (-k * ε + P.infectedValue *
      (1 - Real.exp (-∫ r in t₀..t₀ + ε, β k * (P.transmission * I r / P.size))) +
      Real.exp (-∫ r in t₀..t₀ + ε, β k * (P.transmission * I r / P.size)) *
        P.susceptibleValue β I κ (t₀ + ε)) ≤
      (∫ s in t₀..t₀ + ε, P.escapeProb β I κ s * P.susceptiblePayoffRate β I κ s) +
        P.escapeProb β I κ (t₀ + ε) * P.susceptibleValue β I κ (t₀ + ε) := by
  obtain ⟨hκ, hmax⟩ := hopt
  have hadm := needle_admissible hβ hb hN hI hκ ht₀ hε hk
  have hle : t₀ ≤ t₀ + ε := le_add_of_nonneg_right hε
  have hP := escapeProb_pos (P := P) (β := β) (I := I) (κ := κ) t₀
  -- the needle is no better than `κ` at `t₀`
  have hcmp : P.susceptibleValue β I (needle κ t₀ ε k) t₀ ≤ P.susceptibleValue β I κ t₀ := by
    have h0 := hmax _ hadm
    have hsub := susceptibleValue_zero_sub_of_lt hβ hb hN hI hκ hadm ht₀
      (fun s _ hs => needle_of_lt hs)
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hP (sub_pos.2 hcon)]
  -- the hazard of the needle on `[t₀, t₀ + ε]`
  set hz : ℝ → ℝ := fun r => β k * (P.transmission * I r / P.size) with hhz
  have hhz_int : IntervalIntegrable hz volume t₀ (t₀ + ε) := by
    have h := (integrableOn_contact (P := P) hI (t₀ + ε)).mono_set (Ioc_subset_Ioc_left ht₀)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2 h).const_mul (β k)
  have hhz_nonneg : ∀ r ∈ Icc t₀ (t₀ + ε), 0 ≤ hz r := fun r hr =>
    mul_nonneg (hβ.nonneg k hk) (contact_nonneg hb hN hI (ht₀.trans hr.1))
  have hEc : ContinuousOn (fun s => Real.exp (-∫ r in t₀..s, hz r)) (uIcc t₀ (t₀ + ε)) :=
    Real.continuous_exp.comp_continuousOn
      (intervalIntegral.continuousOn_primitive_interval' hhz_int left_mem_uIcc).neg
  have hE1 : ∀ s ∈ Icc t₀ (t₀ + ε), Real.exp (-∫ r in t₀..s, hz r) ≤ 1 := fun s hs => by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact intervalIntegral.integral_nonneg hs.1 fun r hr =>
      hhz_nonneg r ⟨hr.1, hr.2.trans hs.2⟩
  -- the value of the needle, evaluated
  have hval := susceptibleValue_needle hβ hb hN hI hκ ht₀ hε hk
  have hsplit : (∫ s in t₀..t₀ + ε, Real.exp (-∫ r in t₀..s, hz r) *
      (-k + β k * (P.transmission * I s / P.size) * P.infectedValue)) =
      -k * (∫ s in t₀..t₀ + ε, Real.exp (-∫ r in t₀..s, hz r)) +
        P.infectedValue * (1 - Real.exp (-∫ r in t₀..t₀ + ε, hz r)) := by
    have hfun : (fun s => Real.exp (-∫ r in t₀..s, hz r) *
        (-k + β k * (P.transmission * I s / P.size) * P.infectedValue)) =
        fun s => -k * Real.exp (-∫ r in t₀..s, hz r) +
          P.infectedValue * (hz s * Real.exp (-∫ r in t₀..s, hz r)) := by
      funext s
      simp only [hhz]
      ring
    rw [hfun, intervalIntegral.integral_add ((hEc.intervalIntegrable (μ := volume)).const_mul (-k))
      ((hhz_int.mul_continuousOn hEc).const_mul P.infectedValue),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ProbabilityTheory.integral_mul_exp_neg_integral hhz_int]
  have hEint : (∫ s in t₀..t₀ + ε, Real.exp (-∫ r in t₀..s, hz r)) ≤ ε := by
    have h := intervalIntegral.integral_mono_on hle (hEc.intervalIntegrable (μ := volume))
      (intervalIntegrable_const (c := (1 : ℝ))) hE1
    simpa using h
  have hdec := escapeProb_mul_susceptibleValue hβ hb hN hI hκ ht₀ hle
  rw [hval, hsplit] at hcmp
  rw [← hdec]
  have hkε : -k * ε ≤ -k * ∫ s in t₀..t₀ + ε, Real.exp (-∫ r in t₀..s, hz r) := by
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hkε hP.le, mul_le_mul_of_nonneg_left hcmp hP.le]

-- Lebesgue differentiation on `(0, ∞)` for a function integrable on every `[0, T]`.
private theorem ae_hasDerivAt_integral_zero {f : ℝ → ℝ}
    (hf : ∀ T, 0 ≤ T → IntervalIntegrable f volume 0 T) :
    ∀ᵐ x, 0 < x → HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, f t) (f x) x := by
  have h : ∀ n : ℕ, ∀ᵐ x, x ∈ uIcc (0 : ℝ) n → ∀ c ∈ uIcc (0 : ℝ) n,
      HasDerivAt (fun x => ∫ t in c..x, f t) (f x) x := fun n =>
    (hf n (Nat.cast_nonneg n)).ae_hasDerivAt_integral
  filter_upwards [ae_all_iff.2 h] with x hx hx0
  obtain ⟨n, hn⟩ := exists_nat_gt x
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact hx n (by rw [uIcc_of_le hn0]; exact ⟨hx0.le, hn.le⟩) 0
    (by rw [uIcc_of_le hn0]; exact ⟨le_rfl, hn0⟩)

/-- **The pointwise best response, a necessary condition.** Let $P$ have $b \ge 0$ and $N > 0$,
let $\beta$ be a relative risk (`IsRelativeRisk`) and $I$ an epidemic course
(`IsPrevalenceCourse`), and let $\kappa$ be a best response to $I$ (`IsBestInvestment`). Then at
almost every time $t > 0$, $\kappa(t)$ minimizes the instantaneous expected loss
$k \mapsto k + \beta(k) \Delta(t)$ (`distancingLoss`) over $k \ge 0$, where
$\Delta(t) = b (I(t) / N) (V_S(t) - V_I)$ (`valueAtStake`), $V_S$ is the value of the
susceptible state under $\kappa$ (`susceptibleValue`) and $V_I$ is the value of the infected state
(`infectedValue`).

Source's version: if $c^*$ is a subgame perfect equilibrium, then $c^*(V_S, I)$ maximizes
$-(1 + V_S) \sigma(c) I - c$ over $c \ge 0$ when the population strategy is $\bar c = c^*$
(Eq. (13)).

Source: T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS
Computational Biology 6 (2010), e1000793, section "Game Analysis", Eq. (13). -/
theorem IsBestInvestment.ae_isMinOn_distancingLoss (hβ : IsRelativeRisk β)
    (hb : 0 ≤ P.transmission) (hN : 0 < P.size) (hI : IsPrevalenceCourse I)
    (hopt : P.IsBestInvestment β I κ) :
    ∀ᵐ t, 0 < t → IsMinOn (distancingLoss β (P.valueAtStake β I κ t)) (Ici 0) (κ t) := by
  have hκ := hopt.1
  have hint_h : ∀ T, 0 ≤ T → IntervalIntegrable (fun t => P.transmission * I t / P.size)
      volume 0 T := fun T hT =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (integrableOn_contact hI T)
  have hint_l : ∀ T, 0 ≤ T → IntervalIntegrable (P.infectionHazard β I κ) volume 0 T :=
    fun T hT => intervalIntegrable_infectionHazard hβ hb hN hI hκ.aemeasurable hκ.nonneg le_rfl hT
  have hpay := hκ.integrableOn_payoff hβ hb hN hI
  have hint_u : ∀ T, 0 ≤ T → IntervalIntegrable
      (fun t => P.escapeProb β I κ t * P.susceptiblePayoffRate β I κ t) volume 0 T :=
    fun T hT => (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
      (hpay.mono_set Ioc_subset_Ioi_self)
  filter_upwards [ae_hasDerivAt_integral_zero hint_h, ae_hasDerivAt_integral_zero hint_l,
    ae_hasDerivAt_integral_zero hint_u] with t₀ h1 h2 h3 ht₀
  replace h1 := h1 ht₀
  replace h2 := h2 ht₀
  replace h3 := h3 ht₀
  refine isMinOn_iff.2 fun k hk => ?_
  have hk0 : (0 : ℝ) ≤ k := hk
  set P0 := P.escapeProb β I κ t₀ with hP0
  have hP0pos : 0 < P0 := escapeProb_pos t₀
  set H : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, P.transmission * I s / P.size with hH
  set F : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x,
    P.escapeProb β I κ s * P.susceptiblePayoffRate β I κ s with hF
  set Eab : ℝ → ℝ := fun x => Real.exp (-(β k * (H x - H t₀))) with hEab
  -- the needle's exponent, in absolute form
  have hE : ∀ ε, 0 < ε → Real.exp (-∫ r in t₀..t₀ + ε, β k * (P.transmission * I r / P.size)) =
      Eab (t₀ + ε) := fun ε hε => by
    rw [intervalIntegral.integral_const_mul, ← intervalIntegral.integral_interval_sub_left
      (hint_h _ (by linarith)) (hint_h _ ht₀.le)]
  -- the values for `x ≥ 0`
  have hV : ∀ x, 0 ≤ x → P.susceptibleValue β I κ x =
      (P.susceptibleValue β I κ 0 - F x) / P.escapeProb β I κ x := fun x hx => by
    have hdec := escapeProb_mul_susceptibleValue hβ hb hN hI hκ le_rfl hx
    rw [escapeProb_zero, one_mul] at hdec
    rw [eq_div_iff (escapeProb_pos x).ne', hdec]
    simp only [hF]
    ring
  -- the four limits
  have dE : HasDerivAt Eab (Real.exp (-(β k * (H t₀ - H t₀))) *
      (-(β k * (P.transmission * I t₀ / P.size)))) t₀ :=
    (((h1.sub_const (H t₀)).const_mul (β k)).neg).exp
  have dP : HasDerivAt (P.escapeProb β I κ) (Real.exp (-∫ s in (0 : ℝ)..t₀,
      P.infectionHazard β I κ s) * (-P.infectionHazard β I κ t₀)) t₀ := h2.neg.exp
  have hA : Tendsto (fun ε : ℝ => ε⁻¹ * (Eab (t₀ + ε) - 1)) (𝓝[>] 0)
      (𝓝 (-(β k * (P.transmission * I t₀ / P.size)))) := by
    have h := dE.tendsto_slope_zero_right
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, smul_eq_mul] at h
    refine h.congr fun ε => ?_
    simp [hEab]
  have hB : Tendsto (fun ε : ℝ => ε⁻¹ * (P.escapeProb β I κ (t₀ + ε) - P0)) (𝓝[>] 0)
      (𝓝 (P0 * -P.infectionHazard β I κ t₀)) := by
    have dP' : HasDerivAt (P.escapeProb β I κ) (P0 * -P.infectionHazard β I κ t₀) t₀ := dP
    simpa only [smul_eq_mul, ← hP0] using dP'.tendsto_slope_zero_right
  have hC : Tendsto (fun ε : ℝ => ε⁻¹ * (F (t₀ + ε) - F t₀)) (𝓝[>] 0)
      (𝓝 (P.escapeProb β I κ t₀ * P.susceptiblePayoffRate β I κ t₀)) := by
    simpa only [smul_eq_mul] using h3.tendsto_slope_zero_right
  have hshift : Tendsto (fun ε : ℝ => t₀ + ε) (𝓝[>] 0) (𝓝 t₀) := by
    have h : Tendsto (fun ε : ℝ => t₀ + ε) (𝓝 0) (𝓝 (t₀ + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hVlim : Tendsto (fun ε : ℝ => P.susceptibleValue β I κ (t₀ + ε)) (𝓝[>] 0)
      (𝓝 (P.susceptibleValue β I κ t₀)) := by
    have hc : ContinuousAt (fun x => (P.susceptibleValue β I κ 0 - F x) /
        P.escapeProb β I κ x) t₀ :=
      (continuousAt_const.sub h3.continuousAt).div dP.continuousAt (escapeProb_pos t₀).ne'
    rw [hV t₀ ht₀.le]
    refine (hc.tendsto.comp hshift).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply]
    rw [hV (t₀ + ε) (by linarith [mem_Ioi.1 hε])]
  -- the quotient of the needle comparison and its limit
  set Q : ℝ → ℝ := fun ε => P0 * (-k + P.infectedValue * -(ε⁻¹ * (Eab (t₀ + ε) - 1))) +
    (P0 * (ε⁻¹ * (Eab (t₀ + ε) - 1)) - ε⁻¹ * (P.escapeProb β I κ (t₀ + ε) - P0)) *
      P.susceptibleValue β I κ (t₀ + ε) - ε⁻¹ * (F (t₀ + ε) - F t₀) with hQ
  have hQle : ∀ ε, 0 < ε → Q ε ≤ 0 := fun ε hε => by
    have hle := needle_le hβ hb hN hI hopt ht₀.le hε.le hk0 (k := k)
    rw [hE ε hε, ← intervalIntegral.integral_interval_sub_left (hint_u _ (by linarith))
      (hint_u _ ht₀.le)] at hle
    have heq : Q ε = ε⁻¹ * (P0 * (-k * ε + P.infectedValue * (1 - Eab (t₀ + ε)) +
        Eab (t₀ + ε) * P.susceptibleValue β I κ (t₀ + ε)) - ((F (t₀ + ε) - F t₀) +
        P.escapeProb β I κ (t₀ + ε) * P.susceptibleValue β I κ (t₀ + ε))) := by
      simp only [hQ]
      field_simp
      ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hε.le) (by simp only [hF] at hle ⊢; linarith)
  have hQlim : Tendsto Q (𝓝[>] 0) (𝓝 (P0 * (-k + P.infectedValue *
      -(-(β k * (P.transmission * I t₀ / P.size)))) +
      (P0 * -(β k * (P.transmission * I t₀ / P.size)) - P0 * -P.infectionHazard β I κ t₀) *
        P.susceptibleValue β I κ t₀ -
      P.escapeProb β I κ t₀ * P.susceptiblePayoffRate β I κ t₀)) :=
    (((tendsto_const_nhds.add (tendsto_const_nhds.mul hA.neg)).const_mul P0).add
      (((hA.const_mul P0).sub hB).mul hVlim)).sub hC
  have hL := le_of_tendsto hQlim (eventually_nhdsWithin_of_forall hQle)
  have hkey : P0 * (-k + P.infectedValue * -(-(β k * (P.transmission * I t₀ / P.size)))) +
      (P0 * -(β k * (P.transmission * I t₀ / P.size)) - P0 * -P.infectionHazard β I κ t₀) *
        P.susceptibleValue β I κ t₀ -
      P.escapeProb β I κ t₀ * P.susceptiblePayoffRate β I κ t₀ =
      P0 * (distancingLoss β (P.valueAtStake β I κ t₀) (κ t₀) -
        distancingLoss β (P.valueAtStake β I κ t₀) k) := by
    simp only [distancingLoss, valueAtStake, susceptiblePayoffRate, infectionHazard, hP0]
    ring
  rw [hkey] at hL
  by_contra hcon
  push Not at hcon
  nlinarith [mul_pos hP0pos (sub_pos.2 hcon)]

/-! ### The adjoint equations -/

/-- **The adjoint equation of the susceptible state.** Let $P$ have $b \ge 0$ and $N > 0$, let
$\beta$ be a relative risk (`IsRelativeRisk`), $I$ an epidemic course (`IsPrevalenceCourse`) and
$\kappa$ an admissible investment (`IsAdmissibleInvestment`). Then at almost every time $t > 0$
the value $V_S$ of the susceptible state (`susceptibleValue`) is differentiable with
$-V_S'(t) = -\kappa(t) + b \beta(\kappa(t)) (I(t) / N) (V_I - V_S(t))$, where $V_I$ is the value
of the infected state (`infectedValue`).

Source: T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS
Computational Biology 6 (2010), e1000793, section "The Social Distancing Game", Eq. (10a), with the
discount rate $h = 0$. -/
theorem IsAdmissibleInvestment.ae_hasDerivAt_susceptibleValue (hβ : IsRelativeRisk β)
    (hb : 0 ≤ P.transmission) (hN : 0 < P.size) (hI : IsPrevalenceCourse I)
    (hκ : P.IsAdmissibleInvestment β I κ) :
    ∀ᵐ t, 0 < t → HasDerivAt (P.susceptibleValue β I κ)
      (-(-κ t + P.transmission * β (κ t) * (I t / P.size) *
        (P.infectedValue - P.susceptibleValue β I κ t))) t := by
  have hint_l : ∀ T, 0 ≤ T → IntervalIntegrable (P.infectionHazard β I κ) volume 0 T :=
    fun T hT => intervalIntegrable_infectionHazard hβ hb hN hI hκ.aemeasurable hκ.nonneg le_rfl hT
  have hpay := hκ.integrableOn_payoff hβ hb hN hI
  have hint_u : ∀ T, 0 ≤ T → IntervalIntegrable
      (fun t => P.escapeProb β I κ t * P.susceptiblePayoffRate β I κ t) volume 0 T :=
    fun T hT => (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
      (hpay.mono_set Ioc_subset_Ioi_self)
  filter_upwards [ae_hasDerivAt_integral_zero hint_l, ae_hasDerivAt_integral_zero hint_u]
    with t₀ h2 h3 ht₀
  replace h2 := h2 ht₀
  replace h3 := h3 ht₀
  set F : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x,
    P.escapeProb β I κ s * P.susceptiblePayoffRate β I κ s with hF
  have hV : ∀ x, 0 ≤ x → P.susceptibleValue β I κ x =
      (P.susceptibleValue β I κ 0 - F x) / P.escapeProb β I κ x := fun x hx => by
    have hdec := escapeProb_mul_susceptibleValue hβ hb hN hI hκ le_rfl hx
    rw [escapeProb_zero, one_mul] at hdec
    rw [eq_div_iff (escapeProb_pos x).ne', hdec]
    simp only [hF]
    ring
  have dP : HasDerivAt (P.escapeProb β I κ)
      (P.escapeProb β I κ t₀ * -P.infectionHazard β I κ t₀) t₀ := h2.neg.exp
  have hP := (escapeProb_pos (P := P) (β := β) (I := I) (κ := κ) t₀).ne'
  have hd := (hasDerivAt_const t₀ (P.susceptibleValue β I κ 0)).sub h3 |>.div dP hP
  have heq : P.susceptibleValue β I κ =ᶠ[𝓝 t₀]
      fun x => (P.susceptibleValue β I κ 0 - F x) / P.escapeProb β I κ x := by
    filter_upwards [lt_mem_nhds ht₀] with x hx using hV x hx.le
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [hV t₀ ht₀.le]
  simp only [susceptiblePayoffRate, infectionHazard, Pi.sub_apply]
  field_simp
  ring

/-- **The adjoint equation of the infected state.** For parameters $P$ with $g \ne 0$, the
value $V_I = V_R - c_I / g$ of the infected state (`infectedValue`), constant in time, satisfies
$-V_I' = -c_I + g (V_R - V_I)$.

Source: T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS
Computational Biology 6 (2010), e1000793, section "The Social Distancing Game", Eqs. (10b) and (11),
with the discount rate $h = 0$. -/
theorem hasDerivAt_infectedValue (hg : P.removal ≠ 0) (t : ℝ) :
    HasDerivAt (fun _ : ℝ => P.infectedValue)
      (-(-P.illnessCost + P.removal * (P.removedValue - P.infectedValue))) t := by
  refine (hasDerivAt_const t P.infectedValue).congr_deriv ?_
  simp only [infectedValue]
  field_simp
  ring

end DistancingGameParams

/-! ### The minimizer of the expected loss -/

section Minimizer

variable {β β' : ℝ → ℝ}

private theorem hasDerivWithinAt_distancingLoss
    (hβ' : ∀ k, 0 ≤ k → HasDerivWithinAt β (β' k) (Ici 0) k) (Δ : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    HasDerivWithinAt (distancingLoss β Δ) (1 + β' k * Δ) (Ici 0) k :=
  (hasDerivWithinAt_id k _).add ((hβ' k hk).mul_const Δ)

private theorem deriv_nonpos (hβ : IsRelativeRisk β)
    (hβ' : ∀ k, 0 ≤ k → HasDerivWithinAt β (β' k) (Ici 0) k) {k : ℝ} (hk : 0 ≤ k) : β' k ≤ 0 := by
  refine (hβ' k hk).nonpos_of_antitoneOn ?_ hβ.antitoneOn
  rw [accPt_principal_iff_nhdsWithin]
  exact (nhdsGT_neBot k).mono (nhdsWithin_mono _ fun x hx => ⟨hk.trans (le_of_lt hx), ne_of_gt hx⟩)

private theorem convexOn_distancingLoss (hβ : IsRelativeRisk β) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ConvexOn ℝ (Ici 0) (distancingLoss β Δ) := by
  have h := (convexOn_id (convex_Ici (0 : ℝ))).add (hβ.convexOn.smul hΔ)
  refine h.congr fun k _ => ?_
  simp only [Pi.add_apply, id, smul_eq_mul, distancingLoss]
  ring

/-- **The minimizers of the expected loss.** Let $\beta$ be a relative risk (`IsRelativeRisk`)
with derivative $\beta'(k)$ within $[0, \infty)$ at every $k \ge 0$, and let $\Delta$ be real.
Then $k \ge 0$ minimizes $k \mapsto k + \beta(k) \Delta$ (`distancingLoss`) over $[0, \infty)$
exactly when $k = 0$ and $-\beta'(0) \Delta \le 1$, or $k > 0$ and $-\beta'(k) \Delta = 1$.

Source's version: when $\sigma$ is differentiable, decreasing and strictly convex, the
equilibrium investment $c^*$ is uniquely defined by $c^* = 0$ if $-\sigma'(0) I (1 + V_S) \le 1$
and by $-\sigma'(c^*) I (1 + V_S) = 1$ otherwise (Eq. (14)).

Source: T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS
Computational Biology 6 (2010), e1000793, section "Game Analysis", Eq. (14). -/
theorem isMinOn_distancingLoss_iff (hβ : IsRelativeRisk β)
    (hβ' : ∀ k, 0 ≤ k → HasDerivWithinAt β (β' k) (Ici 0) k) (Δ : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    IsMinOn (distancingLoss β Δ) (Ici 0) k ↔
      (k = 0 ∧ -β' 0 * Δ ≤ 1) ∨ (0 < k ∧ -β' k * Δ = 1) := by
  constructor
  · intro hmin
    rcases hk.eq_or_lt with h0 | hpos
    · -- a minimizer at the endpoint has a nonnegative right derivative
      subst h0
      refine Or.inl ⟨rfl, ?_⟩
      have hd := hasDerivWithinAt_distancingLoss hβ' Δ (le_refl (0 : ℝ))
      rw [hasDerivWithinAt_iff_tendsto_slope] at hd
      have hne : (𝓝[Ici 0 \ {0}] (0 : ℝ)).NeBot :=
        (nhdsGT_neBot (0 : ℝ)).mono (nhdsWithin_mono _ fun x hx => ⟨le_of_lt hx, ne_of_gt hx⟩)
      have hge : 0 ≤ 1 + β' 0 * Δ := by
        refine ge_of_tendsto hd ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx.2)
        rw [slope_def_field, sub_zero]
        exact div_nonneg (sub_nonneg.2 (isMinOn_iff.1 hmin x hx.1)) hx0.le
      linarith
    · -- an interior minimizer is a critical point
      refine Or.inr ⟨hpos, ?_⟩
      have hd := (hasDerivWithinAt_distancingLoss hβ' Δ hk).hasDerivAt (Ici_mem_nhds hpos)
      have hloc : IsLocalMin (distancingLoss β Δ) k :=
        hmin.isLocalMin (Ici_mem_nhds hpos)
      linarith [hloc.hasDerivAt_eq_zero hd]
  · rintro (⟨rfl, hle⟩ | ⟨hpos, heq⟩)
    · refine isMinOn_iff.2 fun x hx => ?_
      have hx0 : (0 : ℝ) ≤ x := hx
      rcases le_or_gt 0 Δ with hΔ | hΔ
      · rcases hx0.eq_or_lt with h | h
        · rw [← h]
        · have hs := (convexOn_distancingLoss hβ hΔ).le_slope_of_hasDerivWithinAt
            (le_refl (0 : ℝ)) hx0 h (hasDerivWithinAt_distancingLoss hβ' Δ le_rfl)
          rw [slope_def_field, sub_zero, le_div_iff₀ h] at hs
          nlinarith
      · have hβx := hβ.antitoneOn (le_refl (0 : ℝ)) hx0 hx0
        simp only [distancingLoss]
        nlinarith
    · have hd0 := deriv_nonpos hβ hβ' hk
      have hΔ : 0 < Δ := by
        by_contra h
        push Not at h
        nlinarith
      have hconv := convexOn_distancingLoss hβ hΔ.le
      have hd := hasDerivWithinAt_distancingLoss hβ' Δ hk
      have hzero : 1 + β' k * Δ = 0 := by linarith
      refine isMinOn_iff.2 fun x hx => ?_
      have hx0 : (0 : ℝ) ≤ x := hx
      rcases lt_trichotomy x k with hxk | rfl | hkx
      · have hs := hconv.slope_le_of_hasDerivWithinAt hx0 hk hxk hd
        rw [hzero, slope_def_field, div_nonpos_iff] at hs
        rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith
        · linarith
      · exact le_rfl
      · have hs := hconv.le_slope_of_hasDerivWithinAt hk hx0 hkx hd
        rw [hzero, slope_def_field] at hs
        have := (div_nonneg_iff.1 hs)
        rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith

/-- **The best investment is unique.** Let $\beta$ be a strictly convex relative risk
(`IsRelativeRisk`) with derivative $\beta'(k)$ within $[0, \infty)$ at every $k \ge 0$, and let
$\Delta$ be real. Then exactly one $k \ge 0$ minimizes $k \mapsto k + \beta(k) \Delta$
(`distancingLoss`) over $[0, \infty)$.

Source's version: when $\sigma$ is differentiable, decreasing and strictly convex, the
equilibrium investment $c^*$ is uniquely defined by $c^* = 0$ if $-\sigma'(0) I (1 + V_S) \le 1$
and by $-\sigma'(c^*) I (1 + V_S) = 1$ otherwise (Eq. (14)).

Source: T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS
Computational Biology 6 (2010), e1000793, section "Game Analysis", Eq. (14). -/
theorem existsUnique_isMinOn_distancingLoss (hβ : IsRelativeRisk β)
    (hstrict : StrictConvexOn ℝ (Ici 0) β)
    (hβ' : ∀ k, 0 ≤ k → HasDerivWithinAt β (β' k) (Ici 0) k) (Δ : ℝ) :
    ∃! k, 0 ≤ k ∧ IsMinOn (distancingLoss β Δ) (Ici 0) k := by
  have hcont : ContinuousOn (distancingLoss β Δ) (Ici 0) := fun k hk =>
    (hasDerivWithinAt_distancingLoss hβ' Δ hk).continuousWithinAt
  -- every minimizer is `0` when `Δ ≤ 0`
  have hzero : Δ ≤ 0 → ∀ k, 0 ≤ k → IsMinOn (distancingLoss β Δ) (Ici 0) k → k = 0 := by
    intro hΔ k hk hmin
    by_contra hne
    have hpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hne)
    have h0 := isMinOn_iff.1 hmin 0 (le_refl (0 : ℝ))
    have hβk := hβ.antitoneOn (le_refl (0 : ℝ)) hk hk
    simp only [distancingLoss] at h0
    nlinarith
  rcases le_or_gt Δ 0 with hΔ | hΔ
  · refine ⟨0, ⟨le_rfl, ?_⟩, fun k hk => hzero hΔ k hk.1 hk.2⟩
    refine (isMinOn_distancingLoss_iff hβ hβ' Δ le_rfl).2 (Or.inl ⟨rfl, ?_⟩)
    nlinarith [deriv_nonpos hβ hβ' (le_refl (0 : ℝ))]
  · -- existence on the compact interval `[0, Δ]`
    obtain ⟨k, hk, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.2 hΔ.le : (Icc 0 Δ).Nonempty) (hcont.mono Icc_subset_Ici_self)
    have hglob : IsMinOn (distancingLoss β Δ) (Ici 0) k := by
      refine isMinOn_iff.2 fun x hx => ?_
      have hx0 : (0 : ℝ) ≤ x := hx
      by_cases hxΔ : x ≤ Δ
      · exact isMinOn_iff.1 hmin x ⟨hx0, hxΔ⟩
      · push Not at hxΔ
        have h0 := isMinOn_iff.1 hmin 0 ⟨le_rfl, hΔ.le⟩
        have hβx := hβ.nonneg x hx0
        simp only [distancingLoss, hβ.map_zero] at h0 ⊢
        nlinarith
    refine ⟨k, ⟨hk.1, hglob⟩, fun k' hk' => ?_⟩
    -- uniqueness by strict convexity
    by_contra hne
    have hmid := hstrict.2 hk'.1 hk.1 hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hm : (1 / 2 : ℝ) • k' + (1 / 2 : ℝ) • k ∈ Ici (0 : ℝ) :=
      (convex_Ici (0 : ℝ)) hk'.1 hk.1 (by norm_num) (by norm_num) (by norm_num)
    have h1 := isMinOn_iff.1 hk'.2 _ hm
    have h2 := isMinOn_iff.1 hglob _ hm
    simp only [distancingLoss, smul_eq_mul] at hmid h1 h2
    nlinarith

/-- **Zero investment below the threshold.** Let $\beta$ be a strictly convex relative risk
(`IsRelativeRisk`) with derivative $\beta'(k)$ within $[0, \infty)$ at every $k \ge 0$, let
$\Delta$ be real, and let $k \ge 0$ minimize $k \mapsto k + \beta(k) \Delta$ (`distancingLoss`)
over $[0, \infty)$. Then $k = 0$ exactly when $-\beta'(0) \Delta \le 1$, and otherwise
$-\beta'(k) \Delta = 1$.

Source's version: when $\sigma$ is differentiable, decreasing and strictly convex, the
equilibrium investment $c^*$ is uniquely defined by $c^* = 0$ if $-\sigma'(0) I (1 + V_S) \le 1$
and by $-\sigma'(c^*) I (1 + V_S) = 1$ otherwise (Eq. (14)).

Source: T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS
Computational Biology 6 (2010), e1000793, section "Game Analysis", Eq. (14). -/
theorem eq_zero_iff_of_isMinOn_distancingLoss (hβ : IsRelativeRisk β)
    (hstrict : StrictConvexOn ℝ (Ici 0) β)
    (hβ' : ∀ k, 0 ≤ k → HasDerivWithinAt β (β' k) (Ici 0) k) {Δ k : ℝ} (hk : 0 ≤ k)
    (hmin : IsMinOn (distancingLoss β Δ) (Ici 0) k) :
    (k = 0 ↔ -β' 0 * Δ ≤ 1) ∧ (1 < -β' 0 * Δ → -β' k * Δ = 1) := by
  have hiff := (isMinOn_distancingLoss_iff hβ hβ' Δ hk).1 hmin
  obtain ⟨k₀, _, huniq⟩ := existsUnique_isMinOn_distancingLoss hβ hstrict hβ' Δ
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · rcases hiff with ⟨_, h'⟩ | ⟨hpos, _⟩
    · exact h'
    · exact absurd h hpos.ne'
  · have h0 : IsMinOn (distancingLoss β Δ) (Ici 0) 0 :=
      (isMinOn_distancingLoss_iff hβ hβ' Δ le_rfl).2 (Or.inl ⟨rfl, h⟩)
    rw [huniq k ⟨hk, hmin⟩, huniq 0 ⟨le_rfl, h0⟩]
  · rcases hiff with ⟨_, h'⟩ | ⟨_, h'⟩
    · exact absurd h (not_lt.2 h')
    · exact h'

private theorem strictMonoOn_deriv (hstrict : StrictConvexOn ℝ (Ici 0) β)
    (hβ' : ∀ k, 0 ≤ k → HasDerivWithinAt β (β' k) (Ici 0) k) : StrictMonoOn β' (Ici 0) := by
  have hsm := hstrict.strictMonoOn_derivWithin fun k hk => (hβ' k hk).differentiableWithinAt
  intro x hx y hy hxy
  have h := hsm hx hy hxy
  rwa [(hβ' x hx).derivWithin (uniqueDiffOn_Ici 0 x hx),
    (hβ' y hy).derivWithin (uniqueDiffOn_Ici 0 y hy)] at h

/-- **The best investment increases with $\Delta$.** Let $\beta$ be a strictly convex
relative risk (`IsRelativeRisk`) with derivative $\beta'(k)$ within $[0, \infty)$ at every
$k \ge 0$, let $\Delta_1 \le \Delta_2$, and let $k_1 \ge 0$ and $k_2 \ge 0$ minimize
$k \mapsto k + \beta(k) \Delta_1$ and $k \mapsto k + \beta(k) \Delta_2$ (`distancingLoss`) over
$[0, \infty)$. Then $k_1 \le k_2$, and $k_1 < k_2$ when $\Delta_1 < \Delta_2$ and $k_2 > 0$.

Source: derived here. -/
theorem le_of_isMinOn_distancingLoss (hβ : IsRelativeRisk β)
    (hstrict : StrictConvexOn ℝ (Ici 0) β)
    (hβ' : ∀ k, 0 ≤ k → HasDerivWithinAt β (β' k) (Ici 0) k) {Δ₁ Δ₂ k₁ k₂ : ℝ} (hΔ : Δ₁ ≤ Δ₂)
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (h₁ : IsMinOn (distancingLoss β Δ₁) (Ici 0) k₁)
    (h₂ : IsMinOn (distancingLoss β Δ₂) (Ici 0) k₂) :
    k₁ ≤ k₂ ∧ (Δ₁ < Δ₂ → 0 < k₂ → k₁ < k₂) := by
  have hc₁ := (isMinOn_distancingLoss_iff hβ hβ' Δ₁ hk₁).1 h₁
  have hc₂ := (isMinOn_distancingLoss_iff hβ hβ' Δ₂ hk₂).1 h₂
  have hmono := strictMonoOn_deriv hstrict hβ'
  -- the condition at `k₂`: `-β'(k₂) Δ₂ ≤ 1`
  have hle₂ : -β' k₂ * Δ₂ ≤ 1 := by
    rcases hc₂ with ⟨rfl, h⟩ | ⟨_, h⟩
    · exact h
    · exact h.le
  have hle : k₁ ≤ k₂ := by
    by_contra hlt
    push Not at hlt
    have hpos₁ : 0 < k₁ := lt_of_le_of_lt hk₂ hlt
    have heq₁ : -β' k₁ * Δ₁ = 1 := by
      rcases hc₁ with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h hpos₁.ne'
      · exact h
    have hd₁ := deriv_nonpos hβ hβ' hk₁
    have hd := hmono hk₂ hk₁ hlt
    have hΔ₁ : 0 < Δ₁ := by
      by_contra h
      push Not at h
      nlinarith
    nlinarith
  refine ⟨hle, fun hΔlt hpos₂ => lt_of_le_of_ne hle fun heq => ?_⟩
  subst heq
  have heq₁ : -β' k₁ * Δ₁ = 1 := by
    rcases hc₁ with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h hpos₂.ne'
    · exact h
  have heq₂ : -β' k₁ * Δ₂ = 1 := by
    rcases hc₂ with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h hpos₂.ne'
    · exact h
  have hβ0 : β' k₁ = 0 := by
    have h := sub_eq_zero.2 (heq₂.trans heq₁.symm)
    have h' : -β' k₁ * (Δ₂ - Δ₁) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h'' | h''
    · linarith
    · exact absurd h'' (sub_ne_zero.2 (ne_of_gt hΔlt))
  rw [hβ0] at heq₁
  norm_num at heq₁

/-- **The best investment increases with prevalence and with the value at stake.** Let $\beta$
be a strictly convex relative risk (`IsRelativeRisk`) with derivative $\beta'(k)$ within
$[0, \infty)$ at every $k \ge 0$, let $b \ge 0$, let $0 \le i_1 \le i_2$ be prevalences and
$0 \le v_1 \le v_2$ values at stake, and let $k_1 \ge 0$ and $k_2 \ge 0$ minimize
$k \mapsto k + \beta(k) b i_1 v_1$ and $k \mapsto k + \beta(k) b i_2 v_2$ (`distancingLoss`)
over $[0, \infty)$. Then $k_1 \le k_2$.

Source: derived here. -/
theorem le_of_isMinOn_distancingLoss_of_le (hβ : IsRelativeRisk β)
    (hstrict : StrictConvexOn ℝ (Ici 0) β)
    (hβ' : ∀ k, 0 ≤ k → HasDerivWithinAt β (β' k) (Ici 0) k) {b i₁ i₂ v₁ v₂ k₁ k₂ : ℝ}
    (hb : 0 ≤ b) (hi₁ : 0 ≤ i₁) (hi : i₁ ≤ i₂) (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂) (hk₁ : 0 ≤ k₁)
    (hk₂ : 0 ≤ k₂) (h₁ : IsMinOn (distancingLoss β (b * i₁ * v₁)) (Ici 0) k₁)
    (h₂ : IsMinOn (distancingLoss β (b * i₂ * v₂)) (Ici 0) k₂) : k₁ ≤ k₂ := by
  have hΔ : b * i₁ * v₁ ≤ b * i₂ * v₂ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hi hb) hv hv₁ (mul_nonneg hb (hi₁.trans hi))
  exact (le_of_isMinOn_distancingLoss hβ hstrict hβ' hΔ hk₁ hk₂ h₁ h₂).1

/-- **Zero investment at small prevalence or small value at stake.** Let $\beta$ be a strictly
convex relative risk (`IsRelativeRisk`) with derivative $\beta'(k)$ within $[0, \infty)$
at every $k \ge 0$, let $b$, the prevalence $i$ and the value at stake $v$ be real with
$-\beta'(0) b i v \le 1$, and let $k \ge 0$ minimize $k \mapsto k + \beta(k) b i v$
(`distancingLoss`) over $[0, \infty)$. Then $k = 0$.

Source: derived here. -/
theorem eq_zero_of_isMinOn_distancingLoss_of_le (hβ : IsRelativeRisk β)
    (hstrict : StrictConvexOn ℝ (Ici 0) β)
    (hβ' : ∀ k, 0 ≤ k → HasDerivWithinAt β (β' k) (Ici 0) k) {b i v k : ℝ}
    (hsmall : -β' 0 * (b * i * v) ≤ 1) (hk : 0 ≤ k)
    (hmin : IsMinOn (distancingLoss β (b * i * v)) (Ici 0) k) : k = 0 :=
  (eq_zero_iff_of_isMinOn_distancingLoss hβ hstrict hβ' hk hmin).1.2 hsmall

end Minimizer


/-! ### The epidemic and its equilibria -/

namespace DistancingGameParams

variable {P : DistancingGameParams} {β : ℝ → ℝ}

/-- **The epidemic under a population investment.** For parameters $P$, a relative risk $\beta$
and a population investment $\bar\kappa$, the functions $(S, I, R)$ solve
$S' = -b \beta(\bar\kappa) S I / N$, $I' = b \beta(\bar\kappa) S I / N - g I$
and $R' = g I$ at every time $t \ge 0$, with $x / 0$ read as $0$.

Source: introduced here, for the SIR model of T. C. Reluga, "Game theory of social distancing in
response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, section "Model", Eqs.
(1a)–(1c), which is stated there for the numbers $X$, $Y$ and $Z$ of susceptible, infected and
removed people as $X' = -\sigma(\bar c_s) \beta Y X$,
$Y' = \sigma(\bar c_s) \beta Y X - \gamma Y$ and $Z' = \gamma Y$. -/
structure IsDistancingEpidemic (P : DistancingGameParams) (β : ℝ → ℝ) (κbar S I R : ℝ → ℝ) :
    Prop where
  /-- Susceptibles are infected at rate $b \beta(\bar\kappa) S I / N$. -/
  hasDerivAt_susceptible :
    ∀ t, 0 ≤ t → HasDerivAt S (-(P.transmission * β (κbar t) * S t * I t / P.size)) t
  /-- Infectives gain new infections and are removed at rate $g$. -/
  hasDerivAt_infected : ∀ t, 0 ≤ t →
    HasDerivAt I (P.transmission * β (κbar t) * S t * I t / P.size - P.removal * I t) t
  /-- Removed individuals accumulate at rate $g I$. -/
  hasDerivAt_removed : ∀ t, 0 ≤ t → HasDerivAt R (P.removal * I t) t

/-- **A constant investment gives the Kermack–McKendrick system.** For parameters $P$, a function
$\beta$ and a constant population investment $k$, $(S, I, R)$ is the epidemic under $k$
(`IsDistancingEpidemic`) exactly when it solves the Kermack–McKendrick SIR system with
transmission rate $b \beta(k)$, removal rate $g$ and population size $N$ (`SIR.IsSolution`).

Source: derived here. -/
theorem isDistancingEpidemic_const_iff {k : ℝ} {S I R : ℝ → ℝ} :
    P.IsDistancingEpidemic β (fun _ => k) S I R ↔
      MathlibExt.Biology.Epidemiology.SIR.IsSolution (P.transmission * β k) P.removal P.size
        S I R :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- **Nash equilibrium of the social distancing game.** For parameters $P$ and a relative risk
$\beta$, a feedback strategy $\kappa^\star : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$,
the daily investment as a function of the numbers $S$ and $I$ of susceptible and infected people,
is a Nash equilibrium along $(S, I, R)$ when $(S, I, R)$ is the epidemic under the population
investment $\bar\kappa(t) = \kappa^\star(S(t), I(t))$ (`IsDistancingEpidemic`) and
$t \mapsto \kappa^\star(S(t), I(t))$ is a best response to the prevalence $I$
(`IsBestInvestment`).

Source: introduced here, for the Nash equilibria of T. C. Reluga, "Game theory of social distancing
in response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, section "Game Analysis",
which are stated there as strategies $c^*$ with $V_S(0; c, c^*) \le V_S(0; c^*, c^*)$ for
every alternative strategy $c$, represented in feedback form. -/
def IsDistancingNash (P : DistancingGameParams) (β : ℝ → ℝ) (κstar : ℝ → ℝ → ℝ)
    (S I R : ℝ → ℝ) : Prop :=
  P.IsDistancingEpidemic β (fun t => κstar (S t) (I t)) S I R ∧
    P.IsBestInvestment β I (fun t => κstar (S t) (I t))

/-- **Subgame-perfect equilibrium of the social distancing game.** For parameters $P$ and a
relative risk $\beta$, a feedback strategy
$\kappa^\star : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is subgame perfect along $(S, I, R)$
when it is a Nash equilibrium (`IsDistancingNash`) along the epidemic restarted at every time
$t_0 \ge 0$, that is along $(S(t_0 + \cdot), I(t_0 + \cdot), R(t_0 + \cdot))$.

Source: introduced here, for the subgame perfect equilibria of T. C. Reluga, "Game theory of social
distancing in response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, section "Game
Analysis", which are stated there as Nash equilibrium strategies that are also Nash equilibria at
every state the system may pass through. -/
def IsSubgamePerfectDistancing (P : DistancingGameParams) (β : ℝ → ℝ) (κstar : ℝ → ℝ → ℝ)
    (S I R : ℝ → ℝ) : Prop :=
  ∀ t₀, 0 ≤ t₀ → P.IsDistancingNash β κstar (fun t => S (t₀ + t)) (fun t => I (t₀ + t))
    (fun t => R (t₀ + t))

/-- **A Nash equilibrium satisfies the maximum principle.** Let $P$ have $b \ge 0$ and $N > 0$,
let $\beta$ be a relative risk (`IsRelativeRisk`), and let the feedback strategy $\kappa^\star$
be a Nash equilibrium along $(S, I, R)$ (`IsDistancingNash`) whose prevalence $I$ is an epidemic
course (`IsPrevalenceCourse`). Then at almost every time $t > 0$, $\kappa^\star(S(t), I(t))$
minimizes $k \mapsto k + \beta(k) \Delta(t)$ (`distancingLoss`) over $k \ge 0$, where
$\Delta(t) = b (I(t) / N) (V_S(t) - V_I)$ (`valueAtStake`), with $V_S$ the value of the
susceptible state (`susceptibleValue`) for the investment $t \mapsto \kappa^\star(S(t), I(t))$ and
$V_I$ the value of the infected state (`infectedValue`).

Source's version: if $c^*$ is a subgame perfect equilibrium, then $c^*(V_S, I)$ maximizes
$-(1 + V_S) \sigma(c) I - c$ over $c \ge 0$ when the population strategy is $\bar c = c^*$
(Eq. (13)).

Source: T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS
Computational Biology 6 (2010), e1000793, section "Game Analysis", Eq. (13). -/
theorem IsDistancingNash.ae_isMinOn_distancingLoss (hβ : IsRelativeRisk β)
    (hb : 0 ≤ P.transmission) (hN : 0 < P.size) {κstar : ℝ → ℝ → ℝ} {S I R : ℝ → ℝ}
    (hI : IsPrevalenceCourse I) (h : P.IsDistancingNash β κstar S I R) :
    ∀ᵐ t, 0 < t → IsMinOn (distancingLoss β
      (P.valueAtStake β I (fun t => κstar (S t) (I t)) t)) (Ici 0) (κstar (S t) (I t)) :=
  h.2.ae_isMinOn_distancingLoss hβ hb hN hI

end DistancingGameParams

end Domains.Biology.Epidemiology.SocialDistancingGame
