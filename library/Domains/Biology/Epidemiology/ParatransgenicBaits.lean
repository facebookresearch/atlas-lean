/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# The Ross–Macdonald model with paratransgenic sugar baits

Humans follow SIS dynamics and mosquitoes the Ross–Macdonald dynamics with a fixed extrinsic
incubation period, and sugar baits laced with genetically modified bacteria remove susceptible
and exposed mosquitoes from transmission until the effect wears off.

* `Domains.Biology.Epidemiology.ParatransgenicBaits.Params`: the parameters.
* `Domains.Biology.Epidemiology.ParatransgenicBaits.Params.removedFraction`,
  `Domains.Biology.Epidemiology.ParatransgenicBaits.Params.incubationHazard` and
  `Domains.Biology.Epidemiology.ParatransgenicBaits.Params.reproductionNumber`: the disease-free
  proportion $r_{df}$ of removed mosquitoes, the hazard $\Lambda$ during the incubation period and
  the basic reproduction number $R_0$, by the page's formulas.
* `Domains.Biology.Epidemiology.ParatransgenicBaits.Params.IsSolution` and
  `Domains.Biology.Epidemiology.ParatransgenicBaits.Params.IsEquilibrium`: the delay system in the
  proportions $(i_h, i_m, r_m)$ and its equilibria.
* `Domains.Biology.Epidemiology.ParatransgenicBaits.Params.equilibria`: the disease-free state
  $(0, 0, r_{df})$ is an equilibrium; if $R_0 \le 1$, it is the only equilibrium with
  $i_h \ge 0$; if $R_0 > 1$, there is also the endemic equilibrium with the page's $i_h^*$ and
  $r_m^* = r_{df}(1 - i_m^*)$, and these two are all the equilibria.
* `Domains.Biology.Epidemiology.ParatransgenicBaits.Params.reproductionNumber_of_x_eq_zero`:
  without baits ($x = 0$), $R_0$ is the Ross–Macdonald number
  $a^2 b c m e^{-\delta \tau}/(\mu \delta)$.

The equations of the delay systems are introduced here; the page describes the models in words.
The stability of the disease-free state is stated in
`WantedExt.Biology.Epidemiology.ParatransgenicBaitsWanted`.
-/

public section

namespace Domains.Biology.Epidemiology.ParatransgenicBaits

open Real Set

/-- **Parameters of the Ross–Macdonald model with paratransgenic sugar baits.** Humans are
susceptible or infected and recover at rate $\mu$; there are $m$ mosquitoes per human, born and
dying at rate $\delta$. A mosquito takes meals at rate $a$: a fraction $p$ of its meals are blood
meals and $q = 1 - p$ are sugar meals, and there are $x$ sugar baits per human. A bite of an
infectious mosquito infects a susceptible human with probability $b$, and a bite on an infected
human infects a mosquito with probability $c$. A bait meal removes a susceptible or exposed
mosquito with probability $\gamma$, removed mosquitoes revert to susceptible at rate $\theta$, and
the extrinsic incubation period is $\tau$. The ranges $a, b, c, m, \delta, \mu > 0$, $0 < p \le 1$
and $x, \gamma, \theta, \tau \ge 0$ are left implicit on the page and are the reading introduced
here; the results do not require $b$, $c$ or $\gamma$ to be at most $1$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 2)][kotnis2013evaluating] (not read; unverified). -/
structure Params where
  /-- The meal rate $a$ of a mosquito. -/
  a : ℝ
  /-- The probability $b$ that a bite of an infectious mosquito infects a susceptible human. -/
  b : ℝ
  /-- The probability $c$ that a bite on an infected human infects a mosquito. -/
  c : ℝ
  /-- The number $m$ of mosquitoes per human. -/
  m : ℝ
  /-- The fraction $p$ of meals that are blood meals. -/
  p : ℝ
  /-- The number $x$ of sugar baits per human. -/
  x : ℝ
  /-- The probability $\gamma$ that a bait meal removes a susceptible or exposed mosquito. -/
  γ : ℝ
  /-- The rate $\theta$ at which removed mosquitoes revert to susceptible. -/
  θ : ℝ
  /-- The birth and death rate $\delta$ of mosquitoes. -/
  δ : ℝ
  /-- The recovery rate $\mu$ of humans. -/
  μ : ℝ
  /-- The extrinsic incubation period $\tau$. -/
  τ : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  m_pos : 0 < m
  p_pos : 0 < p
  p_le_one : p ≤ 1
  x_nonneg : 0 ≤ x
  γ_nonneg : 0 ≤ γ
  θ_nonneg : 0 ≤ θ
  δ_pos : 0 < δ
  μ_pos : 0 < μ
  τ_nonneg : 0 ≤ τ

namespace Params

variable (P : Params)

/-- **Disease-free proportion of removed mosquitoes in the paratransgenic bait model.** For the
parameters of the model (meal rate $a$, removal probability $\gamma$, blood-meal fraction $p$ with
$q = 1 - p$, bait density $x$, mosquito death rate $\delta$ and reversion rate $\theta$),

$$r_{df} = \frac{a \gamma q x}{(p + q x)(\delta + \theta) + a \gamma q x}.$$

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.1)][kotnis2013evaluating] (not read; unverified). -/
@[expose] noncomputable def removedFraction : ℝ :=
  P.a * P.γ * (1 - P.p) * P.x /
    ((P.p + (1 - P.p) * P.x) * (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * P.x)

/-- **Incubation-period hazard in the paratransgenic bait model.** For the parameters of the model
(meal rate $a$, removal probability $\gamma$, blood-meal fraction $p$ with $q = 1 - p$, bait
density $x$ and mosquito death rate $\delta$),

$$\Lambda = \delta + \frac{a \gamma q x}{p + q x},$$

the rate at which an exposed mosquito dies or is removed by a bait meal.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 2)][kotnis2013evaluating] (not read; unverified). -/
@[expose] noncomputable def incubationHazard : ℝ :=
  P.δ + P.a * P.γ * (1 - P.p) * P.x / (P.p + (1 - P.p) * P.x)

-- The reproduction number is the page's product formula. Main's next-generation reproduction
-- number (`MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0`) is the spectral radius of the
-- next-generation matrix, which for this human–mosquito cycle is the square root of the page's
-- `R₀`, so it is not used.
/-- **Basic reproduction number of the paratransgenic bait model.** For the parameters of the
model (meal rate $a$, infection probabilities $b$ and $c$, mosquitoes per human $m$, blood-meal
fraction $p$ with $q = 1 - p$, bait density $x$, death rate $\delta$, recovery rate $\mu$ and
incubation period $\tau$), with the disease-free proportion $r_{df}$ of removed mosquitoes and
the hazard $\Lambda$ during the incubation period,

$$R_0 = \frac{a^2 b c m p^2 (1 - r_{df}) e^{-\Lambda \tau}}{\delta \mu (p + q x)^2}.$$

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.1)][kotnis2013evaluating] (not read; unverified). -/
@[expose] noncomputable def reproductionNumber : ℝ :=
  P.a ^ 2 * P.b * P.c * P.m * P.p ^ 2 * (1 - P.removedFraction) *
      exp (-(P.incubationHazard * P.τ)) / (P.δ * P.μ * (P.p + (1 - P.p) * P.x) ^ 2)

/-- **Delay system of the paratransgenic bait model.** For the parameters of the model (meal rate
$a$, infection probabilities $b$ and $c$, mosquitoes per human $m$, blood-meal fraction $p$ with
$q = 1 - p$, bait density $x$, removal probability $\gamma$, reversion rate $\theta$, death rate
$\delta$, recovery rate $\mu$, incubation period $\tau$ and hazard $\Lambda$ during the incubation
period), real functions $i_h$, $i_m$ and $r_m$ of time (the proportions of infected humans,
infectious mosquitoes and removed mosquitoes) solve the delay system when they are continuous on
the whole line and, at every $t \ge 0$, have the right derivatives

$$i_h' = \frac{a p}{p + q x} b m \, i_m (1 - i_h) - \mu i_h, \qquad
r_m' = \frac{a q x}{p + q x} \gamma (1 - i_m - r_m) - (\delta + \theta) r_m,$$

$$i_m' = \frac{a p}{p + q x} c \, e^{-\Lambda \tau} \, i_h(t - \tau) \,
(1 - i_m(t - \tau) - r_m(t - \tau)) - \delta i_m,$$

with the values for $t \le 0$ as their history. Blood meals occur at rate $a p/(p + q x)$ and bait
meals at rate $a q x/(p + q x)$ per mosquito, and bait removal acts on the susceptible and exposed
mosquitoes, the fraction $1 - i_m - r_m$. The page describes this system in words and does not
write it out; the equations are introduced here, chosen to reproduce the page's $r_{df}$,
$\Lambda$, $R_0$ and $i_h^*$, and the susceptible factor of a new mosquito infection is taken at
the infection time $t - \tau$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.1)][kotnis2013evaluating] (not read; unverified). -/
structure IsSolution (ih im rm : ℝ → ℝ) : Prop where
  continuous_ih : Continuous ih
  continuous_im : Continuous im
  continuous_rm : Continuous rm
  hasDerivWithinAt_ih : ∀ t, 0 ≤ t → HasDerivWithinAt ih
    (P.a * P.p / (P.p + (1 - P.p) * P.x) * P.b * P.m * im t * (1 - ih t) - P.μ * ih t) (Ici t) t
  hasDerivWithinAt_im : ∀ t, 0 ≤ t → HasDerivWithinAt im
    (P.a * P.p / (P.p + (1 - P.p) * P.x) * P.c * exp (-(P.incubationHazard * P.τ)) *
      ih (t - P.τ) * (1 - im (t - P.τ) - rm (t - P.τ)) - P.δ * im t) (Ici t) t
  hasDerivWithinAt_rm : ∀ t, 0 ≤ t → HasDerivWithinAt rm
    (P.a * (1 - P.p) * P.x / (P.p + (1 - P.p) * P.x) * P.γ * (1 - im t - rm t) -
      (P.δ + P.θ) * rm t) (Ici t) t

/-- **Equilibria of the paratransgenic bait model.** For the parameters of the model (meal rate
$a$, infection probabilities $b$ and $c$, mosquitoes per human $m$, blood-meal fraction $p$ with
$q = 1 - p$, bait density $x$, removal probability $\gamma$, reversion rate $\theta$, death rate
$\delta$, recovery rate $\mu$, incubation period $\tau$ and hazard $\Lambda$ during the incubation
period), the state $(i_h, i_m, r_m)$ is an equilibrium when the right-hand sides of the delay
system vanish at the constant state:

$$\frac{a p}{p + q x} b m \, i_m (1 - i_h) = \mu i_h, \qquad
\frac{a p}{p + q x} c \, e^{-\Lambda \tau} \, i_h (1 - i_m - r_m) = \delta i_m,$$

$$\frac{a q x}{p + q x} \gamma (1 - i_m - r_m) = (\delta + \theta) r_m.$$

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.1)][kotnis2013evaluating] (not read; unverified). -/
@[expose] def IsEquilibrium (ih im rm : ℝ) : Prop :=
  P.a * P.p / (P.p + (1 - P.p) * P.x) * P.b * P.m * im * (1 - ih) - P.μ * ih = 0 ∧
    P.a * P.p / (P.p + (1 - P.p) * P.x) * P.c * exp (-(P.incubationHazard * P.τ)) * ih *
      (1 - im - rm) - P.δ * im = 0 ∧
    P.a * (1 - P.p) * P.x / (P.p + (1 - P.p) * P.x) * P.γ * (1 - im - rm) -
      (P.δ + P.θ) * rm = 0

/-- **Constant solutions of the paratransgenic bait model.** For the parameters of the model, the
constant functions with values $i_h$, $i_m$ and $r_m$ solve the delay system exactly when
$(i_h, i_m, r_m)$ is an equilibrium.

Source: derived here. -/
theorem isSolution_const_iff (ih im rm : ℝ) :
    P.IsSolution (fun _ => ih) (fun _ => im) (fun _ => rm) ↔ P.IsEquilibrium ih im rm := by
  rw [IsEquilibrium]
  constructor
  · intro h
    have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
    exact ⟨hu.eq_deriv _ (h.hasDerivWithinAt_ih 0 le_rfl) (hasDerivWithinAt_const _ _ ih),
      hu.eq_deriv _ (h.hasDerivWithinAt_im 0 le_rfl) (hasDerivWithinAt_const _ _ im),
      hu.eq_deriv _ (h.hasDerivWithinAt_rm 0 le_rfl) (hasDerivWithinAt_const _ _ rm)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨continuous_const, continuous_const, continuous_const, fun t _ => ?_, fun t _ => ?_,
      fun t _ => ?_⟩
    · rw [h1]; exact hasDerivWithinAt_const _ _ _
    · rw [h2]; exact hasDerivWithinAt_const _ _ _
    · rw [h3]; exact hasDerivWithinAt_const _ _ _

/-! ### Reduction of the equilibrium equations -/

private theorem meal_pos : 0 < P.p + (1 - P.p) * P.x := by
  have := P.p_pos; have := P.p_le_one; have := P.x_nonneg
  nlinarith

private theorem baitTerm_nonneg : 0 ≤ P.a * P.γ * (1 - P.p) * P.x := by
  have := P.a_pos; have := P.γ_nonneg; have := P.p_le_one; have := P.x_nonneg
  have h1 : 0 ≤ 1 - P.p := by linarith
  positivity

private theorem removedDenom_pos :
    0 < (P.p + (1 - P.p) * P.x) * (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * P.x := by
  have := P.meal_pos; have := P.baitTerm_nonneg; have := P.δ_pos; have := P.θ_nonneg
  nlinarith

private theorem one_sub_removedFraction_pos : 0 < 1 - P.removedFraction := by
  rw [removedFraction, sub_pos, div_lt_one P.removedDenom_pos]
  have := P.meal_pos; have := P.δ_pos; have := P.θ_nonneg
  nlinarith

private theorem removedFraction_nonneg : 0 ≤ P.removedFraction := by
  rw [removedFraction]
  exact div_nonneg P.baitTerm_nonneg P.removedDenom_pos.le

-- The factors $A = \frac{a p}{p + q x} \frac{b m}{\mu}$ and
-- $K = \frac{a p}{p + q x} \frac{c e^{-\Lambda \tau} (1 - r_{df})}{\delta}$, with $R_0 = A K$.
private noncomputable def hostFactor : ℝ :=
  P.a * P.p / (P.p + (1 - P.p) * P.x) * P.b * P.m / P.μ

private noncomputable def vectorFactor : ℝ :=
  P.a * P.p / (P.p + (1 - P.p) * P.x) * P.c * exp (-(P.incubationHazard * P.τ)) *
    (1 - P.removedFraction) / P.δ

private theorem hostFactor_pos : 0 < P.hostFactor := by
  have := P.meal_pos; have := P.a_pos; have := P.p_pos; have := P.b_pos; have := P.m_pos
  have := P.μ_pos
  unfold hostFactor; positivity

private theorem vectorFactor_pos : 0 < P.vectorFactor := by
  have := P.meal_pos; have := P.a_pos; have := P.p_pos; have := P.c_pos; have := P.δ_pos
  have := P.one_sub_removedFraction_pos
  unfold vectorFactor; positivity

private theorem reproductionNumber_eq_mul :
    P.reproductionNumber = P.hostFactor * P.vectorFactor := by
  have := P.meal_pos; have := P.δ_pos; have := P.μ_pos
  rw [reproductionNumber]; unfold hostFactor vectorFactor
  field_simp

private theorem isEquilibrium_iff_factors (ih im rm : ℝ) : P.IsEquilibrium ih im rm ↔
    P.hostFactor * im * (1 - ih) = ih ∧ P.vectorFactor * ih * (1 - im) = im ∧
      rm = P.removedFraction * (1 - im) := by
  have hw := P.meal_pos; have hD := P.removedDenom_pos; have hδ := P.δ_pos; have hμ := P.μ_pos
  have h1 : ∀ ih im : ℝ, P.a * P.p / (P.p + (1 - P.p) * P.x) * P.b * P.m * im * (1 - ih) -
      P.μ * ih = P.μ * (P.hostFactor * im * (1 - ih) - ih) := by
    intro ih im; unfold hostFactor; field_simp
  have h3 : ∀ im rm : ℝ, P.a * (1 - P.p) * P.x / (P.p + (1 - P.p) * P.x) * P.γ *
      (1 - im - rm) - (P.δ + P.θ) * rm =
      ((P.p + (1 - P.p) * P.x) * (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * P.x) /
        (P.p + (1 - P.p) * P.x) * (P.removedFraction * (1 - im) - rm) := by
    intro im rm
    have hrD : P.removedFraction * ((P.p + (1 - P.p) * P.x) * (P.δ + P.θ) +
        P.a * P.γ * (1 - P.p) * P.x) = P.a * P.γ * (1 - P.p) * P.x := by
      rw [removedFraction, div_mul_cancel₀ _ hD.ne']
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_sub' hw.ne',
      div_eq_div_iff hw.ne' hw.ne']
    linear_combination (-(1 - im) * (P.p + (1 - P.p) * P.x)) * hrD
  have h2 : ∀ ih im : ℝ, P.a * P.p / (P.p + (1 - P.p) * P.x) * P.c *
      exp (-(P.incubationHazard * P.τ)) * ih * (1 - im - P.removedFraction * (1 - im)) -
      P.δ * im = P.δ * (P.vectorFactor * ih * (1 - im) - im) := by
    intro ih im; unfold vectorFactor; field_simp
  rw [IsEquilibrium, h1, h3]
  have hc : ((P.p + (1 - P.p) * P.x) * (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * P.x) /
      (P.p + (1 - P.p) * P.x) ≠ 0 := (div_pos hD hw).ne'
  constructor
  · rintro ⟨e1, e2, e3⟩
    have hr : rm = P.removedFraction * (1 - im) := by
      rcases mul_eq_zero.1 e3 with h | h
      · exact absurd h hc
      · linarith
    subst hr
    rw [h2] at e2
    refine ⟨?_, ?_, rfl⟩
    · rcases mul_eq_zero.1 e1 with h | h
      · exact absurd h hμ.ne'
      · linarith
    · rcases mul_eq_zero.1 e2 with h | h
      · exact absurd h hδ.ne'
      · linarith
  · rintro ⟨e1, e2, rfl⟩
    refine ⟨by rw [e1]; ring, ?_, by ring⟩
    rw [h2, e2]; ring

-- An equilibrium with $i_h \ne 0$ has $i_h = (R_0 - 1)/(R_0 + K)$ and
-- $i_m = K i_h/(1 + K i_h)$.
private theorem eq_of_isEquilibrium_of_ne {ih im rm : ℝ} (h : P.IsEquilibrium ih im rm)
    (hih : ih ≠ 0) :
    ih = (P.reproductionNumber - 1) / (P.reproductionNumber + P.vectorFactor) ∧
      im = P.vectorFactor * ih / (1 + P.vectorFactor * ih) := by
  obtain ⟨e1, e2, -⟩ := (P.isEquilibrium_iff_factors ih im rm).1 h
  have hK := P.vectorFactor_pos; have hA := P.hostFactor_pos
  have hden : 1 + P.vectorFactor * ih ≠ 0 := by
    intro h0
    have : im * (1 + P.vectorFactor * ih) = P.vectorFactor * ih := by linarith
    rw [h0, mul_zero] at this
    linarith
  have him : im = P.vectorFactor * ih / (1 + P.vectorFactor * ih) := by
    field_simp; linarith
  refine ⟨?_, him⟩
  have key : P.hostFactor * P.vectorFactor * (1 - ih) = 1 + P.vectorFactor * ih := by
    have : P.hostFactor * (P.vectorFactor * ih / (1 + P.vectorFactor * ih)) * (1 - ih) = ih := by
      rw [← him]; exact e1
    field_simp at this
    linear_combination this
  rw [P.reproductionNumber_eq_mul]
  have hpos : 0 < P.hostFactor * P.vectorFactor + P.vectorFactor := by positivity
  field_simp
  linarith

-- The disease-free state is an equilibrium, and every equilibrium with $i_h = 0$ is it.
private theorem isEquilibrium_zero_iff (im rm : ℝ) :
    P.IsEquilibrium 0 im rm ↔ im = 0 ∧ rm = P.removedFraction := by
  rw [isEquilibrium_iff_factors]
  have hA := P.hostFactor_pos
  constructor
  · rintro ⟨e1, e2, e3⟩
    have him : im = 0 := by
      have : P.hostFactor * im = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hA.ne'
      · exact h
    subst him
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by ring, by ring, by ring⟩

/-- **Equilibria and threshold of the paratransgenic bait model.** For the parameters of the model,
with $q = 1 - p$, the disease-free proportion $r_{df}$ of removed mosquitoes, the hazard $\Lambda$
during the incubation period and the basic reproduction number $R_0$, the disease-free state
$(i_h, i_m, r_m) = (0, 0, r_{df})$ is an equilibrium. If $R_0 \le 1$, it is the only equilibrium
with $i_h \ge 0$. If $R_0 > 1$, the proportion

$$i_h^* = \frac{(R_0 - 1) \delta \mu (p + q x)^2}{(1 - r_{df}) a c p e^{-\Lambda \tau}
(a b m p + \mu (p + q x))}$$

lies in $(0, 1)$, some $i_m^*$ in $(0, 1)$ makes $(i_h^*, i_m^*, r_{df}(1 - i_m^*))$ an
equilibrium, and these two states are the only equilibria.

The page states the uniqueness for $R_0 \le 1$ without the restriction $i_h \ge 0$, and also the
stability of the disease-free state for $R_0 \le 1$ and its instability for $R_0 > 1$, which this
statement does not include.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.1, Theorem 1)][kotnis2013evaluating] (not read; unverified). -/
theorem equilibria :
    P.IsEquilibrium 0 0 P.removedFraction ∧
    (P.reproductionNumber ≤ 1 → ∀ ih im rm, P.IsEquilibrium ih im rm → 0 ≤ ih →
      ih = 0 ∧ im = 0 ∧ rm = P.removedFraction) ∧
    (1 < P.reproductionNumber →
      let ihStar := (P.reproductionNumber - 1) * P.δ * P.μ * (P.p + (1 - P.p) * P.x) ^ 2 /
        ((1 - P.removedFraction) * P.a * P.c * P.p * exp (-(P.incubationHazard * P.τ)) *
          (P.a * P.b * P.m * P.p + P.μ * (P.p + (1 - P.p) * P.x)))
      0 < ihStar ∧ ihStar < 1 ∧ ∃ imStar, 0 < imStar ∧ imStar < 1 ∧
        P.IsEquilibrium ihStar imStar (P.removedFraction * (1 - imStar)) ∧
        ∀ ih im rm, P.IsEquilibrium ih im rm →
          (ih = 0 ∧ im = 0 ∧ rm = P.removedFraction) ∨
            (ih = ihStar ∧ im = imStar ∧ rm = P.removedFraction * (1 - imStar))) := by
  have hK := P.vectorFactor_pos; have hA := P.hostFactor_pos
  have hR := P.reproductionNumber_eq_mul
  refine ⟨(P.isEquilibrium_zero_iff 0 P.removedFraction).2 ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro hle ih im rm h hih
    rcases eq_or_lt_of_le hih with h0 | h0
    · subst h0
      exact ⟨rfl, (P.isEquilibrium_zero_iff im rm).1 h⟩
    · exfalso
      obtain ⟨e, -⟩ := P.eq_of_isEquilibrium_of_ne h h0.ne'
      have hpos : 0 < P.reproductionNumber + P.vectorFactor := by rw [hR]; positivity
      have : 0 < (P.reproductionNumber - 1) / (P.reproductionNumber + P.vectorFactor) := by
        rw [← e]; exact h0
      have := (div_pos_iff_of_pos_right hpos).1 this
      linarith
  · intro hgt
    -- The page's $i_h^*$ is $(R_0 - 1)/(R_0 + K)$.
    have hstar : (P.reproductionNumber - 1) * P.δ * P.μ * (P.p + (1 - P.p) * P.x) ^ 2 /
        ((1 - P.removedFraction) * P.a * P.c * P.p * exp (-(P.incubationHazard * P.τ)) *
          (P.a * P.b * P.m * P.p + P.μ * (P.p + (1 - P.p) * P.x))) =
        (P.reproductionNumber - 1) / (P.reproductionNumber + P.vectorFactor) := by
      have := P.meal_pos; have := P.δ_pos; have := P.μ_pos; have := P.a_pos; have := P.c_pos
      have := P.p_pos; have := P.b_pos; have := P.m_pos; have := P.one_sub_removedFraction_pos
      rw [hR]; unfold hostFactor vectorFactor
      field_simp
    intro ihStar
    show 0 < ihStar ∧ ihStar < 1 ∧ _
    have hih : ihStar = (P.reproductionNumber - 1) / (P.reproductionNumber + P.vectorFactor) :=
      hstar
    have hpos : 0 < P.reproductionNumber + P.vectorFactor := by rw [hR]; positivity
    have h0 : 0 < ihStar := by rw [hih]; exact div_pos (by linarith) hpos
    have h1 : ihStar < 1 := by rw [hih, div_lt_one hpos]; linarith
    have hKi : 0 < P.vectorFactor * ihStar := mul_pos hK h0
    refine ⟨h0, h1, P.vectorFactor * ihStar / (1 + P.vectorFactor * ihStar),
      div_pos hKi (by linarith), (div_lt_one (by linarith)).2 (by linarith), ?_, ?_⟩
    · rw [isEquilibrium_iff_factors]
      refine ⟨?_, ?_, rfl⟩
      · rw [hih, hR] at *
        field_simp
        ring
      · field_simp
        ring
    · intro ih im rm h
      by_cases hz : ih = 0
      · subst hz
        exact Or.inl ⟨rfl, (P.isEquilibrium_zero_iff im rm).1 h⟩
      · right
        obtain ⟨e1, e2⟩ := P.eq_of_isEquilibrium_of_ne h hz
        have e3 := ((P.isEquilibrium_iff_factors ih im rm).1 h).2.2
        have hi : ih = ihStar := by rw [hih, e1]
        subst hi
        refine ⟨rfl, e2, ?_⟩
        rw [e3, e2]

/-- **Reproduction number of the paratransgenic bait model without baits.** For the parameters of
the model with no baits ($x = 0$), the basic reproduction number is the Ross–Macdonald number

$$R_0 = \frac{a^2 b c m e^{-\delta \tau}}{\mu \delta}.$$

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.1, Theorem 1)][kotnis2013evaluating] (not read; unverified). -/
theorem reproductionNumber_of_x_eq_zero (h : P.x = 0) :
    P.reproductionNumber = P.a ^ 2 * P.b * P.c * P.m * exp (-(P.δ * P.τ)) / (P.μ * P.δ) := by
  have := P.p_pos; have := P.δ_pos; have := P.μ_pos
  rw [reproductionNumber, removedFraction, incubationHazard, h]
  simp only [mul_zero, zero_div, add_zero, sub_zero]
  field_simp

end Params

end Domains.Biology.Epidemiology.ParatransgenicBaits
