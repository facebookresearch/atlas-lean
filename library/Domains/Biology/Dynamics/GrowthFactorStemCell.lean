/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equilibria of the stem cell–growth factor delay model of hematopoiesis

Quiescent hematopoietic stem cells `Q` re-enter the cell cycle at a rate `β(Q, E)` that depends
on the growth factor concentration `E`, divide after a cycle of duration `τ` during which they die
at rate `γ`, and differentiate into mature blood cells `M` at the flux `g(Q)`; mature cells
regulate the growth factor through the feedback `f(M)`. The model is a system of delay
differential equations. This module characterizes its steady states: the trivial one
`(0, 0, f(0)/k)` always exists, and a positive one exists exactly when
`δ + g'(0) < (2e^{-γτ} - 1) β(0, f(0)/k)`, in which case it is unique. For `γ > 0` the condition
is a bound `τ < τ_max` on the cycle duration. Boundedness of solutions, the stability of the
trivial steady state and its bifurcation are not treated here.

## Conventions

- A solution is a triple of functions on the whole line, continuous and nonnegative from `-τ` on,
  with the history on `[-τ, 0]` and right derivatives at every `t ≥ 0` given by the equations;
  a steady state is a constant solution.
- The rates `g`, `f` and `β` are functions on the whole line (on the plane for `β`); the
  hypotheses only constrain them on the nonnegative values.
- The monotonicity of `f` and of `β` in `E` is read weakly: `f` is nonincreasing and `β` is
  nondecreasing in `E`. The decrease of `β` in `Q` is read strictly for `E > 0` (at `E = 0` it
  vanishes by assumption); this strictness is what makes the positive steady state unique.

## References

* [M. Adimy, F. Crauste and S. Ruan, *Modelling hematopoiesis mediated by growth factors with
  applications to periodic hematological diseases*][adimy2009modelling] (not read; unverified).
-/

public section

open Set Filter Topology

namespace Domains.Biology.Dynamics.GrowthFactorStemCell

/-- **Parameters of the stem cell–growth factor delay model.** The death rate $\delta$ of
quiescent stem cells, the clearance rate $\mu$ of mature blood cells, the degradation rate $k$ of
the growth factor, the apoptosis rate $\gamma$ of proliferating cells, the cell-cycle duration
$\tau$, the differentiation flux $g(Q)$, the feedback $f(M)$ of mature cells on the growth factor
and the rate $\beta(Q, E)$ at which quiescent cells re-enter the cell cycle.

Source: as defined on the repository page
[Equilibria of the stem cell–growth factor delay model of hematopoiesis](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/cell-and-tissue-dynamics/cell-populations-physiology-and-mechanics/growth-factor-feedback-in-hematopoiesis/equilibria-of-the-stem-cell-growth-factor-delay-model.md),
which credits [M. Adimy, F. Crauste and S. Ruan, *Modelling hematopoiesis mediated by growth
factors with applications to periodic hematological diseases* (Section 2 (Propositions 2.1 and
2.2) and Section 3 (Proposition 3.1))][adimy2009modelling] (not read; unverified). -/
structure Params where
  /-- The death rate $\delta$ of quiescent stem cells. -/
  death : ℝ
  /-- The clearance rate $\mu$ of mature blood cells. -/
  clearance : ℝ
  /-- The degradation rate $k$ of the growth factor. -/
  degradation : ℝ
  /-- The apoptosis rate $\gamma$ of proliferating cells. -/
  apoptosis : ℝ
  /-- The cell-cycle duration $\tau$. -/
  delay : ℝ
  /-- The differentiation flux $g(Q)$. -/
  differentiation : ℝ → ℝ
  /-- The feedback $f(M)$ of mature cells on the growth factor. -/
  feedback : ℝ → ℝ
  /-- The re-entry rate $\beta(Q, E)$ of quiescent cells into the cell cycle. -/
  reentry : ℝ → ℝ → ℝ

namespace Params

variable (P : Params)

/-- **Admissible parameters.** Parameters of the stem cell–growth factor delay model, with death
rate $\delta$, clearance rate $\mu$, degradation rate $k$, apoptosis rate $\gamma$, cycle
duration $\tau$, differentiation flux $g$, feedback $f$ and re-entry rate $\beta$, are admissible
when $\delta \ge 0$, $\mu > 0$, $k > 0$, $\gamma \ge 0$ and $\tau \ge 0$, and on the nonnegative
values: $g$ is continuously differentiable, nonnegative, positive away from $0$, with $g(0) = 0$
and $Q \mapsto g(Q)/Q$ nondecreasing on $Q > 0$; $f$ is continuously differentiable, positive and
nonincreasing, with $f(M) \to 0$ as $M \to \infty$; $\beta$ is continuously differentiable,
nondecreasing in $E$ with $\beta(Q, 0) = 0$ and, for $E > 0$, strictly decreasing in $Q$; and
$\beta(Q, f(g(Q)/\mu)/k) \to 0$ as $Q \to \infty$. Reading the decrease of $\beta$ in $Q$ as
strict for $E > 0$ is introduced here.

Source: as defined on the repository page
[Equilibria of the stem cell–growth factor delay model of hematopoiesis](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/cell-and-tissue-dynamics/cell-populations-physiology-and-mechanics/growth-factor-feedback-in-hematopoiesis/equilibria-of-the-stem-cell-growth-factor-delay-model.md),
which credits [M. Adimy, F. Crauste and S. Ruan, *Modelling hematopoiesis mediated by growth
factors with applications to periodic hematological diseases* (Section 2 (Propositions 2.1 and
2.2) and Section 3 (Proposition 3.1))][adimy2009modelling] (not read; unverified). -/
structure Admissible : Prop where
  death_nonneg : 0 ≤ P.death
  clearance_pos : 0 < P.clearance
  degradation_pos : 0 < P.degradation
  apoptosis_nonneg : 0 ≤ P.apoptosis
  delay_nonneg : 0 ≤ P.delay
  contDiffOn_differentiation : ContDiffOn ℝ 1 P.differentiation (Ici 0)
  differentiation_zero : P.differentiation 0 = 0
  differentiation_pos : ∀ Q, 0 < Q → 0 < P.differentiation Q
  monotoneOn_differentiation_div : MonotoneOn (fun Q ↦ P.differentiation Q / Q) (Ioi 0)
  contDiffOn_feedback : ContDiffOn ℝ 1 P.feedback (Ici 0)
  feedback_pos : ∀ M, 0 ≤ M → 0 < P.feedback M
  antitoneOn_feedback : AntitoneOn P.feedback (Ici 0)
  tendsto_feedback : Tendsto P.feedback atTop (𝓝 0)
  contDiffOn_reentry : ContDiffOn ℝ 1 (Function.uncurry P.reentry) (Ici 0 ×ˢ Ici 0)
  monotoneOn_reentry : ∀ Q, 0 ≤ Q → MonotoneOn (P.reentry Q) (Ici 0)
  reentry_zero : ∀ Q, 0 ≤ Q → P.reentry Q 0 = 0
  strictAntiOn_reentry : ∀ E, 0 < E → StrictAntiOn (fun Q ↦ P.reentry Q E) (Ici 0)
  tendsto_reentry : Tendsto (fun Q ↦ P.reentry Q
    (P.feedback (P.differentiation Q / P.clearance) / P.degradation)) atTop (𝓝 0)

/-- **Solutions of the stem cell–growth factor delay model.** For parameters with death rate
$\delta$, clearance rate $\mu$, degradation rate $k$, apoptosis rate $\gamma$, cycle duration
$\tau$, differentiation flux $g$, feedback $f$ and re-entry rate $\beta$, a triple $(Q, M, E)$ of
functions of time is a solution when the three functions are continuous and nonnegative on
$[-\tau, \infty)$, with their restrictions to $[-\tau, 0]$ as history, and at every time
$t \ge 0$ their right derivatives are given by

$$Q'(t) = -\delta Q(t) - g(Q(t)) - \beta(Q(t), E(t))\, Q(t) +
2 e^{-\gamma \tau} \beta(Q(t - \tau), E(t - \tau))\, Q(t - \tau),$$

$$M'(t) = -\mu M(t) + g(Q(t)), \qquad E'(t) = -k E(t) + f(M(t)).$$

Requiring nonnegativity and right derivatives from time $0$ on is introduced here.

Source: as defined on the repository page
[Equilibria of the stem cell–growth factor delay model of hematopoiesis](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/cell-and-tissue-dynamics/cell-populations-physiology-and-mechanics/growth-factor-feedback-in-hematopoiesis/equilibria-of-the-stem-cell-growth-factor-delay-model.md),
which credits [M. Adimy, F. Crauste and S. Ruan, *Modelling hematopoiesis mediated by growth
factors with applications to periodic hematological diseases* (Section 2 (Propositions 2.1 and
2.2) and Section 3 (Proposition 3.1))][adimy2009modelling] (not read; unverified). -/
def IsSolution (Q M E : ℝ → ℝ) : Prop :=
  ContinuousOn Q (Ici (-P.delay)) ∧ ContinuousOn M (Ici (-P.delay)) ∧
    ContinuousOn E (Ici (-P.delay)) ∧
    (∀ t ≥ -P.delay, 0 ≤ Q t ∧ 0 ≤ M t ∧ 0 ≤ E t) ∧
    ∀ t ≥ 0,
      HasDerivWithinAt Q (-(P.death * Q t) - P.differentiation (Q t) - P.reentry (Q t) (E t) * Q t +
        2 * Real.exp (-(P.apoptosis * P.delay)) * P.reentry (Q (t - P.delay)) (E (t - P.delay)) *
          Q (t - P.delay)) (Ici t) t ∧
      HasDerivWithinAt M (-(P.clearance * M t) + P.differentiation (Q t)) (Ici t) t ∧
      HasDerivWithinAt E (-(P.degradation * E t) + P.feedback (M t)) (Ici t) t

/-- **Steady states of the stem cell–growth factor delay model.** For parameters of the model,
a triple $(Q, M, E)$ of numbers is a steady state when the constant functions with these values
form a solution of the delay system (continuous and nonnegative from time $-\tau$ on, with right
derivatives from time $0$ given by the equations); in particular $Q, M, E \ge 0$.

Source: as defined on the repository page
[Equilibria of the stem cell–growth factor delay model of hematopoiesis](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/cell-and-tissue-dynamics/cell-populations-physiology-and-mechanics/growth-factor-feedback-in-hematopoiesis/equilibria-of-the-stem-cell-growth-factor-delay-model.md),
which credits [M. Adimy, F. Crauste and S. Ruan, *Modelling hematopoiesis mediated by growth
factors with applications to periodic hematological diseases* (Section 2 (Propositions 2.1 and
2.2) and Section 3 (Proposition 3.1))][adimy2009modelling] (not read; unverified). -/
def IsSteadyState (Q M E : ℝ) : Prop :=
  P.IsSolution (fun _ ↦ Q) (fun _ ↦ M) (fun _ ↦ E)

/-- **Re-entry rate at the trivial steady state.** For parameters of the stem cell–growth factor
delay model with feedback $f$, degradation rate $k$ and re-entry rate $\beta$, the number
$\beta_0 = \beta(0, f(0)/k)$, the rate at which quiescent cells re-enter the cell cycle when there
are no stem cells and the growth factor is saturated. Reading a quotient with zero denominator as
$0$ is introduced here.

Source: as defined on the repository page
[Equilibria of the stem cell–growth factor delay model of hematopoiesis](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/cell-and-tissue-dynamics/cell-populations-physiology-and-mechanics/growth-factor-feedback-in-hematopoiesis/equilibria-of-the-stem-cell-growth-factor-delay-model.md),
which credits [M. Adimy, F. Crauste and S. Ruan, *Modelling hematopoiesis mediated by growth
factors with applications to periodic hematological diseases* (Section 2 (Propositions 2.1 and
2.2) and Section 3 (Proposition 3.1))][adimy2009modelling] (not read; unverified). -/
noncomputable def beta0 : ℝ := P.reentry 0 (P.feedback 0 / P.degradation)

-- Unfolds the unexposed definition, for the tests.
theorem beta0_eq : P.beta0 = P.reentry 0 (P.feedback 0 / P.degradation) := by
  rw [beta0]

/-- **Maximal cell-cycle duration.** For parameters of the stem cell–growth factor delay model
with death rate $\delta$, apoptosis rate $\gamma$, differentiation flux $g$ and re-entry rate
$\beta_0 = \beta(0, f(0)/k)$ at the trivial steady state, the duration

$$\tau_{\max} = \frac1\gamma \ln \frac{2\beta_0}{\delta + g'(0) + \beta_0},$$

where $g'(0)$ is the right derivative of $g$ at $0$. Reading a quotient with zero denominator as
$0$, and the logarithm of a nonpositive number as the logarithm of its absolute value (with
$\ln 0 = 0$), is introduced here. In particular $\tau_{\max} = 0$ when $\gamma = 0$, where the page
writes $\tau_{\max} = +\infty$.

Source: as defined on the repository page
[Equilibria of the stem cell–growth factor delay model of hematopoiesis](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/cell-and-tissue-dynamics/cell-populations-physiology-and-mechanics/growth-factor-feedback-in-hematopoiesis/equilibria-of-the-stem-cell-growth-factor-delay-model.md),
which credits [M. Adimy, F. Crauste and S. Ruan, *Modelling hematopoiesis mediated by growth
factors with applications to periodic hematological diseases* (Section 2 (Propositions 2.1 and
2.2) and Section 3 (Proposition 3.1))][adimy2009modelling] (not read; unverified). -/
noncomputable def tauMax : ℝ :=
  1 / P.apoptosis * Real.log (2 * P.beta0 /
    (P.death + derivWithin P.differentiation (Ici 0) 0 + P.beta0))

variable {P}

-- A triple is a steady state exactly when it is nonnegative and solves the steady-state equations.
theorem isSteadyState_iff {Q M E : ℝ} : P.IsSteadyState Q M E ↔
    0 ≤ Q ∧ 0 ≤ M ∧ 0 ≤ E ∧
      (2 * Real.exp (-(P.apoptosis * P.delay)) - 1) * P.reentry Q E * Q - P.death * Q =
        P.differentiation Q ∧
      P.clearance * M = P.differentiation Q ∧ P.degradation * E = P.feedback M := by
  constructor
  · rintro ⟨-, -, -, hnn, hd⟩
    obtain ⟨hQ, hM, hE⟩ := hnn (max 0 (-P.delay)) (le_max_right _ _)
    obtain ⟨h1, h2, h3⟩ := hd 0 le_rfl
    have e1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 (hasDerivWithinAt_const _ _ Q)
    have e2 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h2 (hasDerivWithinAt_const _ _ M)
    have e3 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h3 (hasDerivWithinAt_const _ _ E)
    refine ⟨hQ, hM, hE, by linarith, by linarith, by linarith⟩
  · rintro ⟨hQ, hM, hE, e1, e2, e3⟩
    refine ⟨continuousOn_const, continuousOn_const, continuousOn_const,
      fun _ _ ↦ ⟨hQ, hM, hE⟩, fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
    · convert hasDerivWithinAt_const t (Ici t) Q using 1
      linarith
    · convert hasDerivWithinAt_const t (Ici t) M using 1
      linarith
    · convert hasDerivWithinAt_const t (Ici t) E using 1
      linarith

namespace Admissible

variable (hP : P.Admissible)
include hP

-- The differentiation flux is nonnegative on the nonnegative values.
theorem differentiation_nonneg {Q : ℝ} (hQ : 0 ≤ Q) : 0 ≤ P.differentiation Q := by
  rcases hQ.eq_or_lt with rfl | hQ
  · rw [hP.differentiation_zero]
  · exact (hP.differentiation_pos Q hQ).le

-- The differentiation flux is nondecreasing on the nonnegative values.
theorem differentiation_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    P.differentiation a ≤ P.differentiation b := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [hP.differentiation_zero]
    exact hP.differentiation_nonneg hab
  · have hb : 0 < b := ha.trans_le hab
    have h := hP.monotoneOn_differentiation_div ha hb hab
    have hga := (hP.differentiation_pos a ha).le
    calc P.differentiation a = a * (P.differentiation a / a) := by field_simp
      _ ≤ b * (P.differentiation b / b) := mul_le_mul hab h (div_nonneg hga ha.le) hb.le
      _ = P.differentiation b := by field_simp

-- The re-entry rate is nonnegative on the nonnegative quadrant.
theorem reentry_nonneg {Q E : ℝ} (hQ : 0 ≤ Q) (hE : 0 ≤ E) : 0 ≤ P.reentry Q E := by
  have h := hP.monotoneOn_reentry Q hQ (le_refl (0 : ℝ) : (0 : ℝ) ∈ Ici 0) hE hE
  rwa [hP.reentry_zero Q hQ] at h

-- The growth factor level of a steady state with `Q ≥ 0` stem cells is nonnegative.
theorem growthFactor_nonneg {Q : ℝ} (hQ : 0 ≤ Q) :
    0 ≤ P.feedback (P.differentiation Q / P.clearance) / P.degradation :=
  div_nonneg (hP.feedback_pos _ (div_nonneg (hP.differentiation_nonneg hQ)
    hP.clearance_pos.le)).le hP.degradation_pos.le

-- The re-entry rate along the steady-state growth factor level is strictly decreasing.
theorem strictAntiOn_reduced : StrictAntiOn (fun Q ↦ P.reentry Q
    (P.feedback (P.differentiation Q / P.clearance) / P.degradation)) (Ici 0) := by
  intro a ha b hb hab
  have hga := hP.differentiation_nonneg (Q := a) ha
  have hgb := hP.differentiation_nonneg (Q := b) hb
  have hEa := hP.growthFactor_nonneg (Q := a) ha
  have hEb := hP.growthFactor_nonneg (Q := b) hb
  have hfab : P.feedback (P.differentiation b / P.clearance) ≤
      P.feedback (P.differentiation a / P.clearance) :=
    hP.antitoneOn_feedback (div_nonneg hga hP.clearance_pos.le)
      (div_nonneg hgb hP.clearance_pos.le)
      (div_le_div_of_nonneg_right (hP.differentiation_mono ha hab.le) hP.clearance_pos.le)
  have hE := div_le_div_of_nonneg_right hfab hP.degradation_pos.le
  have hEa' : 0 < P.feedback (P.differentiation a / P.clearance) / P.degradation :=
    div_pos (hP.feedback_pos _ (div_nonneg hga hP.clearance_pos.le)) hP.degradation_pos
  calc P.reentry b (P.feedback (P.differentiation b / P.clearance) / P.degradation)
      ≤ P.reentry b (P.feedback (P.differentiation a / P.clearance) / P.degradation) :=
        hP.monotoneOn_reentry b hb hEb hEa hE
    _ < P.reentry a (P.feedback (P.differentiation a / P.clearance) / P.degradation) :=
        hP.strictAntiOn_reentry _ hEa' ha hb hab

-- The re-entry rate along the steady-state growth factor level is continuous.
theorem continuousOn_reduced : ContinuousOn (fun Q ↦ P.reentry Q
    (P.feedback (P.differentiation Q / P.clearance) / P.degradation)) (Ici 0) := by
  have hg : ContinuousOn P.differentiation (Ici 0) := hP.contDiffOn_differentiation.continuousOn
  have hf : ContinuousOn P.feedback (Ici 0) := hP.contDiffOn_feedback.continuousOn
  have hβ : ContinuousOn (Function.uncurry P.reentry) (Ici 0 ×ˢ Ici 0) :=
    hP.contDiffOn_reentry.continuousOn
  have hinner : ContinuousOn
      (fun Q ↦ P.feedback (P.differentiation Q / P.clearance) / P.degradation) (Ici 0) :=
    (hf.comp (hg.div_const _) fun Q hQ ↦
      div_nonneg (hP.differentiation_nonneg hQ) hP.clearance_pos.le).div_const _
  exact hβ.comp (continuousOn_id.prodMk hinner) fun Q hQ ↦ ⟨hQ, hP.growthFactor_nonneg hQ⟩

-- The ratio `g(Q)/Q` tends to the right derivative `g'(0)` as `Q → 0⁺`.
theorem tendsto_differentiation_div : Tendsto (fun Q ↦ P.differentiation Q / Q) (𝓝[>] 0)
    (𝓝 (derivWithin P.differentiation (Ici 0) 0)) := by
  have hd : DifferentiableWithinAt ℝ P.differentiation (Ici 0) 0 :=
    hP.contDiffOn_differentiation.differentiableOn one_ne_zero 0 (le_refl (0 : ℝ))
  have h := hasDerivWithinAt_iff_tendsto_slope.1 hd.hasDerivWithinAt
  rw [show Ici (0 : ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, eq_comm]] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Q _
  rw [slope_def_field, hP.differentiation_zero, sub_zero, sub_zero]

-- The right derivative `g'(0)` bounds `g(Q)/Q` from below.
theorem derivWithin_le_div {Q : ℝ} (hQ : 0 < Q) :
    derivWithin P.differentiation (Ici 0) 0 ≤ P.differentiation Q / Q := by
  refine le_of_tendsto hP.tendsto_differentiation_div ?_
  filter_upwards [Ioo_mem_nhdsGT hQ] with q hq
  exact hP.monotoneOn_differentiation_div hq.1 hQ hq.2.le

-- The right derivative `g'(0)` is nonnegative.
theorem derivWithin_nonneg : 0 ≤ derivWithin P.differentiation (Ici 0) 0 := by
  refine ge_of_tendsto hP.tendsto_differentiation_div ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact div_nonneg (hP.differentiation_nonneg (le_of_lt hq)) (le_of_lt hq)

-- The re-entry rate at the trivial steady state is the value of the reduced rate at `0`.
theorem reduced_zero : P.reentry 0
    (P.feedback (P.differentiation 0 / P.clearance) / P.degradation) = P.beta0 := by
  rw [hP.differentiation_zero, zero_div, beta0]

-- A triple with `Q > 0` is a steady state exactly when `M` and `E` are slaved to `Q` and `Q`
-- solves the reduced equation.
theorem isSteadyState_iff_of_pos {Q M E : ℝ} (hQ : 0 < Q) : P.IsSteadyState Q M E ↔
    M = P.differentiation Q / P.clearance ∧ E = P.feedback M / P.degradation ∧
      (2 * Real.exp (-(P.apoptosis * P.delay)) - 1) *
          P.reentry Q (P.feedback (P.differentiation Q / P.clearance) / P.degradation) =
        P.death + P.differentiation Q / Q := by
  have hμ := hP.clearance_pos
  have hk := hP.degradation_pos
  rw [isSteadyState_iff]
  constructor
  · rintro ⟨-, -, -, e1, e2, e3⟩
    have hM : M = P.differentiation Q / P.clearance := by field_simp; linarith
    have hE : E = P.feedback M / P.degradation := by field_simp; linarith
    refine ⟨hM, hE, ?_⟩
    rw [← hM, ← hE]
    field_simp
    linarith
  · rintro ⟨hM, hE, e⟩
    have hM0 : 0 ≤ M := hM ▸ div_nonneg (hP.differentiation_nonneg hQ.le) hμ.le
    refine ⟨hQ.le, hM0, hE ▸ div_nonneg (hP.feedback_pos M hM0).le hk.le, ?_, ?_, ?_⟩
    · rw [hE, hM]
      have := congrArg (· * Q) e
      field_simp at this ⊢
      linarith
    · rw [hM]
      field_simp
    · rw [hE]
      field_simp

-- A steady state without stem cells has no mature cells and a saturated growth factor.
theorem isSteadyState_zero_iff {M E : ℝ} :
    P.IsSteadyState 0 M E ↔ M = 0 ∧ E = P.feedback 0 / P.degradation := by
  have hμ := hP.clearance_pos
  have hk := hP.degradation_pos
  rw [isSteadyState_iff, hP.differentiation_zero]
  constructor
  · rintro ⟨-, -, -, -, e2, e3⟩
    have hM : M = 0 := by
      rcases mul_eq_zero.1 e2 with h | h
      · exact absurd h hμ.ne'
      · exact h
    refine ⟨hM, ?_⟩
    rw [hM] at e3
    field_simp
    linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨le_rfl, le_rfl, div_nonneg (hP.feedback_pos 0 le_rfl).le hk.le, by ring, by ring, ?_⟩
    field_simp

end Admissible

/-- **The trivial steady state.** For admissible parameters of the stem cell–growth factor delay
model, with death rate $\delta \ge 0$, clearance rate $\mu > 0$, degradation rate $k > 0$,
apoptosis rate $\gamma \ge 0$, cycle duration $\tau \ge 0$, differentiation flux $g$, feedback
$f$ and re-entry rate $\beta$ as in the admissibility conditions, the triple $(0, 0, f(0)/k)$, with
no stem cells, no mature cells and a saturated growth factor, is a steady state.

Source: as stated on the repository page
[Equilibria of the stem cell–growth factor delay model of hematopoiesis](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/cell-and-tissue-dynamics/cell-populations-physiology-and-mechanics/growth-factor-feedback-in-hematopoiesis/equilibria-of-the-stem-cell-growth-factor-delay-model.md),
which credits [M. Adimy, F. Crauste and S. Ruan, *Modelling hematopoiesis mediated by growth
factors with applications to periodic hematological diseases* (Section 2 (Propositions 2.1 and
2.2) and Section 3 (Proposition 3.1))][adimy2009modelling] (not read; unverified). -/
theorem isSteadyState_trivial (hP : P.Admissible) :
    P.IsSteadyState 0 0 (P.feedback 0 / P.degradation) := by
  have hk := hP.degradation_pos
  rw [isSteadyState_iff, hP.differentiation_zero]
  refine ⟨le_rfl, le_rfl, div_nonneg (hP.feedback_pos 0 le_rfl).le hk.le, by ring, by ring, ?_⟩
  field_simp

/-- **Existence of a positive steady state.** For admissible parameters of the stem cell–growth
factor delay model, with death rate $\delta \ge 0$, clearance rate $\mu > 0$, degradation rate
$k > 0$, apoptosis rate $\gamma \ge 0$, cycle duration $\tau \ge 0$, differentiation flux $g$,
feedback $f$ and re-entry rate $\beta$ as in the admissibility conditions, write $g'(0)$ for the
right derivative of $g$ at $0$ and $\beta_0 = \beta(0, f(0)/k)$. Then there is a steady state
$(Q^*, M^*, E^*)$ with $Q^* > 0$ if and only if
$\delta + g'(0) < (2e^{-\gamma\tau} - 1)\beta_0$.

Source: as stated on the repository page
[Equilibria of the stem cell–growth factor delay model of hematopoiesis](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/cell-and-tissue-dynamics/cell-populations-physiology-and-mechanics/growth-factor-feedback-in-hematopoiesis/equilibria-of-the-stem-cell-growth-factor-delay-model.md),
which credits [M. Adimy, F. Crauste and S. Ruan, *Modelling hematopoiesis mediated by growth
factors with applications to periodic hematological diseases* (Section 2 (Propositions 2.1 and
2.2) and Section 3 (Proposition 3.1))][adimy2009modelling] (not read; unverified). -/
theorem exists_pos_isSteadyState_iff (hP : P.Admissible) :
    (∃ Q M E, 0 < Q ∧ P.IsSteadyState Q M E) ↔
      P.death + derivWithin P.differentiation (Ici 0) 0 <
        (2 * Real.exp (-(P.apoptosis * P.delay)) - 1) * P.beta0 := by
  have hR0 := hP.reduced_zero
  have hRanti := hP.strictAntiOn_reduced
  have hδ := hP.death_nonneg
  constructor
  · rintro ⟨Q, M, E, hQ, hs⟩
    obtain ⟨-, -, e⟩ := (hP.isSteadyState_iff_of_pos hQ).1 hs
    have hgQ : 0 < P.differentiation Q / Q := div_pos (hP.differentiation_pos Q hQ) hQ
    have hRQ := hP.reentry_nonneg hQ.le (hP.growthFactor_nonneg hQ.le)
    have hc : 0 < 2 * Real.exp (-(P.apoptosis * P.delay)) - 1 := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hRQ
      linarith
    have hlt := hRanti (le_refl (0 : ℝ)) hQ.le hQ
    simp only [hR0] at hlt
    have := hP.derivWithin_le_div hQ
    nlinarith
  · intro hlt
    have hg0 := hP.derivWithin_nonneg
    have hβ0 : 0 ≤ P.beta0 := hR0 ▸ hP.reentry_nonneg le_rfl (hP.growthFactor_nonneg le_rfl)
    have hc : 0 < 2 * Real.exp (-(P.apoptosis * P.delay)) - 1 := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hβ0
      linarith
    set c := 2 * Real.exp (-(P.apoptosis * P.delay)) - 1 with hc_def
    -- The reduced equation `c β̃(Q) = δ + g(Q)/Q` has a root in `(0, ∞)`.
    let F : ℝ → ℝ := fun Q ↦ c * P.reentry Q
      (P.feedback (P.differentiation Q / P.clearance) / P.degradation) - P.death -
        P.differentiation Q / Q
    have hF0 : Tendsto F (𝓝[>] 0) (𝓝 (c * P.beta0 - P.death -
        derivWithin P.differentiation (Ici 0) 0)) := by
      have hRc := (hP.continuousOn_reduced 0 (le_refl (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
      rw [hR0] at hRc
      exact ((hRc.const_mul c).sub_const _).sub hP.tendsto_differentiation_div
    obtain ⟨a, ha0, hFa⟩ : ∃ a, 0 < a ∧ 0 < F a :=
      ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi 0).and
        (hF0.eventually (lt_mem_nhds (by linarith)))).exists
    obtain ⟨b, hab, hFb⟩ : ∃ b, a < b ∧ F b < 0 := by
      have hg1 : 0 < P.differentiation 1 := hP.differentiation_pos 1 one_pos
      have hlim := hP.tendsto_reentry.const_mul c
      rw [mul_zero] at hlim
      obtain ⟨b, hb, hbig⟩ := ((hlim.eventually (gt_mem_nhds hg1)).and
        (eventually_gt_atTop (max a 1))).exists
      have hb1 : 1 ≤ b := ((le_max_right a 1).trans_lt hbig).le
      have hmono := hP.monotoneOn_differentiation_div (one_pos : (0 : ℝ) < 1)
        (zero_lt_one.trans_le hb1) hb1
      simp only [div_one] at hmono
      refine ⟨b, (le_max_left a 1).trans_lt hbig, ?_⟩
      change c * _ - P.death - P.differentiation b / b < 0
      linarith
    have hFc : ContinuousOn F (Icc a b) := by
      have hsub : Icc a b ⊆ Ici 0 := fun x hx ↦ (ha0.le.trans hx.1 : (0 : ℝ) ≤ x)
      have hRc := hP.continuousOn_reduced.mono hsub
      have hgc := hP.contDiffOn_differentiation.continuousOn.mono hsub
      exact ((continuousOn_const.mul hRc).sub continuousOn_const).sub
        (hgc.div continuousOn_id fun x hx ↦ (ha0.trans_le hx.1).ne')
    obtain ⟨Q, hQ, hFQ⟩ := intermediate_value_Ioo' hab.le hFc ⟨hFb, hFa⟩
    have hQ0 : 0 < Q := ha0.trans hQ.1
    refine ⟨Q, _, _, hQ0, (hP.isSteadyState_iff_of_pos hQ0).2 ⟨rfl, rfl, ?_⟩⟩
    change c * _ - P.death - P.differentiation Q / Q = 0 at hFQ
    linarith

/-- **Only the trivial steady state.** For admissible parameters of the stem cell–growth factor
delay model, with death rate $\delta \ge 0$, clearance rate $\mu > 0$, degradation rate $k > 0$,
apoptosis rate $\gamma \ge 0$, cycle duration $\tau \ge 0$, differentiation flux $g$, feedback
$f$ and re-entry rate $\beta$ as in the admissibility conditions, write $g'(0)$ for the right
derivative of $g$ at $0$ and $\beta_0 = \beta(0, f(0)/k)$. If
$\delta + g'(0) \ge (2e^{-\gamma\tau} - 1)\beta_0$, in particular if
$\delta + g'(0) > (2e^{-\gamma\tau} - 1)\beta_0$, then the only steady state is the trivial one
$(0, 0, f(0)/k)$: the stem cells go extinct and the growth factor is saturated. Including the
equality case is derived here.

Source: as stated on the repository page
[Equilibria of the stem cell–growth factor delay model of hematopoiesis](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/cell-and-tissue-dynamics/cell-populations-physiology-and-mechanics/growth-factor-feedback-in-hematopoiesis/equilibria-of-the-stem-cell-growth-factor-delay-model.md),
which credits [M. Adimy, F. Crauste and S. Ruan, *Modelling hematopoiesis mediated by growth
factors with applications to periodic hematological diseases* (Section 2 (Propositions 2.1 and
2.2) and Section 3 (Proposition 3.1))][adimy2009modelling] (not read; unverified). -/
theorem isSteadyState_iff_of_le (hP : P.Admissible)
    (hle : (2 * Real.exp (-(P.apoptosis * P.delay)) - 1) * P.beta0 ≤
      P.death + derivWithin P.differentiation (Ici 0) 0) {Q M E : ℝ} :
    P.IsSteadyState Q M E ↔ Q = 0 ∧ M = 0 ∧ E = P.feedback 0 / P.degradation := by
  constructor
  · intro hs
    have hQ0 : Q = 0 := by
      rcases (isSteadyState_iff.1 hs).1.eq_or_lt with h | h
      · exact h.symm
      · exact absurd ((exists_pos_isSteadyState_iff hP).1 ⟨Q, M, E, h, hs⟩) (not_lt.2 hle)
    subst hQ0
    exact ⟨rfl, (hP.isSteadyState_zero_iff.1 hs)⟩
  · rintro ⟨rfl, hM, hE⟩
    exact hP.isSteadyState_zero_iff.2 ⟨hM, hE⟩

/-- **The unique positive steady state.** For admissible parameters of the stem cell–growth
factor delay model, with death rate $\delta \ge 0$, clearance rate $\mu > 0$, degradation rate
$k > 0$, apoptosis rate $\gamma \ge 0$, cycle duration $\tau \ge 0$, differentiation flux $g$,
feedback $f$ and re-entry rate $\beta$ as in the admissibility conditions, write $g'(0)$ for the
right derivative of $g$ at $0$ and $\beta_0 = \beta(0, f(0)/k)$. If
$\delta + g'(0) < (2e^{-\gamma\tau} - 1)\beta_0$, then the equation

$$\left(2e^{-\gamma\tau} - 1\right)\beta\!\left(Q, \tfrac1k f\!\left(\tfrac1\mu g(Q)\right)\right)
= \delta + \frac{g(Q)}{Q}$$

has exactly one positive root $Q^*$, and there are exactly two steady states: the trivial one
$(0, 0, f(0)/k)$ and the positive one $(Q^*, M^*, E^*)$ with $M^* = g(Q^*)/\mu$ and
$E^* = f(M^*)/k$.

Source: as stated on the repository page
[Equilibria of the stem cell–growth factor delay model of hematopoiesis](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/cell-and-tissue-dynamics/cell-populations-physiology-and-mechanics/growth-factor-feedback-in-hematopoiesis/equilibria-of-the-stem-cell-growth-factor-delay-model.md),
which credits [M. Adimy, F. Crauste and S. Ruan, *Modelling hematopoiesis mediated by growth
factors with applications to periodic hematological diseases* (Section 2 (Propositions 2.1 and
2.2) and Section 3 (Proposition 3.1))][adimy2009modelling] (not read; unverified). -/
theorem existsUnique_pos_isSteadyState (hP : P.Admissible)
    (hlt : P.death + derivWithin P.differentiation (Ici 0) 0 <
      (2 * Real.exp (-(P.apoptosis * P.delay)) - 1) * P.beta0) :
    ∃ Qs, 0 < Qs ∧
      (2 * Real.exp (-(P.apoptosis * P.delay)) - 1) *
          P.reentry Qs (P.feedback (P.differentiation Qs / P.clearance) / P.degradation) =
        P.death + P.differentiation Qs / Qs ∧
      (∀ Q, 0 < Q → (2 * Real.exp (-(P.apoptosis * P.delay)) - 1) *
          P.reentry Q (P.feedback (P.differentiation Q / P.clearance) / P.degradation) =
        P.death + P.differentiation Q / Q → Q = Qs) ∧
      ∀ Q M E, P.IsSteadyState Q M E ↔
        (Q = 0 ∧ M = 0 ∧ E = P.feedback 0 / P.degradation) ∨
        (Q = Qs ∧ M = P.differentiation Qs / P.clearance ∧
          E = P.feedback (P.differentiation Qs / P.clearance) / P.degradation) := by
  have hR0 := hP.reduced_zero
  have hβ0 : 0 ≤ P.beta0 := hR0 ▸ hP.reentry_nonneg le_rfl (hP.growthFactor_nonneg le_rfl)
  have hc : 0 < 2 * Real.exp (-(P.apoptosis * P.delay)) - 1 := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hβ0
    linarith [hP.death_nonneg, hP.derivWithin_nonneg]
  obtain ⟨Qs, M, E, hQs, hs⟩ := (exists_pos_isSteadyState_iff hP).2 hlt
  obtain ⟨-, -, hroot⟩ := (hP.isSteadyState_iff_of_pos hQs).1 hs
  -- Two positive roots coincide: the left side strictly decreases and the right side does not.
  have huniq : ∀ Q, 0 < Q → (2 * Real.exp (-(P.apoptosis * P.delay)) - 1) *
      P.reentry Q (P.feedback (P.differentiation Q / P.clearance) / P.degradation) =
        P.death + P.differentiation Q / Q → Q = Qs := by
    intro Q hQ hQroot
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hP.strictAntiOn_reduced hQ.le hQs.le h
      have h2 := hP.monotoneOn_differentiation_div hQ hQs h.le
      simp only at h1 h2
      nlinarith
    · have h1 := hP.strictAntiOn_reduced hQs.le hQ.le h
      have h2 := hP.monotoneOn_differentiation_div hQs hQ h.le
      simp only at h1 h2
      nlinarith
  refine ⟨Qs, hQs, hroot, huniq, fun Q M E ↦ ⟨fun hss ↦ ?_, ?_⟩⟩
  · rcases (isSteadyState_iff.1 hss).1.eq_or_lt with h | h
    · subst h
      exact Or.inl ⟨rfl, hP.isSteadyState_zero_iff.1 hss⟩
    · obtain ⟨hM, hE, hQroot⟩ := (hP.isSteadyState_iff_of_pos h).1 hss
      have hQ := huniq Q h hQroot
      subst hQ
      exact Or.inr ⟨rfl, hM, hE.trans (by rw [hM])⟩
  · rintro (⟨rfl, hM, hE⟩ | ⟨rfl, hM, hE⟩)
    · exact hP.isSteadyState_zero_iff.2 ⟨hM, hE⟩
    · exact (hP.isSteadyState_iff_of_pos hQs).2 ⟨hM, hE.trans (by rw [hM]), hroot⟩

/-- **Existence of a positive steady state in terms of the cycle duration.** For admissible
parameters of the stem cell–growth factor delay model, with death rate $\delta \ge 0$, clearance
rate $\mu > 0$, degradation rate $k > 0$, apoptosis rate $\gamma > 0$, cycle duration
$\tau \ge 0$, differentiation flux $g$, feedback $f$ and re-entry rate $\beta$ as in the
admissibility conditions, write $g'(0)$ for the right derivative of $g$ at $0$ and
$\beta_0 = \beta(0, f(0)/k)$. Then there is a steady state $(Q^*, M^*, E^*)$ with $Q^* > 0$ if
and only if $\delta + g'(0) < \beta_0$ and $\tau < \tau_{\max}$, where
$\tau_{\max} = \frac1\gamma \ln \frac{2\beta_0}{\delta + g'(0) + \beta_0}$; and then
$\tau < \ln 2 / \gamma$.

Source: as stated on the repository page
[Equilibria of the stem cell–growth factor delay model of hematopoiesis](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/cell-and-tissue-dynamics/cell-populations-physiology-and-mechanics/growth-factor-feedback-in-hematopoiesis/equilibria-of-the-stem-cell-growth-factor-delay-model.md),
which credits [M. Adimy, F. Crauste and S. Ruan, *Modelling hematopoiesis mediated by growth
factors with applications to periodic hematological diseases* (Section 2 (Propositions 2.1 and
2.2) and Section 3 (Proposition 3.1))][adimy2009modelling] (not read; unverified). -/
theorem exists_pos_isSteadyState_iff_lt_tauMax (hP : P.Admissible) (hγ : 0 < P.apoptosis) :
    ((∃ Q M E, 0 < Q ∧ P.IsSteadyState Q M E) ↔
      P.death + derivWithin P.differentiation (Ici 0) 0 < P.beta0 ∧ P.delay < P.tauMax) ∧
    ((∃ Q M E, 0 < Q ∧ P.IsSteadyState Q M E) → P.delay < Real.log 2 / P.apoptosis) := by
  have hlog : P.death + derivWithin P.differentiation (Ici 0) 0 <
        (2 * Real.exp (-(P.apoptosis * P.delay)) - 1) * P.beta0 ↔
      P.death + derivWithin P.differentiation (Ici 0) 0 < P.beta0 ∧
        P.apoptosis * P.delay < Real.log (2 * P.beta0 /
          (P.death + derivWithin P.differentiation (Ici 0) 0 + P.beta0)) := by
    set s := P.death + derivWithin P.differentiation (Ici 0) 0 with hs_def
    have hs : 0 ≤ s := add_nonneg hP.death_nonneg hP.derivWithin_nonneg
    have hβ0 : 0 ≤ P.beta0 :=
      hP.reduced_zero ▸ hP.reentry_nonneg le_rfl (hP.growthFactor_nonneg le_rfl)
    have hx : 0 ≤ P.apoptosis * P.delay := mul_nonneg hγ.le hP.delay_nonneg
    have he1 : Real.exp (-(P.apoptosis * P.delay)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hepos := Real.exp_pos (-(P.apoptosis * P.delay))
    constructor
    · intro h
      have hsβ : s < P.beta0 := by nlinarith
      have hβpos : 0 < P.beta0 := hs.trans_lt hsβ
      refine ⟨hsβ, ?_⟩
      rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by linarith)]
      have hprod : Real.exp (P.apoptosis * P.delay) * Real.exp (-(P.apoptosis * P.delay)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (P.apoptosis * P.delay)]
    · rintro ⟨hsβ, hlog⟩
      have hβpos : 0 < P.beta0 := hs.trans_lt hsβ
      rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by linarith)] at hlog
      have hprod : Real.exp (P.apoptosis * P.delay) * Real.exp (-(P.apoptosis * P.delay)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (P.apoptosis * P.delay)]
  have hmax : P.delay < P.tauMax ↔ P.apoptosis * P.delay < Real.log (2 * P.beta0 /
      (P.death + derivWithin P.differentiation (Ici 0) 0 + P.beta0)) := by
    rw [tauMax, one_div, ← div_eq_inv_mul, lt_div_iff₀ hγ, mul_comm]
  have hiff : (∃ Q M E, 0 < Q ∧ P.IsSteadyState Q M E) ↔
      P.death + derivWithin P.differentiation (Ici 0) 0 < P.beta0 ∧ P.delay < P.tauMax := by
    rw [exists_pos_isSteadyState_iff hP, hlog, hmax]
  refine ⟨hiff, fun h ↦ ?_⟩
  obtain ⟨hsβ, hτ⟩ := hiff.1 h
  have hs : 0 ≤ P.death + derivWithin P.differentiation (Ici 0) 0 :=
    add_nonneg hP.death_nonneg hP.derivWithin_nonneg
  have hβpos : 0 < P.beta0 := hs.trans_lt hsβ
  have hle : Real.log (2 * P.beta0 / (P.death + derivWithin P.differentiation (Ici 0) 0 +
      P.beta0)) ≤ Real.log 2 := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [lt_div_iff₀ hγ, mul_comm]
  exact (hmax.1 hτ).trans_le hle

/-- **Existence of a positive steady state without apoptosis.** For admissible parameters of the
stem cell–growth factor delay model, with death rate $\delta \ge 0$, clearance rate $\mu > 0$,
degradation rate $k > 0$, apoptosis rate $\gamma = 0$, cycle duration $\tau \ge 0$,
differentiation flux $g$, feedback $f$ and re-entry rate $\beta$ as in the admissibility
conditions, write $g'(0)$ for the right derivative of $g$ at $0$ and $\beta_0 = \beta(0, f(0)/k)$.
Then there is a steady state $(Q^*, M^*, E^*)$ with $Q^* > 0$ if and only if
$\delta + g'(0) < \beta_0$, whatever the cycle duration $\tau$.

Source: as stated on the repository page
[Equilibria of the stem cell–growth factor delay model of hematopoiesis](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/cell-and-tissue-dynamics/cell-populations-physiology-and-mechanics/growth-factor-feedback-in-hematopoiesis/equilibria-of-the-stem-cell-growth-factor-delay-model.md),
which credits [M. Adimy, F. Crauste and S. Ruan, *Modelling hematopoiesis mediated by growth
factors with applications to periodic hematological diseases* (Section 2 (Propositions 2.1 and
2.2) and Section 3 (Proposition 3.1))][adimy2009modelling] (not read; unverified). -/
theorem exists_pos_isSteadyState_iff_of_apoptosis_eq_zero (hP : P.Admissible)
    (hγ : P.apoptosis = 0) :
    (∃ Q M E, 0 < Q ∧ P.IsSteadyState Q M E) ↔
      P.death + derivWithin P.differentiation (Ici 0) 0 < P.beta0 := by
  rw [exists_pos_isSteadyState_iff hP, hγ, zero_mul, neg_zero, Real.exp_zero]
  norm_num

end Params

end Domains.Biology.Dynamics.GrowthFactorStemCell
