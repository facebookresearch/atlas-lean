/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.EarthScience.PlanckRadiativeFeedbackParameter
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Linear climate feedback decomposition

We use the scalar conventions of the ATLAS article *Linear climate feedback decomposition
and feedback gain* (budget, partial derivative and gain displays). The forcing and gain
conventions are those of the article, not a reconstruction of a climate simulation.

## References

* [B. J. Soden and I. M. Held, *An Assessment of Climate Feedbacks in Coupled
  Ocean–Atmosphere Models* (§2, pp. 3355–3356)][sodenHeld2006feedbacks].
-/

@[expose] public noncomputable section

namespace EarthScience

/-- Reference data for the linear feedback model. At positive surface temperature `T`,
`state` gives four paths differentiable there: specific humidity, tropospheric lapse rate,
surface albedo and cloud properties, in that order. The model imposes no relation between
specific humidity and saturation vapour pressure.
Net downward top-of-atmosphere flux `shortwave - outgoing` is jointly differentiable at the
reference point, and outgoing longwave flux is temperature-differentiable at fixed state.

Source: [B. J. Soden and I. M. Held, *An Assessment of Climate Feedbacks in Coupled
Ocean–Atmosphere Models* (§2, pp. 3355–3356)][sodenHeld2006feedbacks] for the choice of
feedback variables; the scalar paths here replace spatially resolved fields. -/
structure LinearClimateFeedback where
  /-- Reference global-mean surface temperature. -/
  T : ℝ
  /-- The reference temperature is positive on the absolute scale. -/
  positive : 0 < T
  /-- Specific humidity, lapse rate, albedo and clouds as functions of surface temperature. -/
  state : ℝ → Fin 4 → ℝ
  /-- Net downward shortwave flux at the top of the atmosphere for a temperature and state. -/
  shortwave : ℝ → (Fin 4 → ℝ) → ℝ
  /-- Outgoing longwave flux at the top of the atmosphere for a temperature and state. -/
  outgoing : ℝ → (Fin 4 → ℝ) → ℝ
  /-- Each state coordinate is differentiable at the reference temperature. -/
  stateDiff : ∀ i, DifferentiableAt ℝ (fun t => state t i) T
  /-- Net downward flux is jointly differentiable in temperature and state at the reference. -/
  netDiff : DifferentiableAt ℝ (fun p : ℝ × (Fin 4 → ℝ) =>
    shortwave p.1 p.2 - outgoing p.1 p.2) (T, state T)
  /-- With state fixed at its reference value, outgoing flux is differentiable at `T`. -/
  outgoingDiff : DifferentiableAt ℝ (fun t => outgoing t (state T)) T

namespace LinearClimateFeedback

variable (m : LinearClimateFeedback)

/-- The Planck term is the negative temperature derivative of outgoing longwave flux
with all four state coordinates fixed at their reference values. -/
def planck : ℝ :=
  (WantedExt.EarthScience.planck_radiative_feedback_parameter 4 m.shortwave m.outgoing
    m.T (m.state m.T) m.positive
    (m.netDiff.comp (f := fun t : ℝ => (t, m.state m.T)) m.T
      (differentiableAt_id.prodMk (differentiableAt_const (m.state m.T))))
    m.outgoingDiff).val

/-- Feedback of coordinate `i` (0 humidity, 1 lapse rate, 2 albedo, 3 clouds): vary only
that coordinate in the net downward flux at the reference temperature, and multiply its
partial derivative by the temperature derivative of the corresponding path.

Source: [B. J. Soden and I. M. Held, *An Assessment of Climate Feedbacks in Coupled
Ocean–Atmosphere Models* (§2, p. 3356, left column)][sodenHeld2006feedbacks] for the
chain-rule formula for a feedback contribution, used here with scalar variables. -/
def contribution (i : Fin 4) : ℝ :=
  let x := m.state m.T
  deriv (fun u => m.shortwave m.T (Function.update x i u) -
    m.outgoing m.T (Function.update x i u)) (x i) * deriv (fun t => m.state t i) m.T

/-- Sum of the humidity, lapse-rate, albedo and cloud contributions.

Source: [B. J. Soden and I. M. Held, *An Assessment of Climate Feedbacks in Coupled
Ocean–Atmosphere Models* (§2, p. 3356, left column)][sodenHeld2006feedbacks]. -/
def nonPlanck : ℝ :=
  m.contribution 0 + m.contribution 1 + m.contribution 2 + m.contribution 3

/-- The model defines total feedback as the Planck term plus the four other contributions.
It does not assert that this is the derivative of net flux along the state path.

Source: [B. J. Soden and I. M. Held, *An Assessment of Climate Feedbacks in Coupled
Ocean–Atmosphere Models* (§2, p. 3356, left column)][sodenHeld2006feedbacks] for the
additive split, with the ATLAS fixed-state longwave convention for the Planck term. -/
def total : ℝ := m.planck + m.nonPlanck

/-- Linearized change in net downward flux for a small effective forcing `ΔF` and surface
temperature increment `ΔT`, defined as `ΔF + total * ΔT`. This is a model definition,
not a finite-change identity for the underlying flux.

Source: ATLAS, *Linear climate feedback decomposition and feedback gain* (first display). -/
def budget (ΔF ΔT : ℝ) : ℝ := ΔF + m.total * ΔT

/-- Dimensionless gain: negate the combined non-Planck contribution and divide by the
Planck term. The nonzero argument excludes division by zero, although Lean's division is total.

Source: ATLAS, *Linear climate feedback decomposition and feedback gain* (third display). -/
def gain (_h : m.planck ≠ 0) : ℝ := -m.nonPlanck / m.planck

/-- For nonzero Planck feedback, gain is one minus the ratio of total to Planck feedback,
and total feedback is the Planck term times one minus gain (derived here). -/
theorem gain_identities (h : m.planck ≠ 0) :
    m.gain h = 1 - m.total / m.planck ∧ m.total = m.planck * (1 - m.gain h) := by
  unfold gain total
  constructor <;> field_simp <;> ring

/-- With negative Planck feedback, positive gain is equivalent to a net amplifying
(positive) non-Planck contribution, and negative gain to a net damping (negative) one
(derived here). -/
theorem gain_sign (h : m.planck < 0) :
    (0 < m.gain h.ne ↔ 0 < m.nonPlanck) ∧ (m.gain h.ne < 0 ↔ m.nonPlanck < 0) := by
  unfold gain
  rw [lt_div_iff_of_neg h, div_lt_iff_of_neg h]
  simp

end LinearClimateFeedback

end EarthScience
