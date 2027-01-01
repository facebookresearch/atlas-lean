/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.WeakDiscontinuity

/-!
# Tests for weak discontinuities of isentropic gas flow

* The front speed relative to the gas is the sound speed, in either direction.
-/

namespace MathlibExtTest.Physics.WeakDiscontinuity

open MathlibExt.Physics.WeakDiscontinuity
open Set

/-- Under the theorem's hypotheses the front's speed relative to the gas is `±c`. -/
example {U : Set (ℝ × ℝ)} (hU : IsOpen U) {J : Set ℝ} (hJ : IsOpen J) {b : ℝ → ℝ}
    (hb : ∀ t ∈ J, DifferentiableAt ℝ b t) (hbU : ∀ t ∈ J, (b t, t) ∈ U) {K γ : ℝ}
    (hK : 0 < K) (hγ : 1 < γ) {ρ u ρL ρR uL uR : ℝ × ℝ → ℝ} (hρpos : ∀ q ∈ U, 0 < ρ q)
    (hρc : ContinuousOn ρ U) (huc : ContinuousOn u U)
    (hρL : ContDiffOn ℝ 1 ρL U) (hρR : ContDiffOn ℝ 1 ρR U)
    (huL : ContDiffOn ℝ 1 uL U) (huR : ContDiffOn ℝ 1 uR U)
    (hρL_eq : EqOn ρ ρL {q ∈ U | q.2 ∈ J ∧ q.1 < b q.2})
    (hρR_eq : EqOn ρ ρR {q ∈ U | q.2 ∈ J ∧ b q.2 < q.1})
    (huL_eq : EqOn u uL {q ∈ U | q.2 ∈ J ∧ q.1 < b q.2})
    (huR_eq : EqOn u uR {q ∈ U | q.2 ∈ J ∧ b q.2 < q.1})
    (hmass : ∀ q ∈ U, q.2 ∈ J → q.1 ≠ b q.2 →
      fderiv ℝ ρ q (0, 1) + fderiv ℝ (fun q ↦ ρ q * u q) q (1, 0) = 0)
    (hmom : ∀ q ∈ U, q.2 ∈ J → q.1 ≠ b q.2 →
      ρ q * (fderiv ℝ u q (0, 1) + u q * fderiv ℝ u q (1, 0)) +
        fderiv ℝ (fun q ↦ K * ρ q ^ γ) q (1, 0) = 0)
    {t : ℝ} (ht : t ∈ J)
    (hjump : (fderiv ℝ ρL (b t, t) (1, 0), fderiv ℝ uL (b t, t) (1, 0)) ≠
      (fderiv ℝ ρR (b t, t) (1, 0), fderiv ℝ uR (b t, t) (1, 0))) :
    |deriv b t - u (b t, t)| = √(γ * (K * ρ (b t, t) ^ γ) / ρ (b t, t)) := by
  rcases weak_discontinuity_speed hU hJ hb hbU hK hγ hρpos hρc huc hρL hρR huL huR hρL_eq
    hρR_eq huL_eq huR_eq hmass hmom ht hjump with h | h
  · rw [h, sub_sub_cancel_left, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  · rw [h, add_sub_cancel_left, abs_of_nonneg (Real.sqrt_nonneg _)]

end MathlibExtTest.Physics.WeakDiscontinuity
