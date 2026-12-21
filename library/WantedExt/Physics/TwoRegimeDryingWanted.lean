/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PhyslibExt.Engineering.Process.DryingMoistureTrajectory

/-! # Two-regime drying with an equilibrium floor -/

namespace WantedExt.Physics

/-- At fixed water activity, let equilibrium moisture `Xeq ≥ 0`, initial moisture
`X0 ≥ Xeq`, and dry-solid mass `ms`, area `A`, constant drying flux `Nc`, and falling-rate
coefficient `kd` all be positive. Write `c = A * Nc / ms` and use the existing
`moistureTrajectory`, which starts at `X0` and is continuous on its real-time extension.

If `Xeq < Xc < X0`, the positive switch time is `tc = ms * (X0 - Xc) / (A * Nc)`.
For nonnegative times through `tc`, moisture is `X0 - c * t`, with derivative `-c`
before the switch, and reaches `Xc` at `tc`. From `tc` onwards it is
`Xeq + (Xc - Xeq) * exp (-kd * (t - tc))`, with derivative `-kd * (X(t) - Xeq)`
after the switch, and stays strictly above `Xeq`. Its derivative is continuous at
`tc` if and only if `kd * (Xc - Xeq) = c`.

If `Xeq ≤ X0 ≤ Xc`, use only `Xeq + (X0 - Xeq) * exp (-kd * t)` for `t ≥ 0`;
the falling-rate law holds even at zero, the equilibrium floor is preserved, and
`X0 = Xeq` is constant. Thus `X0 = Xc` has no interior switch and requires no
matching with the unused constant-rate slope. This includes `Xeq = X0 = Xc`.
Starts below equilibrium are excluded.

Source: *AENG 252*, Lecture 05, section “Drying rate periods”, for the regimes and
critical and equilibrium moisture terminology, <http://eagri.org/eagri50/AENG252/lec14.html>.
The constant and linear falling-rate laws and their rate constants are stipulated
empirical models, not formulas derived from the lecture. -/
public theorem_wanted twoRegime_drying_equilibriumFloor {Xeq Xc X0 ms A Nc kd : ℝ}
    (heq : 0 ≤ Xeq) (h0 : Xeq ≤ X0)
    (hms : 0 < ms) (hA : 0 < A) (hNc : 0 < Nc) (hkd : 0 < kd) :
    let c := A * Nc / ms
    let tc := ms * (X0 - Xc) / (A * Nc)
    let X := Engineering.Process.Drying.moistureTrajectory Xeq Xc X0 c kd
    X 0 = X0 ∧ Continuous X ∧
      (Xeq < Xc → Xc < X0 →
        0 < tc ∧ X tc = Xc ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ tc → X t = X0 - c * t) ∧
        (∀ t : ℝ, 0 ≤ t → t < tc → HasDerivAt X (-c) t) ∧
        (∀ t : ℝ, tc ≤ t →
          X t = Xeq + (Xc - Xeq) * Real.exp (-kd * (t - tc))) ∧
        (∀ t : ℝ, tc < t → HasDerivAt X (-kd * (X t - Xeq)) t) ∧
        (∀ t : ℝ, 0 ≤ t → Xeq < X t) ∧
        (ContinuousAt (deriv X) tc ↔ kd * (Xc - Xeq) = c)) ∧
      (X0 ≤ Xc →
        (∀ t : ℝ, 0 ≤ t → X t = Xeq + (X0 - Xeq) * Real.exp (-kd * t)) ∧
        (∀ t : ℝ, 0 ≤ t → HasDerivAt X (-kd * (X t - Xeq)) t) ∧
        (∀ t : ℝ, 0 ≤ t → Xeq ≤ X t) ∧
        (X0 = Xeq → ∀ t : ℝ, 0 ≤ t → X t = Xeq))

end WantedExt.Physics
