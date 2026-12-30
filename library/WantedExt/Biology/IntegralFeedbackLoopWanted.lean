/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.IntegralFeedback
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# State-space form of a two-state integral-feedback loop
-/

@[expose] public section

namespace WantedExt.Biology.IntegralFeedbackLoopWanted

open MathlibExt.Biology.Dynamics.IntegralFeedback

/-- **Equilibrium and DC gain of a two-state integral-feedback loop.**
For positive real parameters $a,b$, the linear system with state matrix `[[-a, -b], [1, 0]]`,
input vector `(1, 0)`, output row `(1, 0)` and no direct feedthrough has vector field
$(-ae-bz+r,e)$ and output $e$ at state $(e,z)$ and input $r$. For each constant real input $r$,
its unique equilibrium is $(0,r/b)$, where the output vanishes. The state matrix is nonsingular
and the DC gain $D - CA^{-1}B$ is zero. The hypothesis $a > 0$ matches the page; only $b \ne 0$
is needed for the equilibrium and gain.

Source: [K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and
Engineers* (2nd ed., §7.4, (7.26), pp. 7-25–7-26) (not read; unverified)][astrom2021feedback],
credited for the integral-action setup, not for the specific matrices or equilibrium. -/
theorem_wanted integralFeedbackLoop_equilibrium (a b : ℝ) (_ha : 0 < a) (hb : 0 < b) :
    let S : LinearSystem (Fin 2) := { A := !![-a, -b; 1, 0], b := ![1, 0], c := ![1, 0], d := 0 }
    (∀ e z r : ℝ, S.field ![e, z] r = ![-a * e - b * z + r, e] ∧ S.output ![e, z] r = e) ∧
    (∀ r : ℝ, (∀ x, S.field x r = 0 ↔ x = ![0, r / b]) ∧ S.output ![0, r / b] r = 0) ∧
    IsUnit S.A.det ∧ S.dcGain = 0

end WantedExt.Biology.IntegralFeedbackLoopWanted
