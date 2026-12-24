/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Complex.Basic

/-! # Characteristic roots of the heat depth equation -/

namespace HeatConduction

/-- **Characteristic roots of the heat depth equation.** The claim attributed to Lebl is that
for positive reals $k, \omega, \beta$ with $2k\beta^2 = \omega$, the complex polynomial
$kr^2-i\omega$ has exactly the two distinct zeros $-(1+i)\beta$ and $(1+i)\beta$, where $i$ is
the imaginary unit. Positivity of $\omega$ follows from the other hypotheses.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§5.3.2, p. 291)][lebl2026diffyqs] (not read; unverified). -/
theorem_wanted depth_equation_characteristic_roots {k ω β : ℝ}
    (hk : 0 < k) (_hω : 0 < ω) (hβ : 0 < β) (hscale : 2 * k * β ^ 2 = ω) :
    let a : ℂ := (1 + Complex.I) * (β : ℂ)
    a ≠ -a ∧ ∀ r : ℂ, (k : ℂ) * r ^ 2 - Complex.I * (ω : ℂ) = 0 ↔ r = -a ∨ r = a

end HeatConduction
