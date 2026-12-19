/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.YosidaApproximation

/-!
# Tests for the Yosida approximations

* The scaled resolvent `λ R_λ` does not increase norms.
* On the domain, `λ R_λ y` approaches `y` at rate `‖A y‖ / λ`.
* On the domain, the Yosida approximations converge to `A`.
-/

namespace MathlibExtTest.Analysis.FunctionalAnalysis.YosidaApproximation

open Filter Topology MathlibExt.Analysis.FunctionalAnalysis.YosidaApproximation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (A : X →ₗ.[ℝ] X) (hA : A.IsClosed) (hdense : Dense (A.domain : Set X))
    (R : ℝ → X → X) (hR_mem : ∀ r > 0, ∀ x, R r x ∈ A.domain)
    (hR_right : ∀ (r : ℝ) (hr : 0 < r) (x : X), r • R r x - A ⟨R r x, hR_mem r hr x⟩ = x)
    (hR_left : ∀ r > 0, ∀ y : A.domain, R r (r • (y : X) - A y) = y)
    (hR_norm : ∀ r > 0, ∀ x, ‖R r x‖ ≤ 1 / r * ‖x‖)
include hA hdense hR_right hR_left hR_norm

/-- The scaled resolvent `λ R_λ` does not increase norms. -/
example (r : ℝ) (hr : 0 < r) (x : X) : ‖r • R r x‖ ≤ ‖x‖ := by
  obtain ⟨T, hT, hT1⟩ :=
    ((yosida_approximation A hA hdense R hR_mem hR_right hR_left hR_norm).1 r hr).1
  calc ‖r • R r x‖ = ‖T x‖ := by rw [hT]
    _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    _ ≤ 1 * ‖x‖ := by gcongr
    _ = ‖x‖ := one_mul _

/-- On the domain, `λ R_λ y` approaches `y` at rate `‖A y‖ / λ`. -/
example (r : ℝ) (hr : 0 < r) (y : A.domain) : ‖r • R r y - (y : X)‖ ≤ ‖A y‖ / r :=
  ((yosida_approximation A hA hdense R hR_mem hR_right hR_left hR_norm).2.2.2.1 r hr y).1

/-- On the domain, the Yosida approximations converge to `A`. -/
example (y : A.domain) :
    Tendsto (fun r : ℝ => r • (r • R r y - (y : X))) atTop (𝓝 (A y)) :=
  (yosida_approximation A hA hdense R hR_mem hR_right hR_left hR_norm).2.2.2.2.2 y

end MathlibExtTest.Analysis.FunctionalAnalysis.YosidaApproximation
