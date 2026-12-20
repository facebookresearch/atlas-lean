/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.RadiusFunctionMaximalAverage

namespace RadiusFunctionMaximalAverageTest

open MeasureTheory Metric ENNReal MathlibExt.MeasureTheory

/-- The integrand is $|f(y)|$ for $f(y)=|y|$, as an element of $[0,\infty]$. -/
example {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : ‖y‖ₑ = ENNReal.ofReal |‖y‖| := by
  rw [abs_norm, ofReal_norm]

/-- The average is the integral over the ball divided by its volume. -/
example {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ⨍⁻ y in ball x r, ‖y‖ₑ = (∫⁻ y in ball x r, ‖y‖ₑ) / volume (ball x r) :=
  by rw [setLAverage_eq]

/-- In $\mathbb R^3$, every ball average of $|y|$ is finite. -/
example (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (hr : 0 < r) :
    ⨍⁻ y in ball x r, ‖y‖ₑ < ∞ :=
  (average_enorm_ball_lt_top_and_iSup_eq_top (by norm_num)).1 x r hr

/-- On the real line, the centered maximal function of $|y|$ is infinite at the origin. -/
example :
    ⨆ (r : ℝ) (_ : 0 < r), ⨍⁻ y in ball (0 : EuclideanSpace ℝ (Fin 1)) r, ‖y‖ₑ = ∞ :=
  (average_enorm_ball_lt_top_and_iSup_eq_top le_rfl).2 0

/-- The hypothesis $n\ge1$ is needed: in $\mathbb R^0$, a single point, every average is $0$, so
the centered maximal function is $0$. -/
example (x : EuclideanSpace ℝ (Fin 0)) :
    ⨆ (r : ℝ) (_ : 0 < r), ⨍⁻ y in ball x r, ‖y‖ₑ = 0 := by
  have h0 : ∀ y : EuclideanSpace ℝ (Fin 0), ‖y‖ₑ = 0 := fun y => by
    rw [Subsingleton.elim y 0, eNorm_zero]
  simp [h0]

end RadiusFunctionMaximalAverageTest
