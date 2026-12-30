/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.CriticalWave
public import MathlibExt.NumberTheory.RobinCriterion.GammaTail
public import MathlibExt.NumberTheory.RobinCriterion.MangoldtMean
import MathlibExt.NumberTheory.RobinCriterion.TailUniqueness

/-!
# The smoothed explicit formula under the Riemann hypothesis

Under RH the centered mean and the sum of the two contributions are continuous on `[1,∞)` and
have equal, absolutely convergent integrals against `x^(-s)` on `(1,∞)` for all real `s > 1`.
They therefore agree for every `x ≥ 1`. The oscillating part has size at most `0.05/√x`, and
the nonnegative part is at most `2.1/x`.
-/

namespace MetaMathlibExt.Robin

/-- Under RH the centered von Mangoldt mean is the sum of the critical cosine
series and the gamma contribution at every real `x ≥ 1`. -/
public theorem mangoldtMean_eq (rh : RiemannHypothesis) {x : ℝ} (hx : 1 ≤ x) :
    mangoldtMean x = criticalWave x + gammaTail x := by
  refine eqOn_of_tail_integrals (a := fun s => -(logDeriv riemannZeta s).re / (s * (s - 1)) -
    1 / (s - 1) ^ 2 + (1 + Real.eulerMascheroniConstant) / (s - 1))
    continuousOn_mangoldtMean ((continuousOn_criticalWave rh).add continuousOn_gammaTail)
    (fun _ => mangoldtMean_integral) ?_ hx
  intro s hs
  refine ((criticalWave_integral rh hs).add (gammaTail_integral hs)).congr (fun _ _ => rfl) ?_
  have : 0 < s := by linarith
  have : 0 < s - 1 := by linarith
  field_simp
  ring

/-- Under RH the centered mean at `x ≥ 1` lies between `-0.05/√x` and
`0.05/√x + 2.1/x`. -/
public theorem mangoldtMean_bounds (rh : RiemannHypothesis) {x : ℝ} (hx : 1 ≤ x) :
    -(1 / 20 / Real.sqrt x) ≤ mangoldtMean x ∧
      mangoldtMean x ≤ 1 / 20 / Real.sqrt x + 2.1 / x := by
  obtain ⟨hl, hu⟩ := abs_le.mp (abs_criticalWave_le rh hx)
  obtain ⟨hl', hu'⟩ := gammaTail_bounds hx
  rw [mangoldtMean_eq rh hx]
  exact ⟨hl.trans (le_add_of_nonneg_right hl'), add_le_add hu hu'⟩

end MetaMathlibExt.Robin
