/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic cutoff for critical Sobolev capacity

The cutoff is constant near the center. The annulus includes its inner sphere and
excludes its outer sphere.
-/

@[expose] public section

namespace MathlibExt.Analysis.PotentialTheory

open Metric

variable {n : ℕ}

/-- The logarithmic cutoff of the open Euclidean ball with center `x` and radius `r`
is one inside the ball, the normalized logarithm of the reciprocal distance on the
remaining part of the open unit ball about `x`, and zero elsewhere. The bounds
`2 ≤ n` and `0 < r ≤ 1 / 2` retain the critical capacity setting even though the
piecewise expression in Lean can be evaluated without them.

Source: [Juha Kinnunen, *Sobolev Spaces* (§4.2, Remark 4.13, p. 100)][kinnunen2026sobolev]
(not read; unverified). -/
noncomputable def logarithmicCutoff (_hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (r : ℝ) (_hr : 0 < r) (_hr' : r ≤ 1 / 2) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if dist y x < r then 1
  else if dist y x < 1 then Real.log (1 / dist y x) / Real.log (1 / r)
  else 0

/-- The three open-ball clauses for the logarithmic cutoff in dimension `n ≥ 2`
at radius `0 < r ≤ 1 / 2`. On the inner sphere the logarithmic quotient equals
one, as derived here. The dimension bound specifies the critical capacity setting,
while the calculation only needs the radius bounds.

Source: [Juha Kinnunen, *Sobolev Spaces* (§4.2, Remark 4.13, p. 100)][kinnunen2026sobolev]
(not read; unverified). -/
theorem logarithmicCutoff_spec (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 2) (y : EuclideanSpace ℝ (Fin n)) :
    let u := logarithmicCutoff hn x r hr hr'
    (y ∈ ball x r → u y = 1) ∧
    (y ∈ ball x 1 \ ball x r → u y = Real.log (1 / dist y x) / Real.log (1 / r)) ∧
    (y ∉ ball x 1 → u y = 0) ∧
    (dist y x = r → u y = 1) := by
  have hlt : r < 1 := hr'.trans_lt one_half_lt_one
  have hlog := Real.log_pos (one_lt_one_div hr hlt)
  simp only [logarithmicCutoff, mem_ball, Set.mem_sdiff]
  refine ⟨fun h => ite_eq_left h, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_right h.2, ite_eq_left h.1]
  · rw [ite_eq_right (fun h' => h (h'.trans hlt)), ite_eq_right h]
  · rw [h, ite_eq_right (lt_irrefl r), ite_eq_left hlt, div_self hlog.ne']

end MathlibExt.Analysis.PotentialTheory
