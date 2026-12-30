/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computation.EllipticCurvePoint
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace MathlibExtTest.Computation.EllipticCurvePoint

open MathlibExt.Computation.EllipticCurvePointWanted

private theorem regular : O24IsNonsingular 1 2 5 := by
  intro x y hx hy he hs
  interval_cases x <;> interval_cases y <;> revert he hs <;> decide

example : ∃ f : ℕ × ℕ × ℕ → ℕ × ℕ,
    O24IsCurvePoint 1 2 5 (f (1, 2, 5)).1 (f (1, 2, 5)).2 ∧
    (f (1, 2, 5)).1 ≠ 0 := by
  obtain ⟨f, _, hf⟩ := conjecture_holds
  have h := hf 1 2 5 (by norm_num) regular ⟨1, 2, by unfold O24IsCurvePoint; decide⟩
  refine ⟨f, h, ?_⟩
  generalize f (1, 2, 5) = q at *
  intro hq
  obtain ⟨x, y⟩ := q
  change x = 0 at hq
  subst x
  obtain ⟨_, hy, he⟩ := h
  interval_cases y <;> revert he <;> decide

-- The same algorithm must give different answers, even with unreduced coefficients.
example : ∃ f : ℕ × ℕ × ℕ → ℕ × ℕ,
    O24IsCurvePoint 1 2 5 (f (1, 2, 5)).1 (f (1, 2, 5)).2 ∧
    O24IsCurvePoint 7 4 3 (f (7, 4, 3)).1 (f (7, 4, 3)).2 ∧
    f (1, 2, 5) ≠ f (7, 4, 3) := by
  have hreg : O24IsNonsingular 7 4 3 := by
    intro x y hx hy he hs
    interval_cases x <;> interval_cases y <;> revert he hs <;> decide
  obtain ⟨f, _, hf⟩ := conjecture_holds
  have h₅ := hf 1 2 5 (by norm_num) regular ⟨1, 2, by unfold O24IsCurvePoint; decide⟩
  have h₃ := hf 7 4 3 (by norm_num) hreg ⟨1, 0, by unfold O24IsCurvePoint; decide⟩
  refine ⟨f, h₅, h₃, fun eq => ?_⟩
  rw [eq] at h₅
  generalize f (7, 4, 3) = q at *
  obtain ⟨x, y⟩ := q
  obtain ⟨hx, hy, e₃⟩ := h₃
  obtain ⟨_, _, e₅⟩ := h₅
  change x < 3 at hx
  change y < 3 at hy
  interval_cases x <;> interval_cases y <;> revert e₃ e₅ <;> decide

example : O24IsNonsingular 2 2 3 ∧ ¬ ∃ x y, O24IsCurvePoint 2 2 3 x y := by
  have none (x y : ℕ) (hx : x < 3) (hy : y < 3) :
      y ^ 2 % 3 ≠ (x ^ 3 + 2 * x + 2) % 3 := by
    interval_cases x <;> interval_cases y <;> decide
  exact ⟨fun x y hx hy he => (none x y hx hy he).elim,
    fun ⟨x, y, hx, hy, he⟩ => none x y hx hy he⟩

end MathlibExtTest.Computation.EllipticCurvePoint
