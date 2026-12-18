/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.QuadraticCongruencesFactoredDefs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticCongruencesFactored

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open QuadraticCongruences (QuadraticCongruencesFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility of the
underlying QUADRATIC CONGRUENCES instance. -/
example (i : QuadraticCongruencesFactoredInstance) :
    quadraticCongruencesFactoredDec (bitEncode i) = true ↔
      WellFormed i ∧ QuadraticCongruencesFeasible i.1 := by
  simp [quadraticCongruencesFactoredDec, bitDecode_bitEncode]

/-- `(4, 5, 3)` with `5 = 5¹`, whose square roots of `4` modulo `5` are `2` and `3`. -/
private abbrev yes : QuadraticCongruencesFactoredInstance := ((4, 5, 3), [(5, 1, [2, 3])])

/-- The factorization entry `(5, 1, [2, 3])` is well formed for the residue `4`. -/
private theorem yes_wellFormed : WellFormed yes := by
  refine ⟨by unfold QuadraticCongruences.WellFormed; decide, ?_, by decide, by decide⟩
  intro t ht
  simp only [List.mem_singleton] at ht
  subst ht
  exact ⟨by norm_num, by decide, by decide, by decide, by decide⟩

/-- The decision problem accepts `yes`: `x = 2` solves `x² ≡ 4 (mod 5)` with `0 < 2 < 3`. -/
example : quadraticCongruencesFactoredDec (bitEncode yes) = true := by
  have hf : QuadraticCongruencesFeasible yes.1 := ⟨2, by decide, by decide, by decide⟩
  simp [quadraticCongruencesFactoredDec, bitDecode_bitEncode, yes_wellFormed, hf]

/-- `(2, 3, 5)` with `3 = 3¹`: no residue modulo `3` squares to `2`, so the list of roots is
empty, and the instance is well formed and infeasible. -/
example : quadraticCongruencesFactoredDec
    (bitEncode (((2, 3, 5), [(3, 1, [])]) : QuadraticCongruencesFactoredInstance)) = false := by
  have hw : WellFormed (((2, 3, 5), [(3, 1, [])]) : QuadraticCongruencesFactoredInstance) := by
    refine ⟨by unfold QuadraticCongruences.WellFormed; decide, ?_, by decide, by decide⟩
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨by norm_num, by decide, by decide, by simp, by decide⟩
  have hf : ¬ QuadraticCongruencesFeasible (2, 3, 5) := by
    rintro ⟨x, hx0, hx, hmod⟩
    dsimp only at hx hmod
    interval_cases x <;> exact absurd hmod (by decide)
  simp [quadraticCongruencesFactoredDec, bitDecode_bitEncode, hw, hf]

/-- The prime powers must multiply to `b`: an empty factorization of `5` is malformed, although
the underlying instance is feasible. -/
example : QuadraticCongruencesFeasible (4, 5, 3) ∧
    ¬ WellFormed (((4, 5, 3), []) : QuadraticCongruencesFactoredInstance) :=
  ⟨⟨2, by decide, by decide, by decide⟩, fun h => absurd h.2.2.2 (by decide)⟩

/-- Every root must be listed: omitting the root `3` of `x² ≡ 4 (mod 5)` is malformed. -/
example : ¬ WellFormed (((4, 5, 3), [(5, 1, [2])]) : QuadraticCongruencesFactoredInstance) := by
  rintro ⟨-, h, -⟩
  exact absurd ((h (5, 1, [2]) (by simp)).2.2.2.2 3 (by decide) (by decide)) (by decide)

/-- A listed root must be a root: `1² = 1 ≢ 4 (mod 5)`. -/
example : ¬ WellFormed (((4, 5, 3), [(5, 1, [1, 2, 3])]) :
    QuadraticCongruencesFactoredInstance) := by
  rintro ⟨-, h, -⟩
  exact absurd ((h (5, 1, [1, 2, 3]) (by simp)).2.2.2.1 1 (by simp)).2 (by decide)

/-- The base of a factor must be prime: `4 = 4¹` is malformed. -/
example : ¬ WellFormed (((4, 4, 3), [(4, 1, [0, 2])]) :
    QuadraticCongruencesFactoredInstance) := by
  rintro ⟨-, h, -⟩
  exact absurd (h (4, 1, [0, 2]) (by simp)).1 (by norm_num)

/-- A lone continuation bit is a truncated instance encoding. -/
example : quadraticCongruencesFactoredDec [true] = false := by
  have h : bitDecode (α := QuadraticCongruencesFactoredInstance) [true] = none := rfl
  simp [quadraticCongruencesFactoredDec, h]

end MetaMathlibExt.Complexity.NPComplete.QuadraticCongruencesFactored
