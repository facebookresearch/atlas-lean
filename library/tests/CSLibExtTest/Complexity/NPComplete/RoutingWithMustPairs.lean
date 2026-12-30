/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RoutingWithMustPairs
import Mathlib.Tactic.IntervalCases

/-! # Tests for ROUTING WITH MUST PAIRS: certificates and the digraph of a formula -/

namespace MetaMathlibExt.Complexity.NPComplete.RoutingWithMustPairs

example : Cslib.Complexity.NPComplete routingWithMustPairsDec := routingWithMustPairs_npComplete

/-! ### Certificates -/

/-- The arcs `0 → 1 → 2` and `0 → 2`, from `0` to `2`, with the must-pair `(0, 1)`. -/
private abbrev detour : PathWithForbiddenPairs.PathWithForbiddenPairsInstance :=
  (3, [(0, 1), (1, 2), (0, 2)], 0, 2, [(0, 1)])

-- The path `0, 1, 2` passes; the certificate leaves out its last vertex.
example : Accept detour ([(0, 1), (1, 2), (0, 2)], [0, 1]) := by
  simp [Accept, PathWithForbiddenPairs.WellFormed, IsClosure]

-- The direct path `0, 2` misses `1`.
example : ¬ Accept detour ([(0, 1), (1, 2), (0, 2)], [0]) := by
  simp [Accept]

-- If the start is the end, no vertex precedes the end.
example : Accept (1, [], 0, 0, []) ([], []) := by
  simp [Accept, PathWithForbiddenPairs.WellFormed, IsClosure]

-- The closure must list the pair `(0, 2)`.
example : ¬ IsClosure [(0, 1), (1, 2)] [(0, 1), (1, 2)] := by
  unfold IsClosure
  decide

-- The closure must not list a pair without a walk.
example : ¬ IsClosure [(0, 1)] [(0, 1), (0, 2)] := by
  unfold IsClosure
  decide

-- No list passes for a directed cycle.
example (D : List (ℕ × ℕ)) : ¬ IsClosure [(0, 1), (1, 0)] D := fun h =>
  (isClosure_iff.1 h).1 0 (.tail (b := 1) (.single (by simp)) (by simp))

/-! ### The digraph of a formula -/

-- The clause `x₀ ∨ ¬x₁ ∨ x₀`: both occurrences of `x₀` lead to both of its layers.
example : mustPairs 1 [(0, true), (1, false), (0, true)] =
    [(3, 7), (3, 13), (4, 9), (5, 7), (5, 13)] := by
  decide

example : RoutingWithMustPairsFeasible (target 1 [(0, true), (1, false), (0, true)]) :=
  (feasible_target rfl).2 ⟨fun _ => true, fun j hj => ⟨0, by decide, (0, true), by
    obtain rfl : j = 0 := by omega
    rfl, rfl⟩⟩

-- The formula `x₀ ∧ ¬x₀`, with repeated literals.
example : ¬ RoutingWithMustPairsFeasible
    (target 2 [(0, true), (0, true), (0, true), (0, false), (0, false), (0, false)]) := by
  rw [feasible_target rfl]
  rintro ⟨v, hv⟩
  have h₁ : v 0 = true := by
    obtain ⟨p, hp, l, hl, h⟩ := hv 0 (by decide)
    interval_cases p <;> obtain rfl := Option.some.inj hl <;> exact h
  have h₂ : v 0 = false := by
    obtain ⟨p, hp, l, hl, h⟩ := hv 1 (by decide)
    interval_cases p <;> obtain rfl := Option.some.inj hl <;> exact h
  simp [h₁] at h₂

-- The formula with no clauses.
example : RoutingWithMustPairsFeasible (target 0 []) :=
  (feasible_target rfl).2 ⟨fun _ => false, by simp⟩

end MetaMathlibExt.Complexity.NPComplete.RoutingWithMustPairs
