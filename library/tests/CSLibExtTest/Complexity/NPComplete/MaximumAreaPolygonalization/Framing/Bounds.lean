/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Framing.Bounds

/-!
# Bounds on a board consisting of two adjacent terminals
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing

private def ends : Bool → Site
  | false => ⟨(0, 0), (1, 0), .terminal⟩
  | true => ⟨(1, 0), (0, 0), .terminal⟩

private def line : Drawing := ⟨1000, ends false, [ends true]⟩

private theorem two : Board line ends (· ≠ ·) false where
  large := by decide
  count := by decide
  enumeration := ⟨[false, true], by decide, by decide, rfl⟩
  start := rfl
  origin := rfl
  terminal := rfl
  different := by intro i j; cases i <;> cases j <;> decide
  bounded := by intro i; cases i <;> unfold Box <;> decide
  cone := by intro i; cases i <;> decide
  distinct := by intro i; cases i <;> decide
  listed := by
    intro i y hy
    cases i
    · exact ⟨true, (List.mem_singleton.mp hy).symm⟩
    · exact ⟨false, (List.mem_singleton.mp hy).symm⟩
  edges := by intro i j; cases i <;> cases j <;> decide
  symmetric := fun _ _ h => Ne.symm h

example (p : Port)
    (hp : p ∈ ports line.bound (ends true)) : p.slot ≤ 2 ∧ |p.sign| = 1 :=
  (Pin.small ⟨true, p, hp⟩ two (fun _ => GapEstimates.coarse_bound two.large)).2.2.2.2

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing
