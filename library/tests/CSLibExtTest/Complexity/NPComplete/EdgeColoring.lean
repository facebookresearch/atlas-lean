/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EdgeColoring
import Mathlib.Tactic.IntervalCases

/-!
# EDGE COLORING membership tests

With one color, two disjoint edges can be colored but two incident edges cannot. The same
polynomial-time verifier must distinguish them. Isolated vertices need no colors at all.
-/

namespace CSLibExtTest.Complexity.NPComplete.EdgeColoring

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EdgeColoring

example : edgeColoringDec (bitEncode ((4, [], 0) : EdgeColoringInstance)) = true := by
  simp [edgeColoringDec, bitDecode_bitEncode, WellFormed, EdgeColoringFeasible]

example : edgeColoringDec (bitEncode ((2, [(0, 1), (1, 0)], 2) : EdgeColoringInstance)) =
    false := by
  simp [edgeColoringDec, bitDecode_bitEncode, WellFormed]

example : edgeColoringDec [true] = false := by
  have h : bitDecode (α := EdgeColoringInstance) [true] = none := by decide
  simp [edgeColoringDec, h]

private abbrev disjoint : EdgeColoringInstance := (4, [(0, 1), (2, 3)], 1)

private abbrev incident : EdgeColoringInstance := (4, [(0, 1), (2, 1)], 1)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode disjoint).length ∧
      R (bitEncode disjoint, w) = true) ∧
    ¬ (∃ w : List Bool, w.length ≤ p.eval (bitEncode incident).length ∧
      R (bitEncode incident, w) = true) := by
  obtain ⟨p, R, hR, h⟩ := edgeColoring_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_, mt (h _).mpr ?_⟩
  · simp only [edgeColoringDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨by unfold WellFormed; decide, [0, 0], rfl, by decide, ?_⟩
    intro a ha b hb hab
    change a < 2 at ha
    change b < 2 at hb
    interval_cases a <;> interval_cases b <;> first | contradiction | decide
  · simp only [edgeColoringDec, bitDecode_bitEncode, decide_eq_true_eq]
    rintro ⟨-, cs, hl, hb, hp⟩
    change cs.length = 2 at hl
    have hzero : cs = [0, 0] := by
      match cs with
      | a :: b :: [] => simp at hb; congr <;> omega
      | [] | [_] | _ :: _ :: _ :: _ => simp at hl
    subst cs
    exact hp 0 (by decide) 1 (by decide) (by decide) (by decide) rfl

end CSLibExtTest.Complexity.NPComplete.EdgeColoring
