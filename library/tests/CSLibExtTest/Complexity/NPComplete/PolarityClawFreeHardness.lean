/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PolarityClawFreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to POLARITY OF CLAW-FREE GRAPHS: tests

The map sends a MONOTONE 3-SAT instance with `m` clauses to a graph on `9 m + 6` vertices. A
malformed instance goes to the malformed instance `(0, [(0, 0)])`.
-/

namespace CSLibExtTest.Complexity.NPComplete.PolarityClawFreeHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete PolarityClawFree
open MonotoneThreeSat (MonotoneThreeSatInstance monotoneThreeSatDec)
open Cslib.Complexity

-- Together with membership in NP: the problem is NP-complete.
example : NPComplete polarityClawFreeDec :=
  NPComplete.mk polarityClawFree_mem_NP (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_polarityClawFree)

-- The empty formula leaves six vertices, joined except along the paths `0, 1, 2` and `3, 4, 5`.
example : toGraph (0, []) = (6, [(0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3),
    (2, 4), (2, 5), (3, 5)]) := by
  decide +kernel

-- The pairs of the first nine vertices that are not joined, for one clause on three occurrences.
private def missing (c : List (ℕ × Bool)) : List (ℕ × ℕ) :=
  ((List.range 9) ×ˢ (List.range 9)).filter fun e =>
    decide (e.1 < e.2) && !(toGraph (3, [c])).2.contains e

-- The clause `x₀ ∨ x₁ ∨ x₂`. Its selecting vertices are `0`, `3` and `6`, followed by the vertices
-- of the values true and false.
example : missing [(0, true), (1, true), (2, true)] =
    [(0, 2), (0, 3), (1, 2), (3, 5), (3, 6), (4, 5), (6, 8), (7, 8)] := by
  decide +kernel

-- The clause `¬x₀ ∨ ¬x₀ ∨ ¬x₁`: the values of `x₀` clash across its two occurrences.
example : missing [(0, false), (0, false), (1, false)] =
    [(0, 1), (0, 3), (1, 2), (1, 5), (2, 4), (3, 4), (3, 6), (4, 5), (6, 7), (7, 8)] := by
  decide +kernel

-- A clause with two literals, a clause with both signs and a variable out of range are malformed.
example : toGraph (1, [[(0, true), (0, true)]]) = (0, [(0, 0)]) := by decide +kernel

example : toGraph (1, [[(0, true), (0, false), (0, true)]]) = (0, [(0, 0)]) := by decide +kernel

example : toGraph (1, [[(0, true), (1, true), (0, true)]]) = (0, [(0, 0)]) := by decide +kernel

-- A satisfiable formula gives a yes-instance.
example : polarityClawFreeDec (reduce (bitEncode
    ((1, [[(0, true), (0, true), (0, true)]]) : MonotoneThreeSatInstance))) = true := by
  rw [← reduce_correct]
  simp only [monotoneThreeSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [MonotoneThreeSat.WellFormed], [true], rfl, by simp⟩

-- The formula `(x₀ ∨ x₀ ∨ x₀) ∧ (¬x₀ ∨ ¬x₀ ∨ ¬x₀)` gives a no-instance.
example : polarityClawFreeDec (reduce (bitEncode
    ((1, [[(0, true), (0, true), (0, true)], [(0, false), (0, false), (0, false)]]) :
      MonotoneThreeSatInstance))) = false := by
  rw [← reduce_correct]
  simp [monotoneThreeSatDec, bitDecode_bitEncode, MonotoneThreeSat.MonotoneThreeSatFeasible]

-- A bit string that encodes no formula gives a no-instance.
example : polarityClawFreeDec (reduce [true]) = false := by
  rw [← reduce_correct, monotoneThreeSatDec,
    show bitDecode (α := MonotoneThreeSatInstance) [true] = none from rfl]

end CSLibExtTest.Complexity.NPComplete.PolarityClawFreeHardness
