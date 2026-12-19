/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCardinalityKeySatDecPolyManyOneRedMinimumCardinalityKey
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.Basic

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCardinalityKey

/-- The reduction from SAT, as stated. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec minimumCardinalityKeyDec :=
  satDec_polyManyOneRed_minimumCardinalityKey

/-- The reduction gives a polynomial-time map that sends satisfiable formulas exactly to
yes-instances. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.satDec x = true ↔ minimumCardinalityKeyDec (f x) = true := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_minimumCardinalityKey
  exact ⟨f, hf, fun x => by rw [he]⟩

/-- The reduction also sends unsatisfiable formulas exactly to no-instances. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.satDec x = false ↔ minimumCardinalityKeyDec (f x) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_minimumCardinalityKey
  exact ⟨f, hf, fun x => by rw [he]⟩

/-- With the Cook–Levin theorem, the problem is NP-hard: every problem in NP reduces to it. -/
theorem npHard : Cslib.Complexity.NPHard minimumCardinalityKeyDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_minimumCardinalityKey

/-- In particular VERTEX COVER reduces to it. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.Complexity.Karp.vertexCoverDec
    minimumCardinalityKeyDec :=
  npHard _ Cslib.Complexity.Karp.vertexCoverDec_mem_NP

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)

/-- The instance the gadget builds for the path `0 - 1 - 2` with bound `M`: attributes `0, 1, 2`
and the forced attribute `3`, and one dependency `N(v) → {v}` for each vertex `v`. -/
private abbrev pathInst (M : ℕ) : MinimumCardinalityKeyInstance :=
  (4, [([1], [0]), ([0, 2], [1]), ([1], [2])], M)

/-- The vertex cover `{1}` of the path, with the forced attribute `3`, is a key of size `2`. -/
example : minimumCardinalityKeyDec (bitEncode (pathInst 2)) = true := by
  simp only [minimumCardinalityKeyDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, {1, 3}, by decide, by decide⟩

/-- The path has no vertex cover of size `0`, so there is no key of size `1`. -/
example : minimumCardinalityKeyDec (bitEncode (pathInst 1)) = false := by
  simp only [minimumCardinalityKeyDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, h⟩
  revert h
  unfold MinimumCardinalityKeyFeasible
  decide

/-- A bound of `0` is malformed, so it is a no-instance even when the empty set is a key. -/
example : minimumCardinalityKeyDec (bitEncode ((0, [], 0) : MinimumCardinalityKeyInstance)) =
    false := by
  simp only [minimumCardinalityKeyDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1.2 (lt_irrefl 0)

end MetaMathlibExt.Complexity.NPComplete.MinimumCardinalityKey
