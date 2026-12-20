/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CapacitatedSpanningTreeUnitRequirementsCapacityThreeMemNP
import CSLibExt.Complexity.NPComplete.GraphColoringDefs

/-! # Tests of the capacity-three certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTreeUnitRequirementsCapacityThree

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : capacitatedSpanningTreeUnitRequirementsCapacityThreeDec ∈ Cslib.Complexity.NP :=
  capacitatedSpanningTreeUnitRequirementsCapacityThree_mem_NP

-- The root's requirement is arbitrary. The sole branch saturates capacity, and two edges
-- are written in the opposite direction from the parent pointers.
private abbrev chain (bound : ℕ) : Inst :=
  (4, [(3, 2, 3, 15), (1, 2, 3, 1), (1, 0, 3, 0)], 3, [1, 1, 1, 77], bound)

private abbrev witness (first : List ℕ) : Cert :=
  ([(3, 2), (1, 2), (1, 0)], [(0, 1), (1, 2), (2, 3)], [3, 2, 1, 0],
    [first, [0, 1, 2], [0, 1, 2], []], 16, [0, 1, 15])

example : capacitatedSpanningTreeUnitRequirementsCapacityThreeDec (bitEncode (chain 16)) = true := by
  simp only [capacitatedSpanningTreeUnitRequirementsCapacityThreeDec,
    BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq]
  apply sound (c := witness [0, 1, 2]) _ rfl
  simp [localOK, chain, GraphColoring.WellFormed, List.forall₂_iff_zip, stepOK, priced]
  grind

-- A too-large branch, an inconsistent branch and an undersized budget all fail.
example : ¬stepOK (chain 16) (witness [0, 1, 2, 3]) (0, 1) := by
  simp [stepOK]

example : ¬stepOK (chain 16) (witness [0]) (0, 1) := by
  simp [stepOK]

example : ¬localOK (chain 15) (witness [0, 1, 2]) := by
  intro h
  exact h.2.2.2.2.2.2.2.2 (by decide)

-- A carry in the sum is mandatory; the empty bill covers the one-vertex case.
open Cslib.Complexity.PolynomialEncoding.FrameLoop (afterFrame) in
example : paid (afterFrame^[4] (bitEncode (witness [0, 1, 2]))) = true := by
  rw [encode_bill]
  exact (paid_spec _).mpr ⟨[0, 1, 15], rfl⟩

example : paid (bitEncode (15, [0, 1, 15])) ≠ true := by
  intro h
  obtain ⟨l, hl⟩ := (paid_spec _).mp h
  have he := congrArg (BitstringEncoding.bitDecode (α := ℕ × List ℕ)) hl
  simp only [BitstringEncoding.bitDecode_bitEncode, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨e, rfl⟩ := he
  contradiction

example : paid (bitEncode (0, ([] : List ℕ))) = true := (paid_spec _).mpr ⟨[], rfl⟩

-- An incomplete instance frame is rejected independently of the supplied certificate.
example (w : List Bool) : acceptsTree ([true], w) = false := by
  change (false && _ && _) = false
  simp

end MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTreeUnitRequirementsCapacityThree
