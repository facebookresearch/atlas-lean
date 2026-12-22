/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoForestsHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction from SAT to PARTITION INTO FORESTS

This file tests `satDec_polyManyOneRed_partitionIntoForests`: its exact type, its type under the
`Cslib.CookLevin.PolyManyOneRed` alias, preservation of accepted and rejected bit strings by a
polynomial-time map, NP-hardness of `partitionIntoForestsDec` via SAT, and composition with the
reflexive reduction on `partitionIntoForestsDec`.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoForestsHardness

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoForests

-- The statement, with its exact type.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec partitionIntoForestsDec :=
  satDec_polyManyOneRed_partitionIntoForests

-- The same statement under the `Cslib.CookLevin` alias.
example : Cslib.CookLevin.PolyManyOneRed Cslib.CookLevin.satDec partitionIntoForestsDec :=
  satDec_polyManyOneRed_partitionIntoForests

/-- The reduction is a polynomial-time map sending accepted bit strings to accepted bit strings
and rejected ones to rejected ones. -/
theorem exists_reduction :
    ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      (∀ x, Cslib.CookLevin.satDec x = true → partitionIntoForestsDec (f x) = true) ∧
      (∀ x, Cslib.CookLevin.satDec x = false → partitionIntoForestsDec (f x) = false) := by
  obtain ⟨f, hf, hx⟩ := satDec_polyManyOneRed_partitionIntoForests
  exact ⟨f, hf, fun x h => (hx x).symm.trans h, fun x h => (hx x).symm.trans h⟩

/-- **PARTITION INTO FORESTS is NP-hard.** Every problem in NP reduces to it via SAT. -/
theorem partitionIntoForests_npHard (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (hL : L ∈ MetaMathlibExt.ComplexityTheory.NP) :
    Cslib.Complexity.PolyManyOneRed L partitionIntoForestsDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL)
    satDec_polyManyOneRed_partitionIntoForests

-- The reduction composes with the reflexive reduction on `partitionIntoForestsDec`.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec partitionIntoForestsDec :=
  Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_partitionIntoForests
    (Cslib.Complexity.PolyManyOneRed.refl _)

end CSLibExtTest.Complexity.NPComplete.PartitionIntoForestsHardness
