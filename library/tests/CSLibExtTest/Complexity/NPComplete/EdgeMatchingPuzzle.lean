/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzle
import CSLibExt.Computability.Complexity.Preimage

/-! # EDGE-MATCHING PUZZLE belongs to NP: consumer shapes and axioms -/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.EdgeMatchingPuzzle

-- The theorem, in the form stated for the problem.
example : edgeMatchingPuzzleDec ∈ Cslib.Complexity.NP :=
  edgeMatchingPuzzle_mem_NP

-- The same membership in the class of `MetaMathlibExt.ComplexityTheory`.
example : edgeMatchingPuzzleDec ∈ MetaMathlibExt.ComplexityTheory.NP :=
  edgeMatchingPuzzle_mem_NP

-- A problem with a polynomial-time many-one reduction to EDGE-MATCHING PUZZLE belongs to NP.
example {L : MetaMathlibExt.ComplexityTheory.DecisionProblem}
    (hr : Cslib.Complexity.PolyManyOneRed L edgeMatchingPuzzleDec) : L ∈ Cslib.Complexity.NP :=
  MetaMathlibExt.ComplexityTheory.mem_NP_of_polyManyOneRed edgeMatchingPuzzle_mem_NP hr

#print axioms edgeMatchingPuzzle_mem_NP

end
