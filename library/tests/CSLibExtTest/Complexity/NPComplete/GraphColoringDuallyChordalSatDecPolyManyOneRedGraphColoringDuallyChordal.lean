/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphColoringDuallyChordalSatDecPolyManyOneRedGraphColoringDuallyChordal
import CSLibExt.Complexity.NPComplete.GraphColoringDuallyChordalMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT reducing to coloring on dually chordal graphs

The SAT boundary cases follow
`CSLibExtTest.Complexity.NPComplete.AchromaticNumberCoBipartiteHardness`.
-/

open MetaMathlibExt.Complexity.NPComplete.GraphColoringDuallyChordal
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The same map handles the empty conjunction, the empty clause and every undecodable string.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    graphColoringDuallyChordalDec (f (encodeCNF [])) = true ∧
    graphColoringDuallyChordalDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → graphColoringDuallyChordalDec (f x) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_graphColoringDuallyChordal
  refine ⟨f, hp, ?_, ?_, fun x hx => (hf x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← hf, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← hf, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]

-- The reduction and membership theorem refer to the same language.
example : Cslib.Complexity.NPComplete graphColoringDuallyChordalDec :=
  .mk graphColoringDuallyChordal_mem_NP
    (.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_graphColoringDuallyChordal)

#print axioms satDec_polyManyOneRed_graphColoringDuallyChordal
