/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BoundedDiameterAugmentationHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT reducing to BOUNDED DIAMETER AUGMENTATION

Verifies that `satDec_polyManyOneRed_boundedDiameterAugmentation` supplies a polynomial-time map
accepting a satisfiable two-variable CNF formula and rejecting both a contradictory two-variable
formula and truncated bitstring encodings.
-/

namespace CSLibExtTest.Complexity.NPComplete.BoundedDiameterAugmentationHardness

open Cslib.CookLevin MetaMathlibExt.Complexity.NPComplete.BoundedDiameterAugmentation

example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      boundedDiameterAugmentationDec
        (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
      boundedDiameterAugmentationDec
        (f (encodeCNF [[(0, true), (1, true)], [(0, false)], [(1, false)]])) = false ∧
      boundedDiameterAugmentationDec (f [true]) = false ∧
      boundedDiameterAugmentationDec (f []) = false := by
  obtain ⟨f, hf, hdec⟩ := satDec_polyManyOneRed_boundedDiameterAugmentation
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← hdec]
    apply (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mpr
    refine ⟨fun _ => true, ?_⟩
    simp
  · rw [← hdec, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mp h
    have h0 : v 0 = false := by simpa using hv [(0, false)] (by simp)
    have h1 : v 1 = false := by simpa using hv [(1, false)] (by simp)
    obtain ⟨x, b, hmem, hval⟩ := hv [(0, true), (1, true)] (by simp)
    simp only [List.mem_cons] at hmem
    rcases hmem with hmem | hmem <;> cases hmem <;> simp_all
  · rw [← hdec]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)
  · rw [← hdec]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.BoundedDiameterAugmentationHardness
