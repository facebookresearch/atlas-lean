/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UniformMachinesReleaseMakespanSatDecPolyManyOneRedUniformMachinesReleaseMakespan
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to uniform machine scheduling

Test satisfiable, contradictory, and malformed inputs with two and four machines.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace UniformMachinesReleaseMakespanSatDecPolyManyOneRedUniformMachinesReleaseMakespan

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan

private theorem reduction_examples (m : ℕ) (hm : 2 ≤ m) :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      uniformMachinesReleaseMakespanDec m (f (encodeCNF [[(1, true)], [(2, false)]])) = true ∧
      uniformMachinesReleaseMakespanDec m (f (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
      uniformMachinesReleaseMakespanDec m (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_uniformMachinesReleaseMakespan m hm
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun v => v == 1, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have hpos : v 1 = true := by simpa using hv [(1, true)] (by simp)
    have hneg : v 1 = false := by simpa using hv [(1, false)] (by simp)
    simp [hpos] at hneg
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    uniformMachinesReleaseMakespanDec 2 (f (encodeCNF [[(1, true)], [(2, false)]])) = true ∧
    uniformMachinesReleaseMakespanDec 2 (f (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
    uniformMachinesReleaseMakespanDec 2 (f [true]) = false :=
  reduction_examples 2 (by decide)

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    uniformMachinesReleaseMakespanDec 4 (f (encodeCNF [[(1, true)], [(2, false)]])) = true ∧
    uniformMachinesReleaseMakespanDec 4 (f (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
    uniformMachinesReleaseMakespanDec 4 (f [true]) = false :=
  reduction_examples 4 (by decide)

end UniformMachinesReleaseMakespanSatDecPolyManyOneRedUniformMachinesReleaseMakespan
end CSLibExtTest.Complexity.NPComplete
