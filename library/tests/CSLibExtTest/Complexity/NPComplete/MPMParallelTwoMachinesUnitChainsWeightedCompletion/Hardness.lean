/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Hardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
Tests for `satDec_polyManyOneRed_mpmParallelTwoMachinesUnitChainsWeightedCompletion`, covering the
main reduction statement as well as empty, malformed, satisfiable, and unsatisfiable inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Hardness

open MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
open Cslib.Complexity Cslib.CookLevin

-- Main theorem statement check.
example : PolyManyOneRed satDec mpmParallelTwoMachinesUnitChainsWeightedCompletionDec :=
  satDec_polyManyOneRed_mpmParallelTwoMachinesUnitChainsWeightedCompletion

-- Degenerate empty bitstring `[]`: undecodable CNF, so the reduction outputs a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    mpmParallelTwoMachinesUnitChainsWeightedCompletionDec (f []) = false := by
  obtain ⟨f, hf, hred⟩ := satDec_polyManyOneRed_mpmParallelTwoMachinesUnitChainsWeightedCompletion
  refine ⟨f, hf, ?_⟩
  rw [← hred []]
  exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)

-- Malformed non-empty bitstring `[true, true]`: rejected by `satDec`, hence mapped to a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    mpmParallelTwoMachinesUnitChainsWeightedCompletionDec (f [true, true]) = false := by
  obtain ⟨f, hf, hred⟩ := satDec_polyManyOneRed_mpmParallelTwoMachinesUnitChainsWeightedCompletion
  refine ⟨f, hf, ?_⟩
  rw [← hred [true, true]]
  exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)

-- Satisfiable CNF `[[(0, true)]]` is mapped to a yes-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    mpmParallelTwoMachinesUnitChainsWeightedCompletionDec
      (f (encodeCNF [[(0, true)]])) = true := by
  obtain ⟨f, hf, hred⟩ := satDec_polyManyOneRed_mpmParallelTwoMachinesUnitChainsWeightedCompletion
  refine ⟨f, hf, ?_⟩
  rw [← hred, DenseSAT.ToBinary.satDec_encodeCNF]
  exact ⟨fun _ => true, fun C hC => by simp at hC; subst hC; exact ⟨0, true, by simp⟩⟩

-- Unsatisfiable CNF `[[]]` (containing an empty clause) is mapped to a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    mpmParallelTwoMachinesUnitChainsWeightedCompletionDec
      (f (encodeCNF [[]])) = false := by
  obtain ⟨f, hf, hred⟩ := satDec_polyManyOneRed_mpmParallelTwoMachinesUnitChainsWeightedCompletion
  refine ⟨f, hf, ?_⟩
  rw [← hred, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
  rintro ⟨v, hv⟩
  obtain ⟨_, _, hmem, _⟩ := hv [] (by simp)
  cases hmem

end CSLibExtTest.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Hardness
