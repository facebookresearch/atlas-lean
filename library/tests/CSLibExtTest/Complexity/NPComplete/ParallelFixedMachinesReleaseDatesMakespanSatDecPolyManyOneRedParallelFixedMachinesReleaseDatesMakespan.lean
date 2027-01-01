/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ParallelFixedMachinesReleaseDatesMakespanSatDecPolyManyOneRedParallelFixedMachinesReleaseDatesMakespan
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to `Pm|r_i|Cmax` -/

namespace MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesReleaseDatesMakespan

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The smallest case `m = 2`, and a larger number of processors.
example : Cslib.Complexity.PolyManyOneRed satDec (parallelFixedMachinesReleaseDatesMakespanDec 2) :=
  satDec_polyManyOneRed_parallelFixedMachinesReleaseDatesMakespan 2 le_rfl

example : Cslib.Complexity.PolyManyOneRed satDec (parallelFixedMachinesReleaseDatesMakespanDec 5) :=
  satDec_polyManyOneRed_parallelFixedMachinesReleaseDatesMakespan 5 (by decide)

-- The reduction has the direction needed to transfer NP-hardness, for every `m ≥ 2`.
example (m : ℕ) (hm : 2 ≤ m) :
    Cslib.Complexity.NPHard (parallelFixedMachinesReleaseDatesMakespanDec m) :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    (satDec_polyManyOneRed_parallelFixedMachinesReleaseDatesMakespan m hm)

-- On three processors the polynomial-time map separates an empty conjunction from an empty
-- clause, and rejects a bit string missing even the length prefix.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    parallelFixedMachinesReleaseDatesMakespanDec 3 (f (encodeCNF [])) = true ∧
    parallelFixedMachinesReleaseDatesMakespanDec 3 (f (encodeCNF [[]])) = false ∧
    parallelFixedMachinesReleaseDatesMakespanDec 3 (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_parallelFixedMachinesReleaseDatesMakespan 3
    (by decide)
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesReleaseDatesMakespan
