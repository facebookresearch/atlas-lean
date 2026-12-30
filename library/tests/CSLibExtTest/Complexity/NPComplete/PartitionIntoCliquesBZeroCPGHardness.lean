/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPGHardness
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPGMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to PARTITION INTO CLIQUES on B₀-CPG graphs

The segments and the contact graph of two small drawings, whose formulas are satisfiable and
contradictory, and the reduction on bitstrings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPG

open Cslib.Complexity Cslib.CookLevin Cslib.Logic.LegacyPL
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open PartitionIntoCliques (PartitionIntoCliquesFeasible)

-- With membership in NP, the reduction gives NP-completeness.
example : NPComplete partitionIntoCliquesBZeroCPGDec :=
  NPComplete.mk partitionIntoCliquesBZeroCPG_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_partitionIntoCliquesBZeroCPG)

/-! ### Two drawings -/

-- One variable on the interval `[0, 1]`, and the clause `x₀` at height `1` with its leg at `0`.
private def unit : Drawing := (1, [[(0, true)]], [(0, 1)], [1], [[0]])

-- The same variable, with the clause `x₀` above the axis and the clause `¬x₀` below it.
private def clash : Drawing := (1, [[(0, true)], [(0, false)]], [(0, 1)], [1, 1], [[0], [1]])

set_option synthInstance.maxSize 2000 in
private theorem good_unit : Good unit := by
  unfold Good PlanarMonotoneRectilinearThreeSat.WellFormed
    PlanarMonotoneRectilinearThreeSat.IsMonotoneRectilinearRepresentation
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

set_option synthInstance.maxSize 2000 in
private theorem good_clash : Good clash := by
  unfold Good PlanarMonotoneRectilinearThreeSat.WellFormed
    PlanarMonotoneRectilinearThreeSat.IsMonotoneRectilinearRepresentation
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

-- The spare post, the post of the variable, the drop and the wire.
example : movable (axis unit) (posts unit) (legs unit) =
    [((3, 3), (3, 5)), ((6, 3), (6, 5)), ((8, 6), (8, 7)), ((7, 5), (8, 5))] := by decide

-- The bar, the link and the gap.
example : fixed (axis unit) (posts unit) (legs unit) (bars unit) =
    [((8, 7), (9, 7)), ((8, 5), (8, 6)), ((6, 5), (7, 5))] := by decide

-- The spare post is isolated; the others form the path post, gap, wire, link, drop, bar.
example : network (axis unit) (posts unit) (legs unit) (bars unit) =
    (7, [(1, 6), (2, 5), (2, 4), (3, 6), (3, 5)], 4) := by decide

example : PartitionIntoCliquesFeasible
    (network (axis unit) (posts unit) (legs unit) (bars unit)) := by
  obtain ⟨v, hv⟩ := good_unit.feasible_iff.2 ⟨[true], rfl, by
    unfold CNF.Satisfies CNFClause.Satisfies CNFLiteral.Satisfies; decide⟩
  exact good_unit.layout.complete hv

-- The clause `¬x₀` adds the mirror image of such a path to the same post.
example : network (axis clash) (posts clash) (legs clash) (bars clash) =
    (12, [(1, 11), (1, 10), (2, 8), (2, 6), (3, 9), (3, 7), (4, 10), (4, 8), (5, 11), (5, 9)],
      6) := by decide

example : ¬ PartitionIntoCliquesFeasible
    (network (axis clash) (posts clash) (legs clash) (bars clash)) := fun h => by
  obtain ⟨a, _, ha⟩ := good_clash.feasible_iff.1 (good_clash.layout.sound h)
  obtain ⟨l, hl, h₁⟩ := ha [(0, true)] (by decide)
  obtain ⟨m, hm, h₂⟩ := ha [(0, false)] (by decide)
  obtain rfl := List.mem_singleton.1 hl
  obtain rfl := List.mem_singleton.1 hm
  exact Bool.false_ne_true (h₂.symm.trans h₁)

/-! ### Bitstrings -/

-- One reduction accepts the empty formula and rejects a contradiction and a malformed string.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    partitionIntoCliquesBZeroCPGDec (f (encodeCNF [])) = true ∧
    partitionIntoCliquesBZeroCPGDec (f (encodeCNF [[(5, true)], [(5, false)]])) = false ∧
    partitionIntoCliquesBZeroCPGDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_partitionIntoCliquesBZeroCPG
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · rw [satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPG
