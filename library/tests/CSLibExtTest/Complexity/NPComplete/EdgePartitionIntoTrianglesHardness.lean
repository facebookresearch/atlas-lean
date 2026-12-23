/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesHardness
import CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.Karp.ColorCorrect

/-!
# Tests for the reduction of SAT to EDGE PARTITION INTO TRIANGLES
-/

namespace MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTriangles

open BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp Cslib.CookLevin

-- NP membership and the reduction concern the same decision problem.
example : NPComplete edgePartitionIntoTrianglesDec :=
  NPComplete.mk edgePartitionIntoTriangles_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_edgePartitionIntoTriangles)

-- The satisfiable formulas go to yes-instances. The other formulas and the bit strings that encode
-- no formula go to no-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ φ : CNF, edgePartitionIntoTrianglesDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
      ∀ x ∉ Set.range encodeCNF, edgePartitionIntoTrianglesDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_edgePartitionIntoTriangles
  refine ⟨f, hf, fun φ => ?_, fun x hx => ?_⟩ <;> rw [← h]
  · have sat : encodeCNF φ ∈ SATLang ↔ CNFSat φ :=
      ⟨fun ⟨_, hψ, hs⟩ => encodeCNF_injective hψ ▸ hs, fun hs => ⟨φ, rfl, hs⟩⟩
    simp [satDec, sat]
  · exact ite_eq_right fun ⟨φ, hφ, _⟩ => hx ⟨φ, hφ⟩

-- The target graph of a triangle can be partitioned, and so can that of a single vertex, which has
-- no source edge.
example : edgePartitionIntoTrianglesDec
    (bitEncode (triangleInstance 3 [(0, 1), (1, 2), (0, 2)])) = true := by
  rw [dec_triangleInstance (by simp), colorable_iff_exists_colProper (by simp)]
  exact ⟨fun v => Fin.ofNat 3 v, by unfold ColProper; decide⟩

example : edgePartitionIntoTrianglesDec (bitEncode (triangleInstance 1 [])) = true := by
  rw [dec_triangleInstance (by simp), colorable_iff_exists_colProper (by simp)]
  exact ⟨fun _ => 0, by simp [ColProper]⟩

-- The target graph of the complete graph on four vertices cannot.
example : edgePartitionIntoTrianglesDec
    (bitEncode (triangleInstance 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) = false := by
  rw [Bool.eq_false_iff, ne_eq, dec_triangleInstance (by simp)]
  exact not_colorable_noCol

-- The target graph of a single vertex has two levels: 27 edges at level `0`, nine at level `1` and
-- 18 between them.
example : (triangleInstance 1 []).1 = 18 ∧ (triangleInstance 1 []).2.length = 27 + 9 + 18 := by
  decide +kernel

-- The number of vertices is cut off at twice the length of the bit string.
example : build ([true], 5, [], 3) = triangleInstance 2 [] := rfl

example : build ([true, true, true], 5, [(0, 1)], 3) = triangleInstance 5 [(0, 1)] := rfl

end MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTriangles
