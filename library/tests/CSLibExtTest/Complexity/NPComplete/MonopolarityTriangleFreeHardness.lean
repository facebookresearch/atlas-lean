/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MonopolarityTriangleFreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests for the SAT reduction to MONOPOLARITY OF TRIANGLE-FREE GRAPHS

Checks the exact theorem type, NP-hardness transfer from SAT via Cook-Levin, and the decision
problem on an undecodable string, a loop, a triangle (monopolar, but not an instance) and an edge.
-/

namespace CSLibExtTest.Complexity.NPComplete.MonopolarityTriangleFreeHardness

open MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFree
open MetaMathlibExt.BitstringEncoding

/-- The exact wanted statement type is proved. -/
example :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec monopolarityTriangleFreeDec :=
  satDec_polyManyOneRed_monopolarityTriangleFree

/-- Composing with Cook-Levin establishes NP-hardness of `monopolarityTriangleFreeDec`. -/
example : Cslib.Complexity.NPHard monopolarityTriangleFreeDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_monopolarityTriangleFree

-- The empty bit string decodes to no instance.
example : monopolarityTriangleFreeDec [] = false := rfl

-- A loop is not a simple edge list.
example : monopolarityTriangleFreeDec
    (bitEncode ((1, [(0, 0)]) : MonopolarityTriangleFreeInstance)) = false := by
  simp only [monopolarityTriangleFreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => (h.1.1.2 (0, 0) (by simp)).2.2.1 rfl

-- A triangle is a clique, hence monopolar, but it is not triangle-free.
example : monopolarityTriangleFreeDec
    (bitEncode ((3, [(0, 1), (1, 2), (0, 2)]) : MonopolarityTriangleFreeInstance)) = false := by
  simp only [monopolarityTriangleFreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  intro h
  refine h.1.2 {0, 1, 2} (SimpleGraph.is3Clique_triple_iff.mpr ⟨?_, ?_, ?_⟩) <;>
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]

-- A single edge is triangle-free, and monopolar with an empty stable set.
example : monopolarityTriangleFreeDec
    (bitEncode ((2, [(0, 1)]) : MonopolarityTriangleFreeInstance)) = true := by
  simp only [monopolarityTriangleFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨by simp, by simp⟩, fun s hs => ?_⟩, ⟨∅, by simp, fun u v huv _ => ?_⟩⟩
  · have h1 := hs.card_eq
    have h2 := s.card_le_univ
    simp only [Fintype.card_fin] at h2
    omega
  · have hab : u.1.1 ≠ v.1.1 := fun h => huv (Subtype.ext (Fin.ext h))
    have hu := u.1.isLt
    have hv := v.1.isLt
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, Graph,
      Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff,
      List.mem_singleton, Prod.mk.injEq]
    omega

end CSLibExtTest.Complexity.NPComplete.MonopolarityTriangleFreeHardness
