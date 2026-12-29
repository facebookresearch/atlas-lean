/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK14FreeMemNP

/-!
# Tests for INDEPENDENT SET on `K_1,4`-free graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.IndependentSetK14FreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IndependentSetK14Free
open MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet
  (TriangleFreeIndependentSetInstance Graph)

-- All n vertices may be isolated, even when the vertex count is large compared with the input.
example (n : ℕ) (hn : 0 < n) :
    independentSetK14FreeDec (bitEncode ((n, [], n) : TriangleFreeIndependentSetInstance)) =
      true := by
  simp only [independentSetK14FreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp, ?_, hn, le_rfl⟩, Finset.univ, by simp, ?_⟩
  · rintro ⟨g⟩
    have h := g.map_rel_iff.mpr (show (completeBipartiteGraph (Fin 1) (Fin 4)).Adj
      (.inl 0) (.inr 0) by simp)
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h
  · intro a _ b _ _
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]

-- An independent set of size four exists, but the four leaves induce a star with the center.
private abbrev fourStar : TriangleFreeIndependentSetInstance :=
  (5, [(0, 1), (2, 0), (0, 3), (4, 0)], 4)

example : independentSetK14FreeDec (bitEncode fourStar) = false := by
  simp only [independentSetK14FreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  let f : Fin 1 ⊕ Fin 4 → Fin 5 := Sum.elim (fun _ => 0) Fin.succ
  apply hw.2.1
  refine ⟨{ toFun := f, inj' := ?_, map_rel_iff' := ?_ }⟩
  · rintro (i | i) (j | j) <;> simp [f, eq_comm (a := (0 : Fin 5))]
    exact Subsingleton.elim _ _
  · intro i j
    change (Graph fourStar).Adj (f i) (f j) ↔ _
    cases i <;> cases j <;>
      simp [fourStar, Graph, Cslib.Complexity.Karp.edgeGraph, f, SimpleGraph.fromRel,
        eq_comm (a := (0 : Fin 5))] <;> omega

example : independentSetK14FreeDec (bitEncode ((2, [(0, 1), (1, 0)], 1) :
    TriangleFreeIndependentSetInstance)) = false := by
  simp [independentSetK14FreeDec, WellFormed]

example : independentSetK14FreeDec [] = false := rfl

example : independentSetK14FreeDec ∈ Cslib.Complexity.NP := independentSetK14Free_mem_NP

end CSLibExtTest.Complexity.NPComplete.IndependentSetK14FreeMemNP
