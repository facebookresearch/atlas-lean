/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityP4BipartiteMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership

/-! # Certificates for 3-colorability of P₄-bipartite graphs -/

namespace CSLibExtTest.Complexity.NPComplete.ThreeColorabilityP4BipartiteMemNP

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete ThreeColorabilityP4Bipartite

example : threeColorabilityP4BipartiteDec ∈ Cslib.Complexity.NP :=
  threeColorabilityP4Bipartite_mem_NP

-- The path itself, with both outer edges presented backwards and arbitrarily many isolates.
-- One side contains 0 and 2, the other side contains every remaining vertex.
private def pathWithIsolates (m : ℕ) : ThreeColorabilityP4BipartiteInstance :=
  (m + 4, [(1, 0), (1, 2), (3, 2)])

private theorem accepts (m : ℕ) :
    threeColorabilityP4BipartiteDec (bitEncode (pathWithIsolates m)) = true := by
  have hok : GraphColoring.Verification.ok (m + 4) 3 [(1, 0), (1, 2), (3, 2)]
      [(1, 0), (1, 0), (1, 0)] = true := by
    simp [GraphColoring.Verification.ok, GraphColoring.Verification.recs,
      GraphColoring.Verification.single, GraphColoring.Verification.allPairs,
      GraphColoring.Verification.pairOk, List.zipWith]
  obtain ⟨hw, hf⟩ := GraphColoring.Verification.sound hok
  simp only [threeColorabilityP4BipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
  have cross (a b : Fin (m + 4))
      (e : (GraphColoring.Graph (withThreeColors (pathWithIsolates m))).Adj a b) :
      ¬ ((a.val = 0 ∨ a.val = 2) ↔ (b.val = 0 ∨ b.val = 2)) := by
    simp [pathWithIsolates, withThreeColors, GraphColoring.Graph,
      Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at e
    simp
    grind
  refine ⟨⟨hw, {v | v.val = 0 ∨ v.val = 2}, ?_, ?_⟩, hf⟩ <;> rintro ⟨f⟩ <;>
    apply cross (f 0).val (f 1).val (f.map_rel_iff.mpr (by decide))
  · exact iff_of_true (f 0).property (f 1).property
  · exact iff_of_false (f 0).property (f 1).property

-- One polynomial bound and verifier work for the entire family and reject an unfinished frame.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∀ m, ∃ w : List Bool, w.length ≤ p.eval (bitEncode (pathWithIsolates m)).length ∧
      R (bitEncode (pathWithIsolates m), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false) := by
  obtain ⟨p, R, hR, spec⟩ := threeColorabilityP4Bipartite_mem_NP
  refine ⟨p, R, hR, fun m => (spec _).mp (accepts m), fun w hw => Bool.eq_false_iff.mpr ?_⟩
  intro h
  have he := (spec [true]).mpr ⟨w, hw, h⟩
  have hd : bitDecode (α := ThreeColorabilityP4BipartiteInstance) [true] = none := rfl
  simp [threeColorabilityP4BipartiteDec, hd] at he

#print axioms threeColorabilityP4Bipartite_mem_NP

end CSLibExtTest.Complexity.NPComplete.ThreeColorabilityP4BipartiteMemNP
