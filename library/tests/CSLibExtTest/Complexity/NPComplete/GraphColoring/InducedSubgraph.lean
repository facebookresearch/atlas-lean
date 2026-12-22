/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph

/-! # Tests of the fixed induced-subgraph test -/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoring

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

-- The pattern may be empty: no vertex choices are needed, even on an empty edge list.
example : ∃ t : List Bool → Bool, IsPolyTime t ∧ ∀ i : GraphColoringInstance,
    WellFormed i → t (bitEncode i) = true := by
  obtain ⟨t, ht, h⟩ := exists_isPolyTime_isIndContained (⊥ : SimpleGraph Empty) (fun a => a.elim)
  refine ⟨t, ht, fun i hw => (h _ i (bitDecode_bitEncode i) hw).mpr ?_⟩
  exact ⟨⟨⟨Empty.elim, fun a => a.elim⟩, fun {a} => a.elim⟩⟩

-- A nonempty pattern with no isolated vertices cannot occur when the edge list is empty,
-- no matter how large the binary vertex count is.
example : ∃ t : List Bool → Bool, IsPolyTime t ∧
    (∀ n k : ℕ, t (bitEncode ((n, [], k) : GraphColoringInstance)) = false) ∧
    t (bitEncode ((2, [(1, 0)], 1) : GraphColoringInstance)) = true := by
  obtain ⟨t, ht, h⟩ := exists_isPolyTime_isIndContained (⊤ : SimpleGraph (Fin 2))
    (fun a => by simpa using exists_ne a |>.imp fun _ h => h.symm)
  refine ⟨t, ht, ?_, ?_⟩
  · intro n k
    refine Bool.eq_false_iff.mpr fun ht' => ?_
    obtain ⟨g⟩ := (h _ (n, [], k) (bitDecode_bitEncode _) (by simp [WellFormed])).mp ht'
    have he := g.map_rel_iff.mpr ((SimpleGraph.top_adj (0 : Fin 2) 1).mpr (by decide))
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at he
  · apply (h _ (2, [(1, 0)], 1) (bitDecode_bitEncode _) (by simp [WellFormed])).mpr
    have hg : Graph (2, [(1, 0)], 1) = ⊤ := by
      ext u v
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
        SimpleGraph.top_adj]
      fin_cases u <;> fin_cases v <;> decide
    rw [hg]

#print axioms exists_isPolyTime_isIndContained

end MetaMathlibExt.Complexity.NPComplete.GraphColoring
