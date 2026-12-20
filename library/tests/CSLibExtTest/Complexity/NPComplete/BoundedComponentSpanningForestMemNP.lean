/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForestMemNP

/-!
# Tests for BOUNDED COMPONENT SPANNING FOREST membership

Two vertices of weights zero and seven fit exactly in one block. The edge between them
is necessary, even though one vertex weighs nothing.
-/

namespace CSLibExtTest.Complexity.NPComplete.BoundedComponentSpanningForestMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForest

private abbrev two (E : List (ℕ × ℕ)) : BoundedComponentSpanningForestInstance :=
  (2, E, [0, 7], 1, 7)

private theorem joined : boundedComponentSpanningForestDec (bitEncode (two [(1, 0)])) = true := by
  simp only [boundedComponentSpanningForestDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, 1, le_rfl, fun _ => 0,
    fun j => ⟨0, Subsingleton.elim _ _⟩, fun j => ⟨?_, ?_⟩⟩
  · rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨0, Subsingleton.elim (0 : Fin 1) j⟩⟩⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    fin_cases u <;> fin_cases v
    all_goals first | rfl | exact SimpleGraph.Adj.reachable (by
      simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  · fin_cases j; decide

private theorem isolated : boundedComponentSpanningForestDec (bitEncode (two [])) = false := by
  simp only [boundedComponentSpanningForestDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, k, hk, c, -, hc⟩
  change k ≤ 1 at hk
  have he : c 1 = c 0 := Fin.ext (by omega)
  have hr := (hc (c 0)).1.preconnected ⟨0, rfl⟩ ⟨1, he⟩
  have hg : Graph (two []) = ⊥ := by ext; simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h : (Graph (two [])).Reachable 0 1 := hr.map (SimpleGraph.Embedding.induce _).toHom
  rw [hg, SimpleGraph.reachable_bot] at h
  exact (by decide : (0 : Fin 2) ≠ 1) h

-- The same polynomial-time verifier works for both graphs and for a truncated encoding.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (two [(1, 0)])).length ∧
      R (bitEncode (two [(1, 0)]), w) = true) ∧
    ∀ x ∈ [bitEncode (two []), [true]], ¬ ∃ w : List Bool,
      w.length ≤ p.eval x.length ∧ R (x, w) = true := by
  obtain ⟨p, R, hR, h⟩ := boundedComponentSpanningForest_mem_NP
  refine ⟨p, R, hR, (h _).mp joined, fun x hx => ?_⟩
  rw [← h]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · simp [isolated]
  · decide

end CSLibExtTest.Complexity.NPComplete.BoundedComponentSpanningForestMemNP
