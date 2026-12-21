/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingBipartiteMemNP

/-!
# Testing NP membership for induced matching on bipartite graphs

For two disjoint edges, a short witness exists at the exact bound, even when the bound uses a
noncanonical binary encoding. No short witness can certify three edges by repeating one.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumInducedMatchingBipartiteMemNP

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete MaximumInducedMatchingBipartite

private abbrev edges : List (ℕ × ℕ) := [(0, 2), (1, 3)]

-- `[false]` and `[false, true]` both decode to two.
private def two := delimit (bitEncode (4 : ℕ)) ++ (delimit (bitEncode edges) ++ [false])

private def three :=
  bitEncode ((4, edges, 3) : MaximumInducedMatching.MaximumInducedMatchingInstance)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
    (∀ x, maximumInducedMatchingBipartiteDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval two.length ∧ R (two, w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval three.length ∧ R (three, w) = true := by
  obtain ⟨p, R, hp, hR⟩ := maximumInducedMatchingBipartite_mem_NP
  refine ⟨p, R, hp, hR, (hR two).mp ?_, fun h => ?_⟩
  · have hd : bitDecode (α := MaximumInducedMatching.MaximumInducedMatchingInstance) two =
        some (4, edges, 2) := by decide
    simp only [maximumInducedMatchingBipartiteDec, hd, decide_eq_true_eq]
    refine ⟨⟨by unfold MaximumInducedMatching.WellFormed; decide, ?_, by decide⟩,
      edges, List.Sublist.refl _, le_rfl, by decide, by decide⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v.val < 2 then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    simp [Cslib.Complexity.Karp.edgeGraph, edges] at huv
    grind
  · have ht := (hR three).mpr h
    simp only [three, maximumInducedMatchingBipartiteDec, bitDecode_bitEncode,
      decide_eq_true_eq] at ht
    obtain ⟨-, M, hM, hlen, -⟩ := ht
    exact absurd (hlen.trans hM.length_le) (by decide)

end CSLibExtTest.Complexity.NPComplete.MaximumInducedMatchingBipartiteMemNP
