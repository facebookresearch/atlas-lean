/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetClawFreeMemNP

/-! # Certificates for DOMINATING SET on claw-free graphs -/

namespace CSLibExtTest.Complexity.NPComplete.DominatingSetClawFreeMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete DominatingSetClawFree

example : dominatingSetClawFreeDec ∈ Cslib.Complexity.NP := dominatingSetClawFree_mem_NP

-- Arbitrarily many isolated vertices fit the full budget. A claw fails the restriction
-- even though its centre alone dominates it.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
    (∀ x, dominatingSetClawFreeDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true) ∧
    (∀ n : ℕ, 0 < n → ∃ w : List Bool,
      let x := bitEncode ((n, [], n) : DominatingSet.DominatingSetInstance)
      w.length ≤ p.eval x.length ∧ V (x, w) = true) ∧
    ¬ ∃ w : List Bool,
      let x := bitEncode ((4, [(0, 1), (2, 0), (0, 3)], 1) : DominatingSet.DominatingSetInstance)
      w.length ≤ p.eval x.length ∧ V (x, w) = true := by
  obtain ⟨p, V, hV, spec⟩ := dominatingSetClawFree_mem_NP
  refine ⟨p, V, hV, spec, fun n hn => (spec _).mp ?_, mt (spec _).mpr ?_⟩
  · simp only [dominatingSetClawFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨⟨by simp [DominatingSet.WellFormed], ?_, hn, le_rfl⟩, Finset.univ, by simp, by simp⟩
    simp [SimpleGraph.IsClawFree, DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj]
  · simp only [dominatingSetClawFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
    rintro ⟨⟨_, hfree, _⟩, _⟩
    apply hfree
    refine ⟨0, 1, 2, 3, ?_⟩
    simp only [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    repeat' apply And.intro
    all_goals decide

end CSLibExtTest.Complexity.NPComplete.DominatingSetClawFreeMemNP
