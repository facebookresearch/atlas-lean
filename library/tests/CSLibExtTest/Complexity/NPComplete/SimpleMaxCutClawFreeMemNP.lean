/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutClawFreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP

/-!
# Certificates for SIMPLE MAX CUT on claw-free graphs

A single edge suffices even with arbitrarily many isolated vertices. Two representations of
the same edge, on the other hand, must not count as distinct.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutClawFreeMemNP

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete SimpleMaxCutClawFree

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
    (∀ x, simpleMaxCutClawFreeDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true) ∧
    ∀ n : ℕ, 2 ≤ n → ∃ w : List Bool,
      let x := bitEncode ((n, [(0, 1)], 1) : MaxCut.MaxCutInstance)
      w.length ≤ p.eval x.length ∧ V (x, w) = true := by
  obtain ⟨p, V, hV, spec⟩ := simpleMaxCutClawFree_mem_NP
  refine ⟨p, V, hV, spec, fun n hn => (spec _).mp ?_⟩
  classical
  simp only [simpleMaxCutClawFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨?_, ?_, by simp⟩, {0}, ?_, [(0, 1)], List.Sublist.refl _, by simp, by simp⟩
  · simp [MaxCut.WellFormed]; omega
  · rintro ⟨c, a, b, d, _, _, _, hab, _, _, ca, cb, _⟩
    simp [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Fin.ext_iff] at ca cb hab
    omega
  · simp; omega

-- Both [false] and [false, true] decode to 2. The second endpoints are both 0.
example : ∃ t : List Bool → Bool, IsPolyTime t ∧
    (∀ x (E : List (ℕ × ℕ)), bitDecode x = some E → (t x = true ↔ E.Nodup)) ∧
    t (delimit (delimit [false]) ++ delimit (delimit [false, true])) = false ∧
    t (bitEncode ([(2, 0), (0, 2)] : List (ℕ × ℕ))) = true := by
  obtain ⟨t, ht, spec⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
  refine ⟨t, ht, spec, ?_, (spec _ _ (bitDecode_bitEncode _)).mpr (by decide)⟩
  have hd : bitDecode (delimit (delimit [false]) ++ delimit (delimit [false, true])) =
      some ([(2, 0), (2, 0)] : List (ℕ × ℕ)) := by decide
  simpa using (spec _ _ hd)

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutClawFreeMemNP
