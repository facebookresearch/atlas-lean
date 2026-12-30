/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictionsHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.Karp.ColorCorrect

/-!
# Tests for the rook-graph reduction to graph isomorphism with restrictions
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphIsomorphismWithRestrictionsHardness

open MetaMathlibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictions
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp

example : target 0 [] = (0, [], [], []) := by decide

-- One orientation of every row and column edge, and no diagonals.
example : edges 2 = [(0, 1), (0, 2), (1, 3), (2, 3)] := by decide

-- On a board of side six, (0, 1) lies in one band but (0, 2) straddles two.
example : table 6 [(0, 1)] (monochrome 2) =
    [(1, 0), (1, 1), (1, 6), (1, 7), (1, 14), (1, 15), (1, 20), (1, 21),
      (1, 28), (1, 29), (1, 34), (1, 35)] := by decide

-- A repeated source edge repeats restrictions, not graph edges.
example : graphIsomorphismWithRestrictionsDec (bitEncode (target 2 [(0, 1), (0, 1)])) = true := by
  have hb : ∀ e ∈ ([(0, 1), (0, 1)] : List (ℕ × ℕ)), e.1 < 2 ∧ e.2 < 2 ∧ e.1 ≠ e.2 := by decide
  rw [← correct hb, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  exact ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, fun i => if i = 0 then 0 else 1, by
    simp [ColProper]⟩

-- The four-clique used for malformed SAT inputs has no admissible automorphism.
example : graphIsomorphismWithRestrictionsDec
    (bitEncode (target 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) = false := by
  rw [← col3Dec_noCol]
  exact (correct (n := 4) (es := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])
    (by decide)).symm

-- The same polynomial-time map that preserves SAT rejects every undecodable input.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, Cslib.CookLevin.satDec x = graphIsomorphismWithRestrictionsDec (f x)) ∧
    ∀ x, Cslib.CookLevin.decodeCNF x = none →
      graphIsomorphismWithRestrictionsDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_graphIsomorphismWithRestrictions
  exact ⟨f, hf, h, fun x hx => (h x).symm.trans
    (Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none hx)⟩

end CSLibExtTest.Complexity.NPComplete.GraphIsomorphismWithRestrictionsHardness
