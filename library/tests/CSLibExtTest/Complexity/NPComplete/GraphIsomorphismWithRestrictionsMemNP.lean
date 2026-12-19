/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictionsMemNP

/-!
# Sparse witnesses for graph isomorphism with restrictions

An isolated vertex can still be restricted. Test both outcomes, including repeated
restrictions, and check that duplicate edges are detected by value rather than by code.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphIsomorphismWithRestrictionsMemNP

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete GraphIsomorphismWithRestrictions

private abbrev sparse : GraphIsomorphismWithRestrictionsInstance :=
  (2 ^ 80, [], [], [(0, 0), (0, 0)])

private abbrev blocked : GraphIsomorphismWithRestrictionsInstance := (1, [], [], [(0, 0)])

private theorem sparse_yes : graphIsomorphismWithRestrictionsDec (bitEncode sparse) = true := by
  simp only [graphIsomorphismWithRestrictionsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed sparse; decide, ⟨Equiv.swap 0 1, ?_⟩, ?_⟩
  · intro u v
    simp [Graph₁, Graph₂, sparse, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel]
  · intro u
    change (u.val, (Equiv.swap (0 : Fin (2 ^ 80)) 1 u).val) ∉ [(0, 0), (0, 0)]
    by_cases hu : u.val = 0
    · have he : u = 0 := Fin.ext hu
      rw [he, Equiv.swap_apply_left]
      decide
    · simp [hu]

private theorem blocked_no : graphIsomorphismWithRestrictionsDec (bitEncode blocked) = false := by
  have hn : ¬GraphIsomorphismWithRestrictionsFeasible blocked := by
    rintro ⟨π, hπ⟩
    have he : π 0 = 0 := Subsingleton.elim (α := Fin 1) _ _
    apply hπ 0
    rw [he]
    decide
  simp [graphIsomorphismWithRestrictionsDec, bitDecode_bitEncode, hn]

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool), IsPolyTime v ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode sparse).length ∧
      v (bitEncode sparse, w) = true) ∧
    ¬∃ w : List Bool, w.length ≤ p.eval (bitEncode blocked).length ∧
      v (bitEncode blocked, w) = true := by
  obtain ⟨p, v, hv, he⟩ := graphIsomorphismWithRestrictions_mem_NP
  refine ⟨p, v, hv, (he _).mp sparse_yes, ?_⟩
  rw [← he, blocked_no]
  decide

-- The two different raw encodings of the second endpoint both decode to two.
private def repeatedEdge : List Bool :=
  let edges := delimit (delimit [] ++ [false]) ++ delimit (delimit [] ++ [false, true])
  delimit [true, true] ++ (delimit edges ++ delimit (bitEncode ([(0, 2)] : List (ℕ × ℕ))))

example : graphIsomorphismWithRestrictionsDec repeatedEdge = false := by
  let i : GraphIsomorphismWithRestrictionsInstance := (3, [(0, 2), (0, 2)], [(0, 2)], [])
  have hd : bitDecode repeatedEdge = some i := by unfold i repeatedEdge; decide
  have hw : ¬ WellFormed i := by unfold WellFormed i; decide
  simp [graphIsomorphismWithRestrictionsDec, hd, hw]

end CSLibExtTest.Complexity.NPComplete.GraphIsomorphismWithRestrictionsMemNP
