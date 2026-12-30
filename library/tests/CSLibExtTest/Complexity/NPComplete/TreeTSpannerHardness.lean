/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TreeTSpannerHardness
import CSLibExt.Complexity.NPComplete.TreeTSpannerMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for SAT ≤ TREE t-SPANNER (fixed t ≥ 4) -/

namespace MetaMathlibExt.Complexity.NPComplete.TreeTSpanner

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary

example : PolyManyOneRed satDec (treeTSpannerDec 4) :=
  satDec_polyManyOneRed_treeTSpanner 4 (by omega)

example : PolyManyOneRed satDec (treeTSpannerDec 6) :=
  satDec_polyManyOneRed_treeTSpanner 6 (by omega)

example (t : ℕ) (ht : 4 ≤ t) : NPComplete (treeTSpannerDec t) :=
  NPComplete.mk (treeTSpanner_mem_NP t ht)
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      (satDec_polyManyOneRed_treeTSpanner t ht))

-- Check the reduction on a unit positive formula (yes), a contradictory pair of unit clauses (no),
-- the empty formula (yes), an empty clause (no), and a truncated encoding (no) for every t ≥ 4.
example (t : ℕ) (ht : 4 ≤ t) : ∃ r : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime r ∧
    treeTSpannerDec t (r (encodeCNF [[(0, true)]])) = true ∧
    treeTSpannerDec t (r (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    treeTSpannerDec t (r (encodeCNF [])) = true ∧
    treeTSpannerDec t (r (encodeCNF [[]])) = false ∧
    treeTSpannerDec t (r [true]) = false := by
  obtain ⟨r, hpoly, hpres⟩ := satDec_polyManyOneRed_treeTSpanner t ht
  refine ⟨r, hpoly, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hpres, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← hpres, Bool.eq_false_iff]
    intro h
    obtain ⟨_, ha⟩ := (satDec_encodeCNF _).mp h
    simp at ha
  · rw [← hpres, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← hpres, Bool.eq_false_iff]
    intro h
    obtain ⟨_, ha⟩ := (satDec_encodeCNF _).mp h
    simp at ha
  · rw [← hpres]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.TreeTSpanner
