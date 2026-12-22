/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeFixedKMemNP
import Mathlib.Tactic.FinCases

/-!
# Testing the fixed degree bound

At bound two, the same verifier must accept a two-leaf star for some short witness and
reject a three-leaf star for all short witnesses. The centre occurs on both sides of edges.
-/

namespace CSLibExtTest.Complexity.NPComplete.DegreeConstrainedSpanningTreeFixedKMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeFixedK
open Cslib.Complexity.Karp (edgeGraph)

private abbrev small : DegreeConstrainedSpanningTreeFixedKInstance := (3, [(1, 0), (0, 2)])
private abbrev large : DegreeConstrainedSpanningTreeFixedKInstance := (4, [(1, 0), (0, 2), (3, 0)])

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode small).length ∧ V (bitEncode small, w)) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode large).length ∧ V (bitEncode large, w) := by
  obtain ⟨p, V, hV, spec⟩ := degreeConstrainedSpanningTreeFixedK_mem_NP 2 le_rfl
  refine ⟨p, V, hV, (spec _).mp ?_, fun h => ?_⟩
  · simp only [degreeConstrainedSpanningTreeFixedKDec, bitDecode_bitEncode, decide_eq_true_eq]
    have wf : WellFormed 2 small := by
      unfold WellFormed MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTree.WellFormed
        withBound small
      decide
    refine ⟨wf, small.2, .refl _, by decide, rfl, ?_, ?_⟩
    · change (edgeGraph 3 small.2).Connected
      have reach (i : Fin 3) : (edgeGraph 3 small.2).Reachable i 0 := by
        fin_cases i
        · rfl
        · exact SimpleGraph.Adj.reachable (by simp [edgeGraph])
        · exact SimpleGraph.Adj.reachable (by simp [edgeGraph])
      exact ⟨fun i j => (reach i).trans (reach j).symm⟩
    · rintro _ _ ⟨D, hd, hl, -⟩
      exact absurd (hl.ge.trans hd.length_le : 3 ≤ 2) (by decide)
  · have ha := (spec _).mpr h
    simp only [degreeConstrainedSpanningTreeFixedKDec, bitDecode_bitEncode, decide_eq_true_eq] at ha
    obtain ⟨_, T, ht, _, hl, _, hdeg⟩ := ha
    have he : T = large.2 := ht.eq_of_length hl
    subst T
    exact hdeg 0 (by decide) ⟨large.2, .refl _, rfl, by decide⟩

end CSLibExtTest.Complexity.NPComplete.DegreeConstrainedSpanningTreeFixedKMemNP
