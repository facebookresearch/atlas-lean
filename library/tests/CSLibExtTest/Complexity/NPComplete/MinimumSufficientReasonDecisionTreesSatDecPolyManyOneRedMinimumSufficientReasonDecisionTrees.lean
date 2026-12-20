/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumSufficientReasonDecisionTreesSatDecPolyManyOneRedMinimumSufficientReasonDecisionTrees
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.Basic

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSufficientReasonDecisionTrees

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open StatMech.OSSS

/-- The reduction from SAT, as stated. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    minimumSufficientReasonDecisionTreesDec :=
  satDec_polyManyOneRed_minimumSufficientReasonDecisionTrees

/-- The reduction gives a polynomial-time map that sends satisfiable formulas exactly to
yes-instances. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.satDec x = true ↔
      minimumSufficientReasonDecisionTreesDec (f x) = true := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_minimumSufficientReasonDecisionTrees
  exact ⟨f, hf, fun x => by rw [he]⟩

/-- With the Cook–Levin theorem, the problem is NP-hard: every problem in NP reduces to it. -/
theorem npHard : Cslib.Complexity.NPHard minimumSufficientReasonDecisionTreesDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_minimumSufficientReasonDecisionTrees

/-- In particular VERTEX COVER, the source of the tree construction, reduces to it. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.Complexity.Karp.vertexCoverDec
    minimumSufficientReasonDecisionTreesDec :=
  npHard _ Cslib.Complexity.Karp.vertexCoverDec_mem_NP

/-- The tree the reduction builds for the single edge `{0, 1}`: query `0`; on `1` answer false
exactly when `1` is also `1`; on `0` query `1` and answer true either way. -/
private abbrev edgeToks : List (Bool × ℕ) :=
  [(true, 0), (true, 1), (false, 0), (false, 1), (true, 1), (false, 1), (false, 1)]

/-- The tree read from the edge tokens with `x = 00`. -/
private theorem tree_edge (k : ℕ) :
    tree ((edgeToks, [false, false], k) : MinimumSufficientReasonDecisionTreesInstance) =
      .node 0 (.node 1 (.leaf false) (.leaf true)) (.node 1 (.leaf true) (.leaf true)) := rfl

/-- The token list parses to one free tree. -/
private theorem wf_edge (k : ℕ) :
    WellFormed ((edgeToks, [false, false], k) : MinimumSufficientReasonDecisionTreesInstance) := by
  refine ⟨rfl, ?_⟩
  rw [tree_edge]
  simp [IsFree, features]

/-- The vertex cover `{0}` of the edge is a sufficient reason of size `1` for `x = 00`. -/
example :
    minimumSufficientReasonDecisionTreesDec
        (bitEncode ((edgeToks, [false, false], 1) : MinimumSufficientReasonDecisionTreesInstance)) =
          true := by
  simp only [minimumSufficientReasonDecisionTreesDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨wf_edge 1, {0}, le_rfl, ?_⟩
  rw [tree_edge]
  decide

/-- The edge has no vertex cover of size `0`, and indeed setting both features to `1` changes the
answer, so the bound `0` fails. -/
example :
    minimumSufficientReasonDecisionTreesDec
        (bitEncode ((edgeToks, [false, false], 0) : MinimumSufficientReasonDecisionTreesInstance)) =
          false := by
  simp only [minimumSufficientReasonDecisionTreesDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hS, hsuf⟩
  have h0 : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
  subst h0
  have h := hsuf (fun _ => true) (by simp)
  rw [tree_edge] at h
  exact absurd h (by decide)

end MetaMathlibExt.Complexity.NPComplete.MinimumSufficientReasonDecisionTrees
