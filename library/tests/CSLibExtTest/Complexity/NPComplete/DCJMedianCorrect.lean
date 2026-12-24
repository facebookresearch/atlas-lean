/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.DCJMedian.Col3Correct

namespace MetaMathlibExt.Complexity.NPComplete.DCJMedian.CorrectTest

open MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal
open Cslib.Complexity.Karp

-- Empty graph (n = 0, no edges) is trivially 3-colorable, so its DCJ median instance is feasible.
example : WellFormed (colInstance 0 []) ∧ DCJMedianFeasible (colInstance 0 []) := by
  have hspec := colInstance_spec 0 [] (by intro x hx; cases hx)
  refine ⟨hspec.1, hspec.2.2 ?_⟩
  exact ⟨SimpleGraph.Coloring.mk (fun v => Fin.elim0 v) (fun {v} => Fin.elim0 v)⟩

-- Complete graph K_3 is 3-colorable, so its DCJ median instance is feasible.
example :
    let es : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 2)]
    WellFormed (colInstance 3 es) ∧ DCJMedianFeasible (colInstance 3 es) := by
  intro es
  have hb : ∀ x ∈ es, x.1 < 3 ∧ x.2 < 3 ∧ x.1 ≠ x.2 := by decide
  have hspec := colInstance_spec 3 es hb
  refine ⟨hspec.1, hspec.2.2 ?_⟩
  exact ⟨SimpleGraph.Coloring.mk (fun v => v) (fun {v w} hadj => hadj.1)⟩

-- Complete graph K_4 is not 3-colorable, so its DCJ median instance is infeasible.
example :
    let es : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    WellFormed (colInstance 4 es) ∧ ¬ DCJMedianFeasible (colInstance 4 es) := by
  intro es
  have hb : ∀ x ∈ es, x.1 < 4 ∧ x.2 < 4 ∧ x.1 ≠ x.2 := by decide
  have hspec := colInstance_spec 4 es hb
  refine ⟨hspec.1, fun hf => ?_⟩
  obtain ⟨col⟩ := hspec.2.1 hf
  have hadj : ∀ (a b : Fin 4), a.val < b.val → (edgeGraph 4 es).Adj a b := by
    intro a b hlt
    refine ⟨fun h => by omega, ?_⟩
    left
    fin_cases a <;> fin_cases b <;> simp_all [es]
  have h01 : col 0 ≠ col 1 := col.valid (hadj 0 1 (by decide))
  have h02 : col 0 ≠ col 2 := col.valid (hadj 0 2 (by decide))
  have h03 : col 0 ≠ col 3 := col.valid (hadj 0 3 (by decide))
  have h12 : col 1 ≠ col 2 := col.valid (hadj 1 2 (by decide))
  have h13 : col 1 ≠ col 3 := col.valid (hadj 1 3 (by decide))
  have h23 : col 2 ≠ col 3 := col.valid (hadj 2 3 (by decide))
  generalize col 0 = c0 at h01 h02 h03
  generalize col 1 = c1 at h01 h12 h13
  generalize col 2 = c2 at h02 h12 h23
  generalize col 3 = c3 at h03 h13 h23
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> simp_all

-- Duplicate and reversed edges are accepted cleanly by `colInstance_spec`.
example :
    let es : List (ℕ × ℕ) := [(0, 1), (1, 0), (0, 1)]
    WellFormed (colInstance 2 es) ∧ DCJMedianFeasible (colInstance 2 es) := by
  intro es
  have hb : ∀ x ∈ es, x.1 < 2 ∧ x.2 < 2 ∧ x.1 ≠ x.2 := by decide
  have hspec := colInstance_spec 2 es hb
  refine ⟨hspec.1, hspec.2.2 ?_⟩
  exact ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val, by omega⟩)
    (fun {v w} hadj h => hadj.1 (Fin.ext (by simpa using congrArg Fin.val h)))⟩

-- Isolated vertices (`n = 2`, no edges) are 3-colorable, so the DCJ median instance is feasible.
example : WellFormed (colInstance 2 []) ∧ DCJMedianFeasible (colInstance 2 []) := by
  have hspec := colInstance_spec 2 [] (by intro x hx; cases hx)
  refine ⟨hspec.1, hspec.2.2 ?_⟩
  exact ⟨SimpleGraph.Coloring.mk (fun _ => 0) (fun {v w} hadj => by
    rcases hadj.2 with h | h <;> cases h)⟩

end MetaMathlibExt.Complexity.NPComplete.DCJMedian.CorrectTest
