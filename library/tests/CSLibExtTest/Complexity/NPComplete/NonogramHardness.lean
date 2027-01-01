/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NonogramHardness
import CSLibExt.Complexity.NPComplete.NonogramMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

/-!
# Tests for the SAT reduction to NONOGRAM
-/

namespace CSLibExtTest.Complexity.NPComplete.NonogramHardness

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.Nonogram

-- Direct type check and NP-completeness assembly with the membership theorem.
example : NPComplete nonogramDec :=
  ⟨nonogram_mem_NP,
    NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_nonogram⟩

-- Boundary SAT inputs: empty formula, empty clause, unit clause, contradiction,
-- and malformed bitstrings without valid framing.
example : ∃ red : List Bool → List Bool, IsPolyTime red ∧
    nonogramDec (red (encodeCNF [])) = true ∧
    nonogramDec (red (encodeCNF [[]])) = false ∧
    nonogramDec (red (encodeCNF [[(0, true)]])) = true ∧
    nonogramDec (red (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    nonogramDec (red []) = false ∧
    nonogramDec (red [true]) = false := by
  obtain ⟨red, hpoly, hpres⟩ := satDec_polyManyOneRed_nonogram
  refine ⟨red, hpoly, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hpres, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => true, fun C hC => absurd hC List.not_mem_nil⟩
  · rw [← hpres, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨val, hval⟩
    obtain ⟨_, _, hmem, _⟩ := hval [] (by simp)
    exact List.not_mem_nil hmem
  · rw [← hpres, DenseSAT.ToBinary.satDec_encodeCNF]
    refine ⟨fun _ => true, fun C hC => ?_⟩
    simp only [List.mem_singleton] at hC
    subst hC
    exact ⟨0, true, by simp, rfl⟩
  · rw [← hpres, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨val, hval⟩
    obtain ⟨v₁, b₁, ha, hsa⟩ := hval [(0, true)] (by simp)
    obtain ⟨v₂, b₂, hb, hsb⟩ := hval [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at ha hb
    obtain ⟨rfl, rfl⟩ := ha
    obtain ⟨rfl, rfl⟩ := hb
    exact Bool.false_ne_true (hsb.symm.trans hsa)
  · rw [← hpres]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl
  · rw [← hpres]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)

-- A 6 x 4 slack-1 nonogram matching the empty-graph reduction shape (V = 1, m = 0)
-- is feasible, with color 0 chosen for the single vertex.
private def singleVertexInstance : NonogramInstance :=
  ([[1, 1], [], [1, 1], [], [1, 1], []], [[1], [1, 1], [1], [1, 1]])

private def singleVertexPicture : List (List Bool) :=
  [[true, false, true, false],
   [false, false, false, false],
   [false, true, false, true],
   [false, false, false, false],
   [false, true, false, true],
   [false, false, false, false]]

example : NonogramFeasible singleVertexInstance := by
  refine ⟨singleVertexPicture, rfl, by decide, ?_, ?_⟩
  · intro r hr
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  · intro c hc
    match c, hc with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl

-- Changing column 2 of that 6 x 4 slack-1 grid to demand two ones while keeping
-- column 0 at one makes it infeasible.
private def contradictorySlackInstance : NonogramInstance :=
  ([[1, 1], [], [1, 1], [], [1, 1], []], [[1], [1, 1], [1, 1], [1, 1]])

example : ¬ NonogramFeasible contradictorySlackInstance := by
  rintro ⟨pic, hlen, hwidth, hrows, hcols⟩
  have hlen6 : pic.length = 6 := hlen
  have h1 : ∀ r < 6, (pic.getD r []).length = 4 := fun r hr => by
    have hm : pic.getD r [] ∈ pic := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    exact hwidth _ hm
  have hrow0 : Runs (pic.getD 0 []) = [1, 1] := hrows 0 (by decide)
  have hrow1 : Runs (pic.getD 1 []) = [] := hrows 1 (by decide)
  have hrow2 : Runs (pic.getD 2 []) = [1, 1] := hrows 2 (by decide)
  have hrow3 : Runs (pic.getD 3 []) = [] := hrows 3 (by decide)
  have hrow4 : Runs (pic.getD 4 []) = [1, 1] := hrows 4 (by decide)
  have hrow5 : Runs (pic.getD 5 []) = [] := hrows 5 (by decide)
  have hcol0 := hcols 0 (by decide)
  have hcol2 := hcols 2 (by decide)
  have hfour : ∀ l : List Bool, l.length = 4 →
      (Runs l = [] → l = [false, false, false, false]) ∧
      (Runs l = [1, 1] →
        l = [true, false, true, false] ∨
        l = [true, false, false, true] ∨
        l = [false, true, false, true]) := by
    intro l hl
    match l with
    | [a, b, c, d] => cases a <;> cases b <;> cases c <;> cases d <;> decide
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hl
  have r1 := (hfour _ (h1 1 (by decide))).1 hrow1
  have r3 := (hfour _ (h1 3 (by decide))).1 hrow3
  have r5 := (hfour _ (h1 5 (by decide))).1 hrow5
  have r0 := (hfour _ (h1 0 (by decide))).2 hrow0
  have r2 := (hfour _ (h1 2 (by decide))).2 hrow2
  have r4 := (hfour _ (h1 4 (by decide))).2 hrow4
  rw [hlen6] at hcol0 hcol2
  change Runs [(pic.getD 0 []).getD 0 false, (pic.getD 1 []).getD 0 false,
      (pic.getD 2 []).getD 0 false, (pic.getD 3 []).getD 0 false,
      (pic.getD 4 []).getD 0 false, (pic.getD 5 []).getD 0 false] = [1] at hcol0
  change Runs [(pic.getD 0 []).getD 2 false, (pic.getD 1 []).getD 2 false,
      (pic.getD 2 []).getD 2 false, (pic.getD 3 []).getD 2 false,
      (pic.getD 4 []).getD 2 false, (pic.getD 5 []).getD 2 false] = [1, 1] at hcol2
  rw [r1, r3, r5] at hcol0 hcol2
  rcases r0 with h0 | h0 | h0 <;> rcases r2 with h2 | h2 | h2 <;> rcases r4 with h4 | h4 | h4 <;>
    rw [h0, h2, h4] at hcol0 hcol2 <;>
    (first
      | exact absurd hcol0 (by decide)
      | exact absurd hcol2 (by decide))

end CSLibExtTest.Complexity.NPComplete.NonogramHardness
