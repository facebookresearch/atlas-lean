/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.PaddedVariableOrderDeBruijn

import Mathlib.Data.Finset.Max

/-!
# Tests for sentinel-padded variable-order BOSS navigation

A sorted order-two matrix over `$ < 1 < 2` has the start chain `$ $ 1`, `$ 1 1`,
the terminal row `2 2 $`, and both a branching node and repeated lower-order
edges. The complete padding is proved, not posited as a test axiom.
-/

open WantedExt.Biology.VariableOrderDeBruijnWanted
open Cslib.Bioinformatics.Assembly.VariableOrderDeBruijn (lastchar shorter)

private abbrev Letter := Fin 3

private def rows : List (List Letter) :=
  [[0, 0, 1], [0, 1, 1], [1, 1, 2], [2, 1, 2], [1, 2, 1], [1, 2, 2], [2, 2, 0]]

private def choose (s : Finset (List Letter)) : Option (List Letter) :=
  if h : s.Nonempty then some (s.min' h) else none

private theorem choose_spec (s : Finset (List Letter)) :
    (choose s = none ↔ s = ∅) ∧ ∀ u, choose s = some u → u ∈ s := by
  unfold choose
  split
  · rename_i h
    exact ⟨by simp [h.ne_empty], fun u hu => Option.some.inj hu ▸ Finset.min'_mem _ _⟩
  · rename_i h
    exact ⟨by simp [Finset.not_nonempty_iff_eq_empty.mp h], fun _ hu => nomatch hu⟩

private theorem start (w : List Letter) (hw : w = [0, 0, 1] ∨ w = [0, 1, 1]) :
    IsStartDummy 2 0 rows w := by
  refine ⟨[1, 1], by decide, by decide, ⟨[1, 1, 2], by decide, rfl⟩, ?_, ?_⟩
  · rcases hw with rfl | rfl
    · exact ⟨1, by decide, by decide, rfl⟩
    · exact ⟨2, by decide, by decide, rfl⟩
  · intro j hj hjK
    have he : j = 1 ∨ j = 2 := by omega
    rcases he with rfl | rfl <;> decide

private theorem padded : SentinelPadding 2 0 rows := by
  refine ⟨by decide, by decide, ?_⟩
  intro w hw hs
  have h : w = [0, 0, 1] ∨ w = [0, 1, 1] ∨ w = [2, 2, 0] := by
    have htest : ∀ w ∈ rows, (0 : Letter) ∈ w →
        w = [0, 0, 1] ∨ w = [0, 1, 1] ∨ w = [2, 2, 0] := by decide
    exact htest w hw hs
  rcases h with h | h | rfl
  · exact Or.inl (start w (Or.inl h))
  · exact Or.inl (start w (Or.inr h))
  · exact Or.inr (by decide)

/-- The first start row's target contains a sentinel; the chain supplies it anyway. -/
example : ∃ z ∈ rows, z.dropLast = [0, 1] :=
  padded.target (w := [0, 0, 1]) (by decide) (by decide)

/-- A non-root start node gets its predecessor from the previous row of the same chain. -/
example : ∃ z ∈ rows, z.tail = [0, 1] ∧ z.getLast? = some 1 :=
  padded.source (w := [0, 1, 1]) (by decide) (by decide) (by decide)

/-- Terminal rows are represented, but do not contribute a sentinel edge even after truncation. -/
example : [2, 2] ∈ nodes 2 rows 2 := by decide

/-- At order one, the two rows of `1 2` and the terminal row of `2 2` share one interval. -/
example : IsNodeInterval rows [2] 4 7 := by
  unfold IsNodeInterval
  decide

example : forward 2 0 rows [2] 0 = none := by simp [forward, HasOutEdge]

/-- The terminal node can be reached by the real transition from `1 2` on `2`. -/
example : forward 2 0 rows [1, 2] 2 = some [2, 2] := by
  have h : HasOutEdge 2 0 rows [1, 2] 2 := by
    unfold HasOutEdge
    decide
  simp [forward, h, shorter, List.rtake]

example : forward 2 0 rows [0] 2 = none := by
  have h : ¬ HasOutEdge 2 0 rows [0] 2 := by
    unfold HasOutEdge
    decide
  simp [forward, h]

/-- Keep both predecessor labels while counting the repeated lower-order edge only once. -/
example : backward 2 0 rows [2] = {[1], [2]} := by decide

example : backward 2 0 rows [0] = ∅ := by decide

example : backward 2 0 rows [] = {[]} := by decide

example : lastchar ([] : List Letter) = none := rfl

example : maxlen 2 0 rows choose [0] (some 2) = none := by
  have he : ¬ ∃ v ∈ longer 2 rows [0] 2, HasOutEdge 2 0 rows v 2 := by
    unfold HasOutEdge
    decide
  classical
  unfold maxlen
  apply (choose_spec _).1.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  exact he ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩

/-- Removing a terminal row loses an ordinary target, even though `$` itself is not an edge. -/
example : ¬ SentinelPadding 2 (0 : Letter)
    [[0, 0, 1], [0, 1, 1], [1, 1, 2], [2, 1, 2], [1, 2, 1], [1, 2, 2]] := by
  intro h
  have hclosed := h.target (w := [1, 2, 2]) (by decide) (by decide)
  exact (by decide : ¬ ∃ z ∈ ([[0, 0, 1], [0, 1, 1], [1, 1, 2], [2, 1, 2],
    [1, 2, 1], [1, 2, 2]] : List (List Letter)), z.dropLast = [2, 2]) hclosed

/-- Dropping the first start dummy leaves an intermediate source without incoming support. -/
example : ¬ SentinelPadding 2 (0 : Letter)
    [[0, 1, 1], [1, 1, 2], [2, 1, 2], [1, 2, 1], [1, 2, 2], [2, 2, 0]] := by
  intro h
  have hs := h.source (w := [0, 1, 1]) (by decide) (by decide : (1 : Letter) ≠ 0) (by decide)
  exact (by decide : ¬ ∃ z ∈ ([[0, 1, 1], [1, 1, 2], [2, 1, 2], [1, 2, 1], [1, 2, 2],
    [2, 2, 0]] : List (List Letter)), z.tail = [0, 1] ∧ z.getLast? = some 1) hs

/-- Terminals may not coexist with ordinary rows at the same maximum-order source. -/
example : ¬ TerminalUnique (0 : Letter) [[2, 2, 0], [2, 2, 1]] := by
  unfold TerminalUnique
  decide

private theorem rows_sorted : rows.Pairwise RowLE := by
  unfold RowLE
  decide

private theorem rows_terminal : TerminalUnique (0 : Letter) rows := by
  unfold TerminalUnique
  decide

/-- Instantiate the complete theorem on the padded input, including its zero-order branch. -/
example : backward 2 0 rows [] =
    (longer 2 rows [] (0 + 1)).biUnion fun u =>
      match maxlen 2 0 rows choose u none with
      | none => ∅
      | some w => (backward 2 0 rows w).image fun p => shorter p 0 := by
  have h := variableOrder_navigation_reduction 2 2 (0 : Letter) rows choose
    (by decide) (by decide) (by decide) (by decide) (by decide) rows_sorted padded
    rows_terminal choose_spec
  convert (h.2.2 0 (by decide) [] (by decide)).2.2 using 1
  ext v
  simp only [Finset.mem_biUnion]
  apply exists_congr
  intro u
  apply and_congr_right
  intro _
  cases maxlen 2 0 rows choose u none <;> simp
