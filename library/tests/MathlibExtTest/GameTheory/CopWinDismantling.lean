/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CopWinDismantling
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic

/-! # Capture, folds, and a board with no legal first fold -/

open Finset SimpleGraph MathlibExt.GameTheory.CopWinDismantling

-- A four-vertex path has no universal starting vertex. The three successive legal folds,
-- each checked on its current board, nevertheless give a winning positional policy.
example : CopWin (pathGraph 4) univ := by
  apply (copWin_iff_dismantlable _ _ univ_nonempty).mpr
  apply Dismantlable.remove (d := 1) (v := 0)
  · unfold Dominates Step; decide
  apply Dismantlable.remove (d := 2) (v := 3)
  · unfold Dominates Step; decide
  apply Dismantlable.remove (d := 2) (v := 1)
  · unfold Dominates Step; decide
  rw [show (((univ : Finset (Fin 4)).erase 0).erase 3).erase 1 = {2} by decide]
  exact .single 2

-- The fourth edge closing the path prevents *every* first fold.
example : ¬ CopWin (cycleGraph 4) univ := by
  have noFold : ∀ d v : Fin 4, ¬ Dominates (cycleGraph 4) univ d v := by
    unfold Dominates Step; decide
  have no (s : Finset (Fin 4)) (h : Dismantlable (cycleGraph 4) s) : s ≠ univ := by
    cases h with
    | single v => intro he; have hc := congrArg Finset.card he; simp at hc
    | remove h _ => intro he; subst_vars; exact noFold _ _ h
  exact fun w => no _ ((copWin_iff_dismantlable _ _ univ_nonempty).mp w) rfl

-- The two tokens alternate endpoints and are never equal before a cop turn. Nevertheless
-- the first cop move already lands on the robber: checking just full rounds would miss this.
example : ∃ x y : ℕ → Bool, IsPlay (⊤ : SimpleGraph Bool) univ (fun _ r => r) true x y ∧
    (∀ t, x t ≠ y t) ∧ x 1 = y 0 := by
  let x (t : ℕ) : Bool := decide (t % 2 = 0)
  let y (t : ℕ) : Bool := !(x t)
  refine ⟨x, y, ⟨rfl, mem_univ _, ?_, ?_⟩, ?_, rfl⟩
  · intro i
    by_cases h : i % 2 = 0
    · have h' : (i + 1) % 2 ≠ 0 := by omega
      simp [x, y, h, h']
    · have h' : (i + 1) % 2 = 0 := by omega
      simp [x, y, h, h']
  · intro i; refine ⟨mem_univ _, ?_⟩
    by_cases e : y i = y (i + 1)
    · exact Or.inl e
    · exact Or.inr e
  · intro t; change x t ≠ !(x t); cases x t <;> decide
