/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KurottoMemNP
import Mathlib.Tactic.FinCases

/-! # KUROTTO: one component touching the same clue twice -/

namespace CSLibExtTest.Complexity.NPComplete.KurottoMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Kurotto

private abbrev puzzle : KurottoInstance :=
  [[(true, true, 3), (false, false, 0)], [(false, false, 0), (false, false, 0)]]

private abbrev black : Set (Fin 2 × Fin 2) := {(0, 1), (1, 1), (1, 0)}

private abbrev corner : Fin 2 × Fin 2 := (0, 0)

-- The diagonal cell is reached through a neighbour; the two neighbours are counted only once.
private theorem three : extending puzzle black corner = black := by
  apply Set.Subset.antisymm
  · rintro q ⟨hq, _⟩
    exact hq
  intro q hq
  refine ⟨hq, ?_⟩
  have right : (grid 2 2).Adj (0, 0) (0, 1) := by
    simp [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
  have down : (grid 2 2).Adj (0, 0) (1, 0) := by
    simp [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
  rcases hq with h | h | h
  · subst q
    exact ⟨_, right, Or.inl rfl, SimpleGraph.Reachable.rfl⟩
  · subst q
    have step : ((grid 2 2).induce black).Adj ⟨(0, 1), by simp [black]⟩
        ⟨(1, 1), by simp [black]⟩ := by
      change (grid 2 2).Adj (0, 1) (1, 1)
      simp [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
    exact ⟨_, right, Or.inl rfl, step.reachable⟩
  · subst q
    exact ⟨_, down, Or.inr (Or.inr rfl), SimpleGraph.Reachable.rfl⟩

private theorem accepted : kurottoDec (bitEncode puzzle) = true := by
  simp only [kurottoDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, black, ?_, ?_⟩
  · rintro p (rfl | rfl | rfl) <;> rfl
  · rintro ⟨a, b⟩
    change Fin 2 at a b
    fin_cases a <;> fin_cases b
    · intro _ _
      change (extending puzzle black corner).ncard = 3
      rw [three]
      change Set.ncard black = 3
      simp [black, Set.ncard_insert_of_notMem]
    all_goals intro h; cases h

-- The same verifier has a short accepting witness here and none for an undecodable word.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode puzzle).length ∧
      R (bitEncode puzzle, w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval 1 ∧ R ([true], w) = true := by
  obtain ⟨p, R, hp, spec⟩ := kurotto_mem_NP
  refine ⟨p, R, hp, (spec _).mp accepted, fun h => ?_⟩
  have bad : kurottoDec [true] = false := rfl
  exact Bool.false_ne_true (bad.symm.trans ((spec [true]).mpr h))

end CSLibExtTest.Complexity.NPComplete.KurottoMemNP
