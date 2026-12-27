/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.OptimalBlocksWorldPlanningOptimalBlocksWorldPlanningMemNP

/-!
# Tests for optimal blocks-world planning

A clear block can move from the table onto its neighbour in one move. An initial state in
which a block sits on itself is malformed, even if the goal and move budget stay the same.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace OptimalBlocksWorldPlanningOptimalBlocksWorldPlanningMemNP

open MetaMathlibExt.Complexity.NPComplete.OptimalBlocksWorldPlanning
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private abbrev good : OptimalBlocksWorldPlanningInstance := ([0, 0], [2, 0], 1)
private abbrev cyclic : OptimalBlocksWorldPlanningInstance := ([1, 0], [2, 0], 1)

private theorem good_wellFormed : WellFormed good := by
  have acyclic (s : State 2) (rank : Fin 2 → ℕ)
      (h : ∀ a b, s a = some b → rank b < rank a) (a : Fin 2) :
      ¬ Relation.TransGen (fun x y => s x = some y) a a := by
    have dec {x y} (p : Relation.TransGen (fun x y => s x = some y) x y) : rank y < rank x := by
      induction p with
      | single e => exact h _ _ e
      | tail _ e ih => exact (h _ _ e).trans ih
    exact fun p => (lt_irrefl _) (dec p)
  exact ⟨⟨rfl, by decide, by decide, acyclic _ (fun _ => 0) (by decide)⟩,
    ⟨rfl, by decide, by decide, acyclic _ (fun a => 1 - a.val) (by decide)⟩, by decide⟩

private theorem good_feasible : OptimalBlocksWorldPlanningFeasible good := by
  let g := decodeState 2 [2, 0]
  have move : Move (decodeState 2 [0, 0]) g := by
    refine ⟨0, by unfold Clear; decide, Or.inr ⟨1, by decide, by unfold Clear; decide, ?_⟩⟩
    funext b
    exact (show ∀ b : Fin 2, g b = Function.update (decodeState 2 [0, 0]) 0 (some 1) b
      from by decide) b
  exact ⟨[g], le_rfl, List.isChain_cons_cons.mpr ⟨move, .singleton _⟩, rfl⟩

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
    (∃ w, w.length ≤ p.eval (bitEncode good).length ∧ V (bitEncode good, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode cyclic).length →
      V (bitEncode cyclic, w) = false) := by
  classical
  obtain ⟨p, V, hp, hv⟩ := optimalBlocksWorldPlanning_mem_NP
  have bad : ¬ WellFormed cyclic := fun h => h.1.2.2.2 0 (.single rfl)
  refine ⟨p, V, hp, (hv _).mp ?_, fun w hw => ?_⟩
  · simp [optimalBlocksWorldPlanningDec, good_wellFormed, good_feasible]
  · apply Bool.eq_false_iff.mpr
    intro h
    have hx := (hv _).mpr ⟨w, hw, h⟩
    simp [optimalBlocksWorldPlanningDec, bad] at hx

end OptimalBlocksWorldPlanningOptimalBlocksWorldPlanningMemNP
end CSLibExtTest.Complexity.NPComplete
