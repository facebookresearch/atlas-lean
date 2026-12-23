/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.ReversibleAcyclicOrientation

/-! # Tests for acyclic orientations robust under one reversal -/

namespace MathlibExtTest.Combinatorics.SimpleGraph.ReversibleAcyclicOrientation

open MathlibExt.GraphTheory.ReversibleAcyclicOrientationGirthErdosProblem1006Wanted

/-- Erdős Problem 1006, with its definitions unfolded: some finite graph of girth greater than `4`
has no acyclic orientation that stays acyclic after reversing any single arc. -/
example : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), 4 < G.egirth ∧
    ¬∃ o : V → V → Prop,
      ((∀ u v, o u v → G.Adj u v) ∧ ∀ u v, G.Adj u v → (o u v ↔ ¬o v u)) ∧
      (∀ v, ¬Relation.TransGen o v v) ∧
      ∀ u v, o u v → ∀ x, ¬Relation.TransGen
        (fun a b ↦ (o a b ∧ ¬(a = u ∧ b = v)) ∨ (a = v ∧ b = u)) x x := by
  by_contra h
  refine girthFiveReversibleAcyclicOrientation_refuted fun V hV G hG ↦ ?_
  by_contra hno
  exact h ⟨V, hV, G, hG, hno⟩

/-- The empty orientation of a graph without edges is acyclic. -/
example : IsAcyclicRel (fun _ _ : Fin 3 ↦ False) := by
  intro v hv
  induction hv with
  | single h => exact h
  | tail _ h _ => exact h

end MathlibExtTest.Combinatorics.SimpleGraph.ReversibleAcyclicOrientation
