/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Gadgets.Iff
import Mathlib.Tactic.FinCases

/-!
# Tests for the formula graph

The edge cases are the formula without clauses, an empty clause, clauses with fewer than three
literals, and a clause with four literals, of which the graph reads only three.
-/

namespace CSLibExtTest.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Gadgets

open Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition
open Internal.Gadget

example : Admissible (Bphi []) (guardedPhi []) :=
  (admissible_Bphi_iff [] rfl).mpr ⟨fun _ => false, by simp⟩

example : ¬ Admissible (Bphi [[]]) (guardedPhi [[]]) := fun h => by
  obtain ⟨v, hv⟩ := (admissible_Bphi_iff [[]] rfl).mp h
  simp at hv

example : Admissible (Bphi [[(0, true)], [(0, false), (1, true)]])
    (guardedPhi [[(0, true)], [(0, false), (1, true)]]) :=
  (admissible_Bphi_iff _ rfl).mpr ⟨fun _ => true, by simp⟩

private abbrev contradiction : CNF := [[(0, true), (0, true), (0, true)], [(0, false)]]

private theorem not_admissible_contradiction :
    ¬ Admissible (Bphi contradiction) (guardedPhi contradiction) := fun h => by
  obtain ⟨v, hv⟩ := (admissible_Bphi_iff contradiction rfl).mp h
  simp [contradiction] at hv

-- The fourth literal satisfies the first clause, but the graph is that of `contradiction`. So
-- `admissible_Bphi_iff` needs its bound on the length of clauses.
private abbrev long : CNF := [[(0, true), (0, true), (0, true), (1, true)], [(0, false)]]

example : CNFSat long ∧ ¬ Admissible (Bphi long) (guardedPhi long) := by
  refine ⟨⟨fun x => x == 1, by simp [long]⟩, fun h => not_admissible_contradiction ?_⟩
  have e : @Eq (Occ 2 → ℕ × Bool) (literal long) (literal contradiction) := by
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  have h₁ : @Eq (SimpleGraph (A 2 ⊕ U 2)) (Bphi long) (Bphi contradiction) := by
    refine SimpleGraph.ext (funext₂ fun v w => ?_)
    rcases v with a | u <;> rcases w with b | v
    · rfl
    · exact congrArg (fun l => a ∈ neighbors l v) e
    · exact congrArg (fun l => b ∈ neighbors l u) e
    · rfl
  have h₂ : @Eq (A 2 ⊕ U 2 → Prop) (guardedPhi long) (guardedPhi contradiction) :=
    funext fun v => by cases v <;> rfl
  exact Eq.mp (congrArg₂ (@Admissible (A 2 ⊕ U 2)) h₁ h₂) h

end CSLibExtTest.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Gadgets
