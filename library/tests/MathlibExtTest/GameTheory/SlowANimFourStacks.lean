/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SlowANimFourStacks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Tests for four-stack Slow {1, 2}-Nim -/

open MetaMathlibExt

private theorem zero_isP : SlowANimIsP {1, 2} (fun _ : Fin 4 => 0) := by
  apply (slowANimIsP_one_two_iff _).mpr
  intro q hq
  simp at hq

-- With three single-token stacks, any legal move leaves one or two such stacks.
-- The next player can always clear them in one move.
private theorem zero_one_one_one_isP :
    SlowANimIsP {1, 2} (![0, 1, 1, 1] : Fin 4 → ℕ) := by
  apply (slowANimIsP_one_two_iff _).mpr
  intro q hq hP
  apply (slowANimIsP_one_two_iff _).mp hP (fun _ => 0) _ zero_isP
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ] at hq ⊢
  omega

example : SlowANimIsP {1, 2} (![0, 1, 1, 1] : Fin 4 → ℕ) ∧
    (Even (0 : ℕ) ∧ Odd (1 : ℕ) ∧ Odd (1 : ℕ) ∧ Odd (1 : ℕ)) := by
  exact ⟨zero_one_one_one_isP, by decide⟩

-- With the same count of odd stacks but a taller even stack, playing on stacks 0 and 3 wins.
example : ¬ SlowANimIsP {1, 2} (![1, 1, 1, 2] : Fin 4 → ℕ) ∧
    ¬ ((∀ i : Fin 4, Even ((![1, 1, 1, 2] : Fin 4 → ℕ) i)) ∨
      (Even (1 : ℕ) ∧ Odd (1 : ℕ) ∧ Odd (1 : ℕ) ∧ Odd (2 : ℕ))) := by
  refine ⟨?_, by decide⟩
  intro hP
  apply (slowANimIsP_one_two_iff _).mp hP _ _ zero_one_one_one_isP
  decide

-- A nonzero all-even position: the only move leaves one token, which can be cleared.
example : SlowANimIsP {1, 2} (![0, 0, 0, 2] : Fin 4 → ℕ) ∧
    (∀ i : Fin 4, Even ((![0, 0, 0, 2] : Fin 4 → ℕ) i)) := by
  refine ⟨(slowANimIsP_one_two_iff _).mpr ?_, by decide⟩
  refine fun (q : Fin 4 → ℕ) hq hP => ?_
  obtain ⟨hcoord, hsumLt, _⟩ := hq
  apply (slowANimIsP_one_two_iff _).mp hP (fun _ => 0) _ zero_isP
  have hsum : ∑ i, q i = 1 := by
    have h₃ := (hcoord 3).2
    simp only [Fin.sum_univ_four] at hsumLt ⊢
    simp at h₃ hsumLt
    omega
  refine ⟨fun i => ⟨Nat.zero_le _, ?_⟩, by simp [hsum]⟩
  have hi := Finset.single_le_sum (f := q) (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ i)
  omega

-- The public classification, used at a sorted concrete position.
example : SlowANimIsP {1, 2} (![2, 3, 3, 5] : Fin 4 → ℕ) := by
  have hsorted : Monotone (![2, 3, 3, 5] : Fin 4 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | decide | (simp at hij)
  exact slowANimIsP_iff.mpr ((slowANim_one_two_four_isP_iff _ hsorted).mpr (Or.inr (by decide)))
