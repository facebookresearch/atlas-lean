/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PrecedenceUnitTaskTardinessPrecedenceUnitTaskTardinessMemNP
import Mathlib.Tactic.FinCases

/-!
# Tests for precedence-constrained unit-task tardiness membership

The certificate characterization is checked in both directions. Encoded well-formed instances
and undecodable inputs exercise the branches of the decision problem.
-/

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitTaskTardiness

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧ ∀ x, precedenceUnitTaskTardinessDec x ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) :=
  precedenceUnitTaskTardiness_mem_NP

example (i : PrecedenceUnitTaskTardinessInstance) (hi : WellFormed i)
    (hf : PrecedenceUnitTaskTardinessFeasible i) :
    precedenceUnitTaskTardinessDec (bitEncode i) = true := by
  classical
  simp [precedenceUnitTaskTardinessDec, hi, hf]

example (i : PrecedenceUnitTaskTardinessInstance) (hi : ¬WellFormed i) :
    precedenceUnitTaskTardinessDec (bitEncode i) = false := by
  classical
  simp [precedenceUnitTaskTardinessDec, hi]

example (i : PrecedenceUnitTaskTardinessInstance) (hf : ¬PrecedenceUnitTaskTardinessFeasible i) :
    precedenceUnitTaskTardinessDec (bitEncode i) = false := by
  classical
  simp [precedenceUnitTaskTardinessDec, hf]

example (x : List Bool) (hx : bitDecode (α := PrecedenceUnitTaskTardinessInstance) x = none) :
    precedenceUnitTaskTardinessDec x = false := by
  simp [precedenceUnitTaskTardinessDec, hx]

private def twoJobs : PrecedenceUnitTaskTardinessInstance :=
  (([(1, 1, 1), (1, 1, 1)], 1), [(0, 1)])

private theorem twoJobs_wellFormed : WellFormed twoJobs := by
  refine ⟨by simp [SequencingToMinimizeWeightedTardiness.WellFormed, twoJobs],
    by decide, by decide, ?_⟩
  refine { irrefl := ?_, trans := ?_ }
  · intro a
    fin_cases a <;> simp [Prec, twoJobs]
  · intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Prec, twoJobs]

private theorem twoJobs_feasible : PrecedenceUnitTaskTardinessFeasible twoJobs := by
  refine ⟨fun a => a.val, ⟨Fin.val_injective, ?_⟩, ?_, by decide⟩
  · intro a b h
    have hl : SequencingToMinimizeWeightedTardiness.taskLength twoJobs.1 b = 1 := by
      fin_cases b <;> rfl
    rw [hl]
    omega
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [Prec, twoJobs,
      SequencingToMinimizeWeightedTardiness.taskLength]

example : precedenceUnitTaskTardinessDec (bitEncode twoJobs) = true := by
  classical
  simp [precedenceUnitTaskTardinessDec, twoJobs_wellFormed, twoJobs_feasible]

example : precedenceUnitTaskTardinessDec [true] = false := by
  have h : bitDecode (α := PrecedenceUnitTaskTardinessInstance) [true] = none := rfl
  simp [precedenceUnitTaskTardinessDec, h]
