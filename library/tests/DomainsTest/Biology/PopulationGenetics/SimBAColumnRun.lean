/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SimBAColumnRun
import Mathlib.Tactic.FinCases

/-!
# Executions of the signed hill climb
-/

namespace DomainsTest.Biology.PopulationGenetics.SimBAColumnRun

open Domains.Biology.PopulationGenetics.SimBA
open ColumnRun

-- Two opposite bits and a positive target. There is a unique enabled pair,
-- regardless of the order in which the table lists the four pairs.
private def matrix (i : Fin 2) (_ : Fin 1) := i
private def target (_ : Fin 1) : ℤ := 1
private def start := initial matrix ![1, 0]
private def lastState := exchange start (fun _ => 1) (fun _ => 0) 1 0 [] []

example : ColumnRun matrix target ![1, 0] ![0, 1] 1
    (startTicks 2 1 + (scanTicks target start + moveTicks 1 +
      (scanTicks target lastState + 2 + 1))) (fun _ => 1) := by
  have const (a : Pattern 1) : a = fun _ => a 0 := funext fun i => by fin_cases i; rfl
  have first : scan target start = some (fun _ => 1, fun _ => 0) := by
    cases he : scan target start with
    | none =>
      exact absurd (by decide : enabled target start (fun _ => 1, fun _ => 0) = true)
        (List.find?_eq_none.mp he _ (by simp [pairs]))
    | some p =>
      have hu : ∀ x y : Fin 2, enabled target start (fun _ => x, fun _ => y) = true →
          (x, y) = (1, 0) := by decide
      obtain ⟨a, b⟩ := p
      have hp := List.find?_some he
      rw [const a, const b] at hp ⊢
      obtain ⟨ha, hb⟩ := Prod.mk.inj (hu _ _ hp)
      rw [ha, hb]
  have done : scan target lastState = none := by
    have h : ∀ x y : Fin 2, ¬enabled target lastState (fun _ => x, fun _ => y) = true := by
      decide
    apply List.find?_eq_none.mpr
    rintro ⟨a, b⟩ _
    rw [const a, const b]
    exact h _ _
  refine ⟨lastState, _, .step first (i := 1) (j := 0) (xs := []) (ys := []) ?_ ?_
    (.done done), rfl, ?_, ?_⟩
  · decide
  · decide
  · funext i
    fin_cases i <;> rfl
  · rfl

-- With no rows, the run still has a terminal scan and returns no moves.
example (k : ℕ) (G : Fin k → ℤ) (M : Fin 0 → Fin k → Fin 2) (y : Fin 0 → Fin 2) :
    ∃ t d, ColumnRun M G y y 0 t d := by
  obtain ⟨_, h⟩ := signedHillClimb_linear k
  obtain ⟨y', m, t, d, hr, hm, _⟩ := h 0 M G y
  have : m = 0 := by simpa using hm
  have hy : y' = y := funext fun i => Fin.elim0 i
  subst y'
  exact ⟨t, d, this ▸ hr⟩

-- With no assigned columns the bound forces zero moves for every input.
example (n : ℕ) (M : Fin n → Fin 0 → Fin 2) (G : Fin 0 → ℤ) (y : Fin n → Fin 2) :
    ∃ z t d, ColumnRun M G y z 0 t d ∧ alleleFreq z = alleleFreq y := by
  obtain ⟨_, h⟩ := signedHillClimb_linear 0
  obtain ⟨z, m, t, d, hr, hm, _, _, hf, _⟩ := h n M G y
  have : m = 0 := by simpa using hm
  exact ⟨z, t, d, this ▸ hr, hf⟩

end DomainsTest.Biology.PopulationGenetics.SimBAColumnRun
