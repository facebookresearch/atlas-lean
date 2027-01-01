/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DeathBirthTransient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The complete graph benchmark and one missing ordered edge -/

open Domains.Biology.Ecology DeathBirthMoran Transient AmplifierInitialization

-- Below neutrality the formula still gives one half on the two-vertex graph.
example : fixationProb (completeWeights 2) (1 / 2) = 1 / 2 := by
  rw [(transient 2 le_rfl).1 _ (by norm_num) (by norm_num)]
  norm_num

private noncomputable def missing : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = j ∨ (i = 0 ∧ j = 1) then 0 else 1

-- The reverse edge is present. The threshold is 18.
example : fixationProb missing 19 < fixationProb (completeWeights 3) 19 := by
  have hw : ∀ i j, 0 ≤ missing i j := by
    intro i j
    unfold missing
    split <;> simp
  have hin : ∀ j, ∃ i, 0 < missing i j := by
    intro j
    fin_cases j
    · exact ⟨1, by norm_num [missing]⟩
    · exact ⟨2, by norm_num [missing]⟩
    · exact ⟨0, by norm_num [missing]⟩
  exact ((transient 3 (by decide)).2 missing hw (by simp [missing]) hin
    ⟨0, 1, by decide, by simp [missing]⟩).1.2 19 (by norm_num)
