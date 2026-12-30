/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DeathBirthAmplifier
import Mathlib.Tactic.NormNum

/-! # Death-Birth bounds with unequal weights and with variable population size -/

open Filter Domains.Biology.Ecology.DeathBirthMoran Amplifier

private noncomputable def asymmetric : Matrix Bool Bool ℝ :=
  fun i j => if i = j then 0 else if i then 3 else 1

example : fixationProb asymmetric 2 ≤ 2 / 3 := by
  have h : legal asymmetric := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      cases i <;> cases j <;> norm_num [asymmetric]
    · intro i
      simp [asymmetric]
    · intro j
      exact ⟨!j, by cases j <;> norm_num [asymmetric]⟩
  have hb := scaleBound.1 Bool asymmetric h 2 (by norm_num)
  norm_num at hb ⊢
  exact hb

example (W : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) (h : ∀ n ≥ 2, legal (W n)) :
    (liminf (fun n => fixationProb (W n) 2) atTop) ≠ 1 - 1 / 4 := by
  intro he
  have := ((scaleBound.2 W h).1 2 (by norm_num)).2 4 (by norm_num) he
  norm_num at this
