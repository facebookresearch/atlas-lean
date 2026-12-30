/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.MaternalTransmission
import Mathlib.Tactic.NormNum

open Domains.Biology.PopulationGenetics.MaternalTransmission Set

private noncomputable def sample : Parameters :=
  ⟨2, 1, 1 / 4, by norm_num, by norm_num, by norm_num [mem_Ico]⟩

example : step sample 0 = 0 := by norm_num [step, sample]

example : step sample 1 = 3 / 4 := by norm_num [step, sample]

example : step { sample with μ := 0, μ_mem := by norm_num [mem_Ico] } 1 = 1 := by
  norm_num [step, sample]

example : (frequency sample ⟨1 / 3, by norm_num [mem_Icc]⟩ 1 : ℝ) = 3 / 8 := by
  norm_num [frequency, Function.iterate_one, step, sample]

example (p : Parameters) (c₀ : Icc (0 : ℝ) 1) (t : ℕ) :
    (frequency p c₀ (t + 1) : ℝ) = step p (frequency p c₀ t) :=
  Function.iterate_succ_apply' (step p) t c₀

example (p : Parameters) : StrictInvasionFromRarity p ↔
    ∃ δ : ℝ, (0 < δ ∧ δ ≤ 1) ∧ ∀ c : ℝ, (0 < c ∧ c < δ) → step p c > c := Iff.rfl
