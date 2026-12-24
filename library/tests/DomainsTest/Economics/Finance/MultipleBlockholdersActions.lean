/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.MultipleBlockholdersActions
import Mathlib.Tactic.NormNum

/-! # Tests for the first-stage actions with multiple blockholders

Two instances of the model with stakes `α = 1/2`, `β = 2/5` and productivities `φ_a = 4`,
`φ_b = 10`:

* with two blockholders, in any first-stage equilibrium in which some blockholder acts, the
  manager's action is `a = 4 · 1/2 · 2/3 - 1 = 1/3` and the combined blockholder action is
  `10 · 2/5 / 2 - 1 = 1`; in the symmetric equilibrium each blockholder takes `1/2`;
* with three blockholders, the manager's action is `1/2` and the combined action `1/3`.
-/

open scoped NNReal

namespace Domains.Economics.Finance.MultipleBlockholdersActionsTest

open Domains.Economics.Finance

-- Two blockholders: `I = 2`, `α = 1/2`, `β = 2/5`, `φ_a = 4`, `φ_b = 10`, `σ_η = σ_ε = 1`.
private noncomputable def two : BlockholderModel where
  I := 2
  α := 1 / 2
  β := 2 / 5
  φa := 4
  φb := 10
  ση := 1
  σε := 1
  one_le_I := by norm_num
  add_lt_one := by norm_num
  φa_pos := by norm_num
  φb_pos := by norm_num
  ση_pos := by norm_num
  σε_pos := by norm_num
  one_lt_manager := by norm_num
  one_lt_blockholders := by norm_num

-- Three blockholders, with the same stakes and productivities.
private noncomputable def three : BlockholderModel where
  I := 3
  α := 1 / 2
  β := 2 / 5
  φa := 4
  φb := 10
  ση := 1
  σε := 1
  one_le_I := by norm_num
  add_lt_one := by norm_num
  φa_pos := by norm_num
  φb_pos := by norm_num
  ση_pos := by norm_num
  σε_pos := by norm_num
  one_lt_manager := by norm_num
  one_lt_blockholders := by norm_num

-- With two blockholders, the manager's action is `1/3` and the combined action `1`.
example (x : (Fin two.I → ℝ≥0) → Fin two.I → ℝ → ℝ) (P : (Fin two.I → ℝ≥0) → ℝ → ℝ) (a : ℝ≥0)
    (b : Fin two.I → ℝ≥0) (h : two.IsFirstStageEquilibrium x P a b) (hb : ∃ i, 0 < b i) :
    (a : ℝ) = 1 / 3 ∧ ∑ i, (b i : ℝ) = 1 := by
  obtain ⟨ha, hs⟩ := two.actions_of_isFirstStageEquilibrium.1 x P a b h hb
  rw [ha, hs]
  norm_num [two]

-- With two blockholders, there is a symmetric equilibrium in which each takes `1/2`.
example : ∃ (x : (Fin two.I → ℝ≥0) → Fin two.I → ℝ → ℝ) (P : (Fin two.I → ℝ≥0) → ℝ → ℝ)
    (a : ℝ≥0) (b : Fin two.I → ℝ≥0), two.IsFirstStageEquilibrium x P a b ∧
      ∀ i, (b i : ℝ) = 1 / 2 := by
  obtain ⟨x, P, a, b, h, hb⟩ := two.actions_of_isFirstStageEquilibrium.2.1
  refine ⟨x, P, a, b, h, fun i => ?_⟩
  rw [hb]
  norm_num [two]

-- With three blockholders, the manager's action is `1/2` and the combined action `1/3`.
example (x : (Fin three.I → ℝ≥0) → Fin three.I → ℝ → ℝ) (P : (Fin three.I → ℝ≥0) → ℝ → ℝ)
    (a : ℝ≥0) (b : Fin three.I → ℝ≥0) (h : three.IsFirstStageEquilibrium x P a b)
    (hb : ∃ i, 0 < b i) : (a : ℝ) = 1 / 2 ∧ ∑ i, (b i : ℝ) = 1 / 3 := by
  obtain ⟨ha, hs⟩ := three.actions_of_isFirstStageEquilibrium.1 x P a b h hb
  rw [ha, hs]
  norm_num [three]

-- Going from two to three blockholders raises the manager's action and lowers the combined
-- action.
example (x : (Fin two.I → ℝ≥0) → Fin two.I → ℝ → ℝ) (P : (Fin two.I → ℝ≥0) → ℝ → ℝ) (a : ℝ≥0)
    (b : Fin two.I → ℝ≥0) (h : two.IsFirstStageEquilibrium x P a b) (hb : ∃ i, 0 < b i)
    (x' : (Fin three.I → ℝ≥0) → Fin three.I → ℝ → ℝ) (P' : (Fin three.I → ℝ≥0) → ℝ → ℝ)
    (a' : ℝ≥0) (b' : Fin three.I → ℝ≥0) (h' : three.IsFirstStageEquilibrium x' P' a' b')
    (hb' : ∃ i, 0 < b' i) : (a : ℝ) < a' ∧ ∑ i, (b' i : ℝ) < ∑ i, (b i : ℝ) :=
  two.actions_of_isFirstStageEquilibrium.2.2.2 three rfl rfl rfl rfl (by decide) x P a b x' P'
    a' b' h hb h' hb'

end Domains.Economics.Finance.MultipleBlockholdersActionsTest
