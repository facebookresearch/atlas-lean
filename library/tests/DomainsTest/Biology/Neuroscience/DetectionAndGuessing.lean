/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.DetectionAndGuessing
import Mathlib.Tactic.NormNum

/-!
# Tests for detection and guessing in old–new recognition memory

On the wiki example `H = 0.8`, `F = 0.2`, the inversion gives detection `D = 0.6` and guessing
`g = 0.5`. At `D = 1` the rates are `(1, 0)` and stay so for every other guessing probability.
Rates with `H < F` are outside the model.
-/

namespace DomainsTest.Biology.DetectionAndGuessing

open Domains.Biology.DetectionAndGuessing

-- Wiki example: `H = 0.8` and `F = 0.2` give detection `D = 0.6` and guessing `g = 0.5`.
example : (0.6 : ℝ) = 0.8 - 0.2 ∧ (0.5 : ℝ) = 0.2 / (1 - 0.6) := by
  have h := detection_and_guessing 0.6 0.5 0.8 0.2 (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc]) (by norm_num) (by norm_num)
  obtain ⟨hDeq, hgeq, -, -⟩ := h
  exact ⟨hDeq, hgeq (by norm_num)⟩

-- At `D = 1` (here with guessing probability `0.3`) the rates are `(1, 0)` ...
example : (1 : ℝ) = 1 ∧ (0 : ℝ) = 0 := by
  have h := detection_and_guessing (1 : ℝ) 0.3 1 0 (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc]) (by norm_num) (by norm_num)
  obtain ⟨-, -, hD1, -⟩ := h
  obtain ⟨hH, hF, -⟩ := hD1 rfl
  exact ⟨hH, hF⟩

-- ... and the same rates fit every other guessing probability, e.g. `g' = 0.7`.
example : (1 : ℝ) = 1 + (1 - 1) * 0.7 ∧ (0 : ℝ) = (1 - 1) * 0.7 := by
  have h := detection_and_guessing (1 : ℝ) 0.3 1 0 (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc]) (by norm_num) (by norm_num)
  obtain ⟨-, -, hD1, -⟩ := h
  obtain ⟨-, -, hall⟩ := hD1 rfl
  exact hall 0.7 (by norm_num [Set.mem_Icc])

-- Rates with `H < F` are outside the model: the wiki rates satisfy `¬ 0.8 < 0.2`.
example : ¬ (0.8 : ℝ) < 0.2 := by
  have h := detection_and_guessing 0.6 0.5 0.8 0.2 (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc]) (by norm_num) (by norm_num)
  exact h.2.2.2

end DomainsTest.Biology.DetectionAndGuessing
