/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.ContinuousTNorm
import Mathlib.Tactic.NormNum

open WantedExt.Logic.FuzzyDescriptionLogicWanted
open ContinuousTNorm

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

-- The endpoint q = 1 is allowed; the tensor is genuinely multiplication, not minimum.
example : ((product.tensor half half : unitInterval) : ℝ) = 1 / 4 := by
  have h : half ≤ (1 : unitInterval) := le_top
  rw [product_hasProductOnInitialSegment_one.tensor_eq h h]
  change (1 / 2 : ℝ) * (1 / 2) / 1 = 1 / 4
  norm_num

-- Positivity prevents the condition from being vacuous at q = 0.
example (T : ContinuousTNorm) : ¬ T.HasProductOnInitialSegment 0 :=
  fun h ↦ (lt_irrefl (0 : unitInterval)) h.1

-- At q = 1/2 the closed endpoint needs rescaling; ordinary multiplication is not enough.
example : ¬ product.HasProductOnInitialSegment half := by
  intro h
  have he := h.tensor_eq le_rfl le_rfl
  change (1 / 2 : ℝ) * (1 / 2) = (1 / 2) * (1 / 2) / (1 / 2) at he
  norm_num at he
