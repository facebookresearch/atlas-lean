/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshImportanceSamplingOptimum
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x ≠ 0) :
    (∑ x, |f x|/(∑ y, |f y|)) = 1 ∧ ∀ S : Finset (Fin n),
      (∑ x, (|f x|/(∑ y, |f y|)) * (f x*cubeChi n S x /
        ((2:ℝ)^n*(|f x|/(∑ y, |f y|))))) = boolFourierCoeff n f S := by
  have h := walsh_importance_sampling_optimum f hf
  exact ⟨h.2.1,fun S => (h.2.2 _ h.1 h.2.1 S).1⟩
