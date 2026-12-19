/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecialFunctions.Log.ENNRealLogProd

/-! # Boundary cases for the logarithm of a finite product -/

example {ι : Type*} (f : ι → ENNReal) :
    ENNReal.log (∏ i ∈ (∅ : Finset ι), f i) = 0 := by
  rw [ENNReal.log_prod, Finset.sum_empty]

-- A zero absorbs even an infinite factor; its log is bottom, not top.
example : ENNReal.log (∏ i ∈ ({0, 1} : Finset ℕ), if i = 0 then (0 : ENNReal) else ⊤) = ⊥ := by
  rw [ENNReal.log_prod]
  simp
