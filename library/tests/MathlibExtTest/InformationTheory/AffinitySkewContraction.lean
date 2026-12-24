/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.AffinitySkewContraction

open InformationTheory Real Finset

-- For identical, not necessarily uniform rows, the optimized factor vanishes.
example {Y : Type*} [Fintype Y] (p : Y → ℝ) (pos : ∀ y, 0 < p y) (norm : ∑ y, p y = 1) :
    let F := fun t : ℝ => t*(1-t)*∑ y, (p y-p y)^2/(t*p y+(1-t)*p y)
    sSup (F '' Set.Ioo 0 1) = 0 := by
  intro F
  have h := affinity_skew_contraction p p pos pos norm norm
  have a : (∑ y, √(p y*p y))=1 := by simp_rw [Real.sqrt_mul_self (pos _).le,norm]
  have upper := h.2.2.2; have lower := h.2.2.1
  rw [a] at upper lower; change sSup (F '' Set.Ioo 0 1) ≤ _ at upper
  change _ ≤ sSup (F '' Set.Ioo 0 1) at lower; linarith
