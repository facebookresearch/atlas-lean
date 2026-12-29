/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Parameters

open MathlibExt.GraphTheory.CayleyReturn Filter

-- The dimensions and threshold are independent of the group and generating set.
example : ∃ d p h, 0 < p ∧ ∀ᶠ n : ℕ in atTop,
    Fintype.card (Fin d → Fin d → Fin (2 * (2 ^ n) ^ 4 + 1)) < 2 ^ (n * p) ∧
    Margins d p h (2 ^ n) (2 ^ (n * p)) (31 * (n * p)) := by
  obtain ⟨d,p,h,hD⟩ := exists_dimensions
  exact ⟨d,p,h,hD.p_pos,hD.eventually.mono (fun _ hm ↦ ⟨hm.codes hD, hm⟩)⟩
