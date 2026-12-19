/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.FairDivision.AlphaMaximinShare
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.FairDivision.Indivisible

variable {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ] [DecidableEq ι] [Nonempty ι]
    (v : ι → γ → ℝ) (A : γ → ι)

-- A zero factor is excluded even when the target value would be zero.
example : ¬ (alphaMMSPredicates v).val.1 0 A := fun h => (lt_irrefl 0) h.2.1.1

-- An approximation factor above one is outside the domain as well.
example : ¬ (alphaMMSPredicates v).val.1 2 A := fun h => (by norm_num : ¬ (2 : ℝ) ≤ 1) h.2.1.2

-- A single negative item value rules out exact MMS, regardless of its recipient.
example (i : ι) (g : γ) (h : v i g < 0) : ¬ (alphaMMSPredicates v).val.2 A :=
  fun hMMS => (not_le_of_gt h) (hMMS.1 i g)

-- With no goods, all shares and received values vanish, including at the exact endpoint.
example (v : ι → Fin 0 → ℝ) (A : Fin 0 → ι) : (alphaMMSPredicates v).val.2 A := by
  refine ⟨fun _ g => Fin.elim0 g, ⟨zero_lt_one, le_rfl⟩, fun i => ?_⟩
  simp [maximinShare, value, bundleValue, bundle]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
