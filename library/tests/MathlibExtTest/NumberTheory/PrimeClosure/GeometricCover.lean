/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.GeometricCover

open MathlibExt.NumberTheory.PrimeClosure

example (θ : ℝ) : ∃ W, Covers W 2 4 2 ∧ pairSum W θ = 0 := by
  have h := cover_by_boxes (N := 2) (Y := 2) (R := 2) (θ := θ) (E := 0)
    (by decide) (by norm_num) (by norm_num) le_rfl (by
      intro P M hp hm he S T hs _
      have hS : S = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        obtain ⟨hr, hu, hx'⟩ := hs x hx
        have hP : 2 < P := (rough_lt hr hu).trans_le hx'
        norm_num at he
        nlinarith
      simp [hS, pairSum])
  simpa [show (2 : ℝ) * 2 = 4 by norm_num] using h
