/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SmallCriticalExponent.Slices

open MathlibExt.LocalIncrement Set

-- The identity functional works even for disconnected open subsets of the line.
example {G : Type*} [Group G] {d : ℝ → ℝ → G} {s : Set ℝ} (hs : IsOpen s) (hd : LocalOn d s) :
    ∃ b, ∀ x ∈ s, RealizesAt d b x := by
  have he : (Homeomorph.refl ℝ) '' s = s := image_id _
  rw [← he] at hd ⊢
  apply exists_label _ hs (ContinuousLinearMap.id ℝ ℝ) _ hd
  intro t x hx y hy a b _ _ hab
  have h : a • x + b • y = x := by
    rw [show y = x from hy.2.trans hx.2.symm, Convex.combo_self hab]
  rwa [h]
