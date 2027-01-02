/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.Splitting

/-! Check activity on the two children and its propagation. -/

open MathlibExt.GroupTheory.BinaryBranchShift

example {H : Subgroup Γ} [H.FiniteIndex] (s : MulAut H) (v w : List Bool)
    (hs : Splits (region s v) w) (hf : FullSection H w) :
    Active (region s v) (w ++ [true, false]) := by
  simpa using hs.next hf true false

example : Splits (rigid branch []) [] := by
  intro i
  obtain ⟨x, hx, hs, hn⟩ := exists_rigid branch [i]
  obtain ⟨w, hw⟩ := not_forall.mp (show ¬ ∀ w, act x w = w from fun h => hn (act_ext h))
  exact ⟨⟨x, hx⟩, fun _ _ => List.nil_prefix, w, hs w hw, hw⟩
