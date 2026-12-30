/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.SimplyReducible.IntertwinerGroup

open CategoryTheory BurnsidePaqb SimplyReducible

variable {G : Type} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
  (U : FDRep ℂ N) [Simple U]

example (h : deg U = 1) : Function.Bijective (proj U) := by
  refine ⟨(injective_iff_map_eq_one _).mpr ?_, proj_surjective U⟩
  intro x hx
  let k : (proj U).ker := ⟨x, hx⟩
  have hk := scalar_pow U k
  rw [h, pow_one] at hk
  apply cover_ext
  · rw [hx, map_one]
  · rw [map_one, show action U x = scalar U k • 1 from action_scalar U k, hk, one_smul]

example [Group.IsPerfect N] (t : N) :
    (FDRep.of (action U)).character (embed U t) = U.character t := rfl

example (k : (proj U).ker) (x : cover U) : x * k.val = k.val * x :=
  Subgroup.mem_center_iff.mp (kernel_central U k.property) x
