/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.Windmill

/-! # Products of conjugates with a bounded orbit -/

open MathlibExt.GroupTheory.AmalgamSQ

variable {V G : Type*} {T : Tree V} [Group G] [MulAction G V] {δ : ℕ}
    {R : Rotations T G δ}

example {A B : Set V} {g h : G} (hg : R.rot A g) (hh : R.rot B h) (a : G)
    (x : V) (hb : ∀ n : ℕ, T.dist x ((a * g * a⁻¹ * h⁻¹) ^ n • x) ≤ 1) :
    a * g * a⁻¹ = h := by
  apply mul_inv_eq_one.mp
  exact R.eq_one_of_bounded (R.subgroup.mul_mem (R.rot_mem_subgroup (R.conj hg a))
    (R.subgroup.inv_mem (R.rot_mem_subgroup hh))) ⟨x, 1, hb⟩
