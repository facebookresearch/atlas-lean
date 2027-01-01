/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.Axes

/-! # Both translations die in the quotient by the rotation subgroup -/

open MathlibExt.GroupTheory.AmalgamSQ

variable {V G : Type*} [Group G] [MulAction G V] {T : Tree V} {δ : ℕ}

example (D : Axes T G δ) (g : G) :
    (↑(g * D.gen false) : G ⧸ D.rotations.subgroup) = ↑(g * D.gen true) := by
  rw [QuotientGroup.mk_mul_of_mem g (D.gen_mem false),
    QuotientGroup.mk_mul_of_mem g (D.gen_mem true)]
