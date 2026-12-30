/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.Lines

/-! # Reversed integer parameters and backward powers -/

open MathlibExt.GroupTheory.AmalgamSQ

variable {V : Type*} {T : Tree V} {x : ℤ → V}

example (h : Line T x) (j : ℤ) : T.dist (x (j - 2)) (x (j - 7)) = 5 := by
  have hd := (h.reparam true j).dist 2 7
  exact hd

example {G : Type*} [Group G] [MulAction G V] {g : G} (h : Shifts x g 4) (i : ℤ) :
    g ^ (-3 : ℤ) • x i = x (i - 12) :=
  h.power (-3) i
