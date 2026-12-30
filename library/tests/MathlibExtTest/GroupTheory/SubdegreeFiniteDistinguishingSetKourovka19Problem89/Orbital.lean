/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Orbital

/-!
# Support of elements of a primitive group of degree two to the forty-sixth
-/

open DistinguishingSet MulAction Finset

example {G Y : Type} [Group G] [Fintype Y] [DecidableEq Y] [MulAction G Y]
    [IsPreprimitive G Y] [FaithfulSMul G Y] (h : ¬IsMultiplyPretransitive G Y 2)
    (hn : Fintype.card Y = 2 ^ 46) (g : G) (hg : g ≠ 1) :
    1600 ≤ #{x : Y | g • x ≠ x} := by
  exact (orbital_estimate G (s := 4) (k := 100) h (by decide)
    (by rw [hn]; decide) (by rw [hn]; decide)).2 g hg
