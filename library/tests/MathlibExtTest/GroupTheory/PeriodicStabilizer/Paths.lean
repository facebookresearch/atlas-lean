/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Paths

/-! Two distinguished letters keep their order on concatenation. -/

open MathlibExt.GroupTheory.PeriodicStabilizer MulOpposite

example {G C L : Type} [Group G] [MulAction Gᵐᵒᵖ C] {U : Bool → Subgroup G}
    {R : Bool → G → List G → Prop} {v : Bool → C → L} (inv : Invariant U v)
    (tile : ∀ i, R i 1 [1]) {p : C} {x y : G} (hx : x ∈ U false) (hy : y ∈ U true)
    (nx : x ≠ 1) (ny : y ≠ 1) (fx : op x • p = p) (fy : op y • p = p) :
    Loop U R v true p (x * y) [v false p, v true p] :=
  Loop.mul inv (Loop.pole (tile _) hx nx fx v)
    (Loop.rebase inv tile (Loop.pole (tile _) hy ny fy v) true)
