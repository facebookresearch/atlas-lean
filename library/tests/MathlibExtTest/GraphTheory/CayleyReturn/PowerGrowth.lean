/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.PowerGrowth

open MathlibExt.GraphTheory.CayleyReturn
open scoped Pointwise

-- At radius zero, the singleton ball cannot contain an independent triple.
example {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (hs : Steps S) :
    NoBox (G := G) ↑(S ^ 0 : Finset G) :=
  noBox_of_card (N := 0) (m := 1) hs (by decide) (by simp)
