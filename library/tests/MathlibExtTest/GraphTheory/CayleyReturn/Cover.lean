/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Cover

open Subgroup MathlibExt.GraphTheory.CayleyReturn

example {G : Type*} [Group G] (x : G) :
    ∃ n : ℕ, 0 < n ∧ ∀ y ∈ zpowers x, y ^ n ∈ zpowers (x ^ 2) :=
  (covered_zpowers x 2 (by decide)).common_power
