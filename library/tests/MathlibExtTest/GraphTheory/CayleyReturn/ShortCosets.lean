/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.ShortCosets

open MathlibExt.GraphTheory.CayleyReturn
open scoped Pointwise

example {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (h : Steps S) :
    Covered (spanSteps S : Set G) (spanSteps (matchesOf (S ^ 2) (fun _ ↦ ()))) :=
  covered_matches h _ (by simp)
