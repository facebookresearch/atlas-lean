/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Displacement

open MathlibExt.GraphTheory.CayleyReturn

example {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (hs : Steps S) (n : ℕ) (x : G) :
    |smooth S point n x| ≤ 1 :=
  (mass_smooth hs n).bound x
