/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Boxes

open MathlibExt.GraphTheory.CayleyReturn

example {G : Type*} [Group G] (H : Subgroup G) (hf : (H : Set G).Finite) : PairCover H :=
  LowRank.pair (P := ∅) (Or.inl hf)
