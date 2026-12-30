/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.CommutingPowers

open MathlibExt.GraphTheory.CayleyReturn Subgroup
open scoped commutatorElement

example {G : Type*} [CommGroup G] (a b : G) : PairCover (zpowers b ⊔ zpowers a) := by
  have hc : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ (⊥ : Subgroup G) := by
    apply Subgroup.commutator_le.mpr
    intro g _ k _
    simp [commutatorElement_eq_one_iff_commute.mpr (Commute.all g k)]
  simpa using pair_of_finite_kernel bot_le hc (by simp) (mem_top a) (mem_top b)
