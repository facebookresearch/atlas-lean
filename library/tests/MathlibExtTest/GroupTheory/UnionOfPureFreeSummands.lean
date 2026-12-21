/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.UnionOfPureFreeSummands

/-!
# Extracting the counterexample to Kourovka problem 2.4

Recover both a non-free abelian group and a chain witnessing all three hypotheses.
-/

open MathlibExt.GroupTheory.UnionOfPureFreeSummandsKourovka2Problem4Wanted
open MathlibExt.GroupTheory.PureSubgroupShared (IsPureSubgroup)

example : ∃ (A : Type) (_ : AddCommGroup A) (S : Ordinal.{0} → AddSubgroup A),
    (∀ α < Ordinal.omega 1, IsPureSubgroup (S α) ∧ Module.Free ℤ (S α) ∧
      Module.rank ℤ (S α) = Cardinal.aleph0) ∧
    (∀ β α, β < α → α < Ordinal.omega 1 → IsDirectSummandOf (S β) (S α)) ∧
    (∀ a : A, ∃ α < Ordinal.omega 1, a ∈ S α) ∧ ¬ Module.Free ℤ A := by
  classical
  by_contra hn
  apply unionOfPureFreeSummandsIsFree_refuted
  intro A inst S hS hd hu
  by_contra hA
  exact hn ⟨A, inst, S, hS, hd, hu, hA⟩
