/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubnormalInFactorizedGroup

/-!
# Tests for subnormality in the factors of a product

Unpack the refutation at its public interface to obtain the four hypotheses and
failure of the conclusion for the same group and subgroups.
-/

open scoped Pointwise
open MathlibExt.GroupTheory.SubnormalInFactorizedGroupKourovka9Problem64Wanted

example : ∃ (G : Type) (_ : Group G) (A B N : Subgroup G),
    (A : Set G) * (B : Set G) = Set.univ ∧ N ≤ A ⊓ B ∧
    (N.subgroupOf A).IsSubnormal ∧ (N.subgroupOf B).IsSubnormal ∧ ¬ N.IsSubnormal := by
  classical
  by_contra! h
  apply subnormalInBothFactorsSubnormal_refuted
  exact fun G inst A B N hprod hle ha hb => h G inst A B N hprod hle ha hb
