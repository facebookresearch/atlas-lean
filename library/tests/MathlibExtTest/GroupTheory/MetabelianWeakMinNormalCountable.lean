/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MetabelianWeakMinNormalCountable

open MathlibExt.GroupTheory.MetabelianWeakMinNormalKourovka6Problem12Wanted

/-- The criterion applies to an abelian group without any torsion assumption. -/
example (G : Type) [CommGroup G] (h : HasWeakMinNormal G) : Countable G := by
  apply metabelianWeakMinNormalCountable_holds G _ h
  rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one]
  exact Subgroup.commutator_self_eq_bot_iff.mpr inferInstance
