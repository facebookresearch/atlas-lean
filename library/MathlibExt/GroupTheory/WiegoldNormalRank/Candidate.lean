/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PerfectRightOrderableGroup
public import MathlibExt.GroupTheory.WiegoldNormalRank.FreeProduct
public import MathlibExt.GroupTheory.WiegoldNormalRank.ShortRelators

/-!
# A perfect free product and its short relators

For the same free product that supplies infinitude and finite generation, every power of a
conjugate of a word with at most two syllables has proper normal closure.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Monoid.Coprod PerfectRightOrderableGroupKourovka2Problem71Wanted

/-- There is an infinite finitely generated perfect free product in which killing any product of
one letter from each factor, or any conjugate of a power thereof, leaves a nontrivial quotient. -/
public theorem exists_perfect_freeProduct_short_relators :
    ∃ (A : Type) (_ : Group A), Infinite (A ∗ A) ∧ Group.FG (A ∗ A) ∧ Group.IsPerfect (A ∗ A) ∧
      ∀ (a b : A) (t : A ∗ A) (n : ℤ),
        Subgroup.normalClosure {t * (inl a * inr b) ^ n * t⁻¹} ≠ ⊤ := by
  obtain ⟨A, groupA, nontrivialA, fgA, ⟨ordA, ho⟩, hperf⟩ := perfectRightOrderableGroupExists_holds
  have perfA : Group.IsPerfect A := Group.isPerfect_def.mpr hperf
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  have hi : Function.Injective (fun n : ℤ ↦ a ^ n) :=
    injective_zpow_iff_not_isOfFinOrder.mpr (infinite_order_of_right_order ho ha)
  exact ⟨A, groupA, Infinite.of_injective _ (inl_injective.comp hi), inferInstance, inferInstance,
    normalClosure_short_ne_top ho⟩

end MathlibExt.GroupTheory.WiegoldNormalRank
