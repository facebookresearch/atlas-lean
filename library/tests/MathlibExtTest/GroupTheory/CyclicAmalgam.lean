/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicAmalgam
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Tests for the cyclic amalgam

The two letters agree when both exponents are one. Even when the exponents have a common
factor, the powers of each letter form an embedded infinite cyclic subgroup.
-/

open Multiplicative Monoid

namespace Monoid.PushoutI

example : (PresentedGroup.of false :
    PresentedGroup {FreeGroup.of false ^ 1 * (FreeGroup.of true ^ 1)⁻¹}) =
    PresentedGroup.of true := by
  let φ : Bool → Multiplicative ℤ →* Multiplicative ℤ :=
    fun i => powMonoidHom (if i then 1 else 1)
  obtain ⟨e, he⟩ := (exists_mulEquiv_presentedGroup_of_cyclic (m := 1) (n := 1)
    one_pos one_pos).2
  rw [← he false, ← he true]
  apply congrArg e
  have h := (of_apply_eq_base φ false (ofAdd 1)).trans (of_apply_eq_base φ true (ofAdd 1)).symm
  change of (φ := φ) false (ofAdd 1 ^ 1) = of (φ := φ) true (ofAdd 1 ^ 1) at h
  simpa only [pow_one] using h

example (i : Bool) :
    Function.Injective (zpowersHom
      (PresentedGroup {FreeGroup.of false ^ 2 * (FreeGroup.of true ^ 4)⁻¹})
      (PresentedGroup.of i)) := by
  obtain ⟨hinj, e, he⟩ := exists_mulEquiv_presentedGroup_of_cyclic (m := 2) (n := 4)
    (by decide) (by decide)
  have h : zpowersHom _ (PresentedGroup.of i) = e.toMonoidHom.comp (of i) := by
    apply MonoidHom.ext_mint
    simp only [zpowersHom_apply, toAdd_ofAdd, zpow_one, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, he]
  rw [h]
  exact e.injective.comp (of_injective hinj i)

end Monoid.PushoutI
