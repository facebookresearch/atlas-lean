/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.RestrictedWreathCentralizer

/-!
# Tests for centralizers of base elements in restricted wreath products

The centralizer theorem in `ℤ ≀ ℤ`, written multiplicatively; an element of `ℤ ≀ ℤ` outside the
base group; the copy of `1` is the identity element; and in `ℤ ≀ ℤ` its centralizer is not the base
group, so the theorem needs `b ≠ 1`.
-/

open MathlibExt.GroupTheory MathlibExt.GroupTheory.KourovkaNotebookShared

/-- In `ℤ ≀ ℤ` (written multiplicatively), the centralizer of the copy of a generator is the base
group. -/
example : Subgroup.centralizer
      {restrictedWreathSingle (Multiplicative ℤ) (Multiplicative ℤ) (Multiplicative.ofAdd 1)} =
    restrictedWreathBase (Multiplicative ℤ) (Multiplicative ℤ) :=
  centralizer_restrictedWreathSingle _ (by decide)

/-- The base group is proper in `ℤ ≀ ℤ` (written multiplicatively): the element with trivial
function part whose component in the acting group is a generator lies outside it. -/
example : (⟨RegularWreathProduct.inl (Multiplicative.ofAdd 1), Subgroup.subset_closure (by simp)⟩ :
      restrictedWreath (Multiplicative ℤ) (Multiplicative ℤ)) ∉
    restrictedWreathBase (Multiplicative ℤ) (Multiplicative ℤ) := by
  rw [mem_restrictedWreathBase]
  simp

/-- The copy of `1` is the identity element. -/
example (B A : Type) [Group B] [Group A] : restrictedWreathSingle B A 1 = 1 := by
  apply Subtype.ext
  rw [coe_restrictedWreathSingle]
  apply RegularWreathProduct.ext
  · funext z
    simp [RegularWreathProduct.one_left]
  · rfl

/-- In `ℤ ≀ ℤ` (written multiplicatively), the centralizer of the copy of `1` is not the base
group, so the hypothesis `b ≠ 1` cannot be dropped. -/
example : Subgroup.centralizer
      {restrictedWreathSingle (Multiplicative ℤ) (Multiplicative ℤ) 1} ≠
    restrictedWreathBase (Multiplicative ℤ) (Multiplicative ℤ) := by
  intro h
  have h1 : restrictedWreathSingle (Multiplicative ℤ) (Multiplicative ℤ) 1 = 1 := by
    apply Subtype.ext
    rw [coe_restrictedWreathSingle]
    ext z <;> simp
  let t : restrictedWreath (Multiplicative ℤ) (Multiplicative ℤ) :=
    ⟨RegularWreathProduct.inl (Multiplicative.ofAdd 1), Subgroup.subset_closure (by simp)⟩
  have ht : t ∈ Subgroup.centralizer
      {restrictedWreathSingle (Multiplicative ℤ) (Multiplicative ℤ) 1} := by
    rw [h1, Subgroup.mem_centralizer_iff]
    simp
  rw [h, mem_restrictedWreathBase] at ht
  simp [t] at ht
