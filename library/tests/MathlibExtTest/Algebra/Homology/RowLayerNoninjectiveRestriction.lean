/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerRestrictionClass
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Row-layer classes for a noninjective coefficient ring map

The ring map from the integers to integers modulo nine kills nine. Restriction
of scalars along that map nevertheless preserves the native outgoing kernel, so
the coefficient class map is epi for any module row with its layer total. The
underlying scalar-three row map retains the same literal values under restriction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace RowLayerNoninjectiveRestriction

/-- Integer reduction modulo nine is the actual coefficient ring map.

It is \(\sigma:\mathbb Z\to\mathbb Z/9\), \(n\mapsto\overline n\). -/
def coefficientMap : ℤ →+* ZMod 9 := Int.castRingHom (ZMod 9)

/-- The coefficient ring map is noninjective because it kills nine.

The distinct integers nine and zero have the same image. -/
theorem coefficientMap_not_injective : ¬ Function.Injective coefficientMap := by
  intro h
  have hz : coefficientMap 9 = coefficientMap 0 := by norm_num [coefficientMap]
  have : (9 : ℤ) = 0 := h hz
  norm_num at this

section RowClass

variable (Q : ChainComplex (ChainComplex (ModuleCat.{0} (ZMod 9)) ℤ) ℕ) (k : ℕ)
variable [(ChainComplex.rowLayerBicomplex
  (HomologicalComplex₂.mapBicomplex (ModuleCat.restrictScalars.{0} coefficientMap) Q) k).HasTotal
  (ComplexShape.down ℤ)]

/-- The noninjective coefficient ring map still gives an epi onto restricted-layer homology.

Its source is the restriction of the original row cycles. The target is the
homology of the row layer formed after restriction, not an assumed image of
the original homology object. -/
theorem noninjectiveRestrictionClass_epi (p : ℤ) :
    Epi (ChainComplex.rowLayerCoefficientClassMap
      (ModuleCat.restrictScalars.{0} coefficientMap) Q k p) :=
  ChainComplex.rowLayerRestrictionClass_epi coefficientMap Q k p

end RowClass

/-- The scalar-three endomorphism has the same value after restriction.

For the native module map \(x\mapsto3x\), its restricted value at one is three. -/
theorem restricted_scalar_three_at_one :
    ((ModuleCat.restrictScalars.{0} coefficientMap).map
      (ModuleCat.ofHom (LinearMap.mulLeft (ZMod 9) (3 : ZMod 9)))) (1 : ZMod 9) =
        (3 : ZMod 9) := by
  change (3 : ZMod 9) * 1 = 3
  exact mul_one _

/-- The restricted scalar-three map sends the element three to zero.

This asserts the annihilation; the following combined control also proves
that the input is nonzero. -/
theorem restricted_scalar_three_kills_three :
    ((ModuleCat.restrictScalars.{0} coefficientMap).map
      (ModuleCat.ofHom (LinearMap.mulLeft (ZMod 9) (3 : ZMod 9)))) (3 : ZMod 9) = 0 := by
  change (3 : ZMod 9) * 3 = 0
  norm_num

/-- The annihilated input is a nonzero residue, so this is a genuine restriction control. -/
theorem restricted_scalar_three_nonzero_killed :
    (3 : ZMod 9) ≠ 0 ∧
      ((ModuleCat.restrictScalars.{0} coefficientMap).map
        (ModuleCat.ofHom (LinearMap.mulLeft (ZMod 9) (3 : ZMod 9)))) (3 : ZMod 9) = 0 :=
  ⟨by decide, restricted_scalar_three_kills_three⟩

end RowLayerNoninjectiveRestriction
