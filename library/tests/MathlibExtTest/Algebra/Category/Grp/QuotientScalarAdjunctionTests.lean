/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua, Codex -/
module

import MathlibExt.Algebra.Category.Grp.ModQuotientAdjunction
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Integer quotient descent and a nonidentity scalar map

The quotient of the additive integers by six-fold multiples maps to `ZMod 6` by
integer reduction. Its class of five is nonzero. Doubling descends to a nonidentity
quotient map, and applying it twice sends that class to two. The actual quotient
adjunction recovers the reduction map. Modulus zero also retains nonzero integers.
-/

noncomputable section

open CategoryTheory AddCommGrpCat

namespace MathlibExtTest.QuotientScalarAdjunction

private abbrev A := AddCommGrpCat.of ℤ
private abbrev M := ModuleCat.of (ZMod 6) (ZMod 6)
private abbrev q := modQuotientMk A 6

private def reduction :
    A ⟶ (forget₂ (ModuleCat (ZMod 6)) AddCommGrpCat).obj M :=
  AddCommGrpCat.ofHom (Int.castAddHom (ZMod 6))

private abbrev factor := modQuotientDesc 6 reduction

private lemma factor_mk (x : ℤ) : factor.hom (q x) = (x : ZMod 6) :=
  modQuotientDesc_mk 6 reduction x

private def twice : A ⟶ A :=
  AddCommGrpCat.ofHom (zsmulAddGroupHom (α := ℤ) (2 : ℤ))

private lemma twice_apply (x : ℤ) : twice x = 2 * x := by
  change (2 : ℤ) • x = 2 * x
  simp [zsmul_eq_mul]

example : factor.hom (q 14) = (2 : ZMod 6) := by
  rw [factor_mk]
  decide

example : q 5 ≠ 0 := by
  intro h
  have hh := congrArg factor.hom h
  rw [factor_mk, map_zero] at hh
  exact (by decide : (5 : ZMod 6) ≠ 0) hh

example : factor.hom ((modQuotientMap twice 6).hom (q 5)) = (4 : ZMod 6) := by
  rw [modQuotientMap_mk, factor_mk, twice_apply]
  decide

example : factor.hom
    ((modQuotientMap twice 6 ≫ modQuotientMap twice 6).hom (q 5)) =
      (2 : ZMod 6) := by
  change factor.hom (modQuotientMap twice 6 (modQuotientMap twice 6 (q 5))) = 2
  rw [modQuotientMap_mk, modQuotientMap_mk, factor_mk, twice_apply, twice_apply]
  decide

example : (modQuotientMap twice 6).hom (q 5) ≠ q 5 := by
  intro h
  have hh := congrArg factor.hom h
  rw [modQuotientMap_mk, factor_mk, factor_mk, twice_apply] at hh
  exact (by decide : (10 : ZMod 6) ≠ 5) hh

example : (modQuotientAdjunction 6).homEquiv A M factor = reduction := by
  rw [modQuotientAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  dsimp only [modQuotientHomEquiv]
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  exact modQuotientDesc_mk 6 reduction x

private abbrev M0 := ModuleCat.of (ZMod 0) (ZMod 0)
private def reduction0 :
    A ⟶ (forget₂ (ModuleCat (ZMod 0)) AddCommGrpCat).obj M0 :=
  AddCommGrpCat.ofHom (Int.castAddHom (ZMod 0))

example : (modQuotientDesc 0 reduction0).hom (modQuotientMk A 0 17) =
    (17 : ZMod 0) :=
  modQuotientDesc_mk 0 reduction0 17

example : modQuotientMk A 0 17 ≠ 0 := by
  intro h
  have hh := congrArg (modQuotientDesc 0 reduction0).hom h
  rw [modQuotientDesc_mk, map_zero] at hh
  change (17 : ZMod 0) = 0 at hh
  norm_num at hh

-- Native APIs apply to the quotient object without a carrier comparison isomorphism.
example : (q 5 : ModN ℤ 6) = ModN.mkQ 6 (5 : ℤ) := rfl

example : Finite (modQuotientObj A 6) := inferInstance

example : Nat.card (modQuotientObj A 6) = 6 := by
  change Nat.card (ModN ℤ 6) = 6
  rw [ModN.natCard_eq]
  simp

end MathlibExtTest.QuotientScalarAdjunction
