/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Data.ZMod.Basic
import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovSingleUnit
import Mathlib.Tactic

/-!
# An integral three-torsion Postnikov infinity witness

The identity coefficient on the singleton integral module Z/3 has a genuine
nonzero corner infinity class. The canonical native singleton unit and the
original Postnikov corner identify that class with one. Scalar three kills
it; scalar two preserves a nonzero, different class.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence

namespace PostnikovCornerIntegerTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of ℤ (ZMod 3)
local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard C

private abbrev X : DerivedCategory.Plus C :=
  (DerivedCategory.Plus.singleFunctor C 0).obj A

private abbrev E : SpectralSequence C integerCohomologicalShape 2 :=
  (𝟭 C).nativeRightDerivedPostnikovSpectralSequence X

private abbrev V : C := nativeInfinityPage E (0, 0)

private abbrev e : V ≅ A :=
  (𝟭 C).nativeRightDerivedPostnikovSingleInfinityIso A

private def z : V := e.inv (1 : ZMod 3)

/-- **Decoded original corner class.** The actual infinity class is sent
to one by the earned singleton-corner comparison.

Source: derived here. -/
private theorem decode : e.hom z = (1 : ZMod 3) := by
  have h := ConcreteCategory.congr_hom e.inv_hom_id (1 : ZMod 3)
  simpa only [z, ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

/-- **Nonzero genuine infinity class.** The explicit class cannot vanish,
because its decoded integral residue is one.

Source: derived here. -/
private theorem z_ne_zero : z ≠ 0 := by
  intro hz
  have h := congrArg (fun x => e.hom x) hz
  rw [decode] at h
  rw [map_zero] at h
  norm_num at h

private theorem e_injective : Function.Injective e.hom :=
  (ModuleCat.mono_iff_injective e.hom).mp inferInstance

/-- **Scalar-three annihilation.** The earned corner comparison is integral
linear, so three annihilates the actual infinity witness.

Source: derived here. -/
private theorem three_smul_z : (3 : ℤ) • z = 0 := by
  apply e_injective
  have h : e.hom ((3 : ℤ) • z) = (3 : ℤ) • e.hom z := e.hom.hom.map_smul _ _
  rw [h, decode, map_zero]
  norm_num

/-- **Scalar-two nonvanishing.** Twice the actual corner witness remains
nonzero, as its decoded value is two modulo three.

Source: derived here. -/
private theorem two_smul_z_ne_zero : (2 : ℤ) • z ≠ 0 := by
  intro hz
  have h := congrArg (fun x => e.hom x) hz
  have hlin : e.hom ((2 : ℤ) • z) = (2 : ℤ) • e.hom z := e.hom.hom.map_smul _ _
  rw [hlin, decode, map_zero] at h
  norm_num at h

/-- **Scalar-two changes the class.** The same actual witness distinguishes
one from two under its canonical residue reader.

Source: derived here. -/
private theorem two_smul_z_ne_z : (2 : ℤ) • z ≠ z := by
  intro hz
  have h := congrArg (fun x => e.hom x) hz
  have hlin : e.hom ((2 : ℤ) • z) = (2 : ℤ) • e.hom z := e.hom.hom.map_smul _ _
  rw [hlin, decode] at h
  norm_num at h

example : e.hom z = (1 : ZMod 3) := decode
example : z ≠ 0 := z_ne_zero
example : (3 : ℤ) • z = 0 := three_smul_z
example : (2 : ℤ) • z ≠ 0 := two_smul_z_ne_zero
example : (2 : ℤ) • z ≠ z := two_smul_z_ne_z
example : ¬ IsZero V := by
  intro h
  have hz := ConcreteCategory.congr_hom (h.eq_of_src (𝟙 V) 0) z
  exact z_ne_zero (by simpa using hz)

/-- **Original singleton-unit route.** The inverse infinity comparison
uses the actual native unit followed by the original corner inverse.

Source: derived here. -/
example : e.inv =
    (Functor.RightDerivedFunctorPlusSingle.singleUnit (𝟭 C) 0).app A ≫
      ((𝟭 C).nativeRightDerivedPostnikovCornerInfinityIso X 0).inv :=
  (𝟭 C).nativeRightDerivedPostnikovSingleInfinityIso_inv A

end PostnikovCornerIntegerTests
