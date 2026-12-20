/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarPrimaryPowerRefinement
public import MathlibExt.Algebra.Homology.ShortComplex.ScalarFiniteCRTMaps
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Integer primary-power CRT with nonzero original quotient classes

The actual integer cokernel of multiplication by thirty-six has its original
mod-four and mod-nine quotient coordinates. The explicit Bezout identity
`(-2) * 4 + 1 * 9 = 1` gives complementary classes detected as nine and
twenty-eight modulo thirty-six. The normalized primary-power chart agrees
with this chart without depending on a chosen Bezout algorithm. Native
`ZMod.chineseRemainder` supplies the corresponding ring-coordinate control.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.PrimaryPowerIntegerCRT

/-- The original integer coefficient object. -/
abbrev integerObject : ModuleCat ℤ := ModuleCat.of ℤ ℤ

/-- The original integer reduction to the finite coefficient ring. -/
def integerReduction (n : ℕ) : integerObject ⟶ ModuleCat.of ℤ (ZMod n) :=
  ModuleCat.ofHom (Int.castAddHom (ZMod n)).toIntLinearMap

/-- The original scalar vanishes under its original integer reduction. -/
lemma integerReduction_condition (n : ℕ) :
    ((n : ℤ) • 𝟙 integerObject) ≫ integerReduction n = 0 := by
  apply ModuleCat.hom_ext
  ext z
  change (((n : ℤ) * z : ℤ) : ZMod n) = 0
  simp [Int.cast_mul]

/-- The native cokernel descent is the original integer residue readout. -/
def residueReadout (n : ℕ) :
    cokernel ((n : ℤ) • 𝟙 integerObject) ⟶ ModuleCat.of ℤ (ZMod n) :=
  cokernel.desc _ (integerReduction n) (integerReduction_condition n)

/-- The residue readout retains the original quotient projection. -/
@[reassoc] lemma residueReadout_π (n : ℕ) :
    cokernel.π ((n : ℤ) • 𝟙 integerObject) ≫ residueReadout n = integerReduction n := by
  simp [residueReadout]

/-- The actual class of an original integer in its scalar cokernel. -/
def integerClass (n : ℕ) (z : ℤ) : cokernel ((n : ℤ) • 𝟙 integerObject) :=
  (cokernel.π ((n : ℤ) • 𝟙 integerObject)).hom z

/-- The actual residue descent reads the original integer representative. -/
lemma integerClass_readout (n : ℕ) (z : ℤ) :
    (residueReadout n).hom (integerClass n z) = (z : ZMod n) := by
  have H := congrArg (fun f => f.hom z) (residueReadout_π n)
  simpa only [integerClass, ModuleCat.hom_comp, LinearMap.comp_apply,
    integerReduction, ModuleCat.hom_ofHom, AddMonoidHom.coe_toIntLinearMap,
    Int.castAddHom_apply] using H

/-- The unit class in the actual cokernel of multiplication by thirty-six. -/
def unitThirtySix : cokernel ((36 : ℤ) • 𝟙 integerObject) := integerClass 36 1

/-- The original thirty-six quotient unit has nonzero residue. -/
lemma unitThirtySix_nonzero : unitThirtySix ≠ 0 := by
  intro h
  have H := integerClass_readout 36 1
  rw [show integerClass 36 1 = 0 from h, map_zero] at H
  norm_num at H

/-- The actual normalized CRT chart for the original four and nine scalar maps. -/
def integerCRT : cokernel ((36 : ℤ) • 𝟙 integerObject) ≅
    cokernel ((4 : ℤ) • 𝟙 integerObject) ⊞ cokernel ((9 : ℤ) • 𝟙 integerObject) :=
  scalarCoinvariantCRT integerObject 4 9 (-2) 1 (by norm_num)

/-- Original integer coprimality supplies the selected power chart. -/
lemma two_three_coprime : IsCoprime (2 : ℤ) 3 :=
  ⟨-1, 1, by norm_num⟩

/-- The selected primary-power chart equals the explicit normalized native chart. -/
lemma selectedPowerCRT_eq :
    scalarPrimaryCoinvariantCRT integerObject 2 3 2 2 two_three_coprime = integerCRT := by
  unfold scalarPrimaryCoinvariantCRT integerCRT
  apply scalarCoinvariantCRT_independent

/-- The first actual CRT coordinate reads the original mod-four unit class. -/
lemma integerCRT_unit_fst :
    (biprod.fst : _ ⟶ cokernel ((4 : ℤ) • 𝟙 integerObject)).hom
      (integerCRT.hom.hom unitThirtySix) = integerClass 4 1 := by
  have H := congrArg (fun f => f.hom (1 : ℤ))
    (scalarCoinvariantCRT_π_fst integerObject 4 9 (-2) 1 (by norm_num))
  simpa [integerCRT, unitThirtySix, integerClass, ModuleCat.hom_comp] using H

/-- The second actual CRT coordinate reads the original mod-nine unit class. -/
lemma integerCRT_unit_snd :
    (biprod.snd : _ ⟶ cokernel ((9 : ℤ) • 𝟙 integerObject)).hom
      (integerCRT.hom.hom unitThirtySix) = integerClass 9 1 := by
  have H := congrArg (fun f => f.hom (1 : ℤ))
    (scalarCoinvariantCRT_π_snd integerObject 4 9 (-2) 1 (by norm_num))
  simpa [integerCRT, unitThirtySix, integerClass, ModuleCat.hom_comp] using H

/-- The first CRT summand produces an actual complementary quotient class. -/
def firstPrimaryClass : cokernel ((36 : ℤ) • 𝟙 integerObject) :=
  integerCRT.inv.hom ((biprod.inl : cokernel ((4 : ℤ) • 𝟙 integerObject) ⟶ _).hom
    (integerClass 4 1))

/-- The second CRT summand produces the other actual complementary quotient class. -/
def secondPrimaryClass : cokernel ((36 : ℤ) • 𝟙 integerObject) :=
  integerCRT.inv.hom ((biprod.inr : cokernel ((9 : ℤ) • 𝟙 integerObject) ⟶ _).hom
    (integerClass 9 1))

/-- The first actual complementary class is detected as nine modulo thirty-six. -/
lemma firstPrimaryClass_readout : (residueReadout 36).hom firstPrimaryClass = (9 : ZMod 36) := by
  have H := congrArg (fun f => f.hom (1 : ℤ))
    (scalarCoinvariantCRT_π_inl_inv integerObject 4 9 (-2) 1 (by norm_num))
  have K := congrArg (residueReadout 36).hom H
  simpa [firstPrimaryClass, integerCRT, integerClass, ModuleCat.hom_comp,
    integerClass_readout, smul_eq_mul] using K

/-- The second actual complementary class is detected as twenty-eight modulo thirty-six. -/
lemma secondPrimaryClass_readout :
    (residueReadout 36).hom secondPrimaryClass = (28 : ZMod 36) := by
  have H := congrArg (fun f => f.hom (1 : ℤ))
    (scalarCoinvariantCRT_π_inr_inv integerObject 4 9 (-2) 1 (by norm_num))
  have K := congrArg (residueReadout 36).hom H
  norm_num [secondPrimaryClass, integerCRT, integerClass, ModuleCat.hom_comp,
    integerClass_readout, smul_eq_mul] at K ⊢
  exact K

/-- Both actual primary complementary classes are nonzero. -/
lemma primaryClasses_nonzero : firstPrimaryClass ≠ 0 ∧ secondPrimaryClass ≠ 0 := by
  constructor
  · intro h
    have H := firstPrimaryClass_readout
    rw [h, map_zero] at H
    norm_num at H
  · intro h
    have H := secondPrimaryClass_readout
    rw [h, map_zero] at H
    norm_num at H

/-- The negative Bezout coefficient is detected against the wrong positive value. -/
lemma secondPrimaryClass_wrong_sign :
    (residueReadout 36).hom secondPrimaryClass ≠ (8 : ZMod 36) := by
  rw [secondPrimaryClass_readout]
  norm_num

/-- Native ring CRT records the same original four and nine coefficient rings. -/
def nativeRingCRT : ZMod 36 ≃+* ZMod 4 × ZMod 9 := ZMod.chineseRemainder (by decide)

/-- The native ring CRT sends the nonzero original unit to both endpoint units. -/
lemma nativeRingCRT_unit : nativeRingCRT (1 : ZMod 36) = (1, 1) := nativeRingCRT.map_one

/-- The native ring CRT detects the original first complementary residue. -/
lemma nativeRingCRT_first : nativeRingCRT (9 : ZMod 36) = (1, 0) := by
  norm_num [nativeRingCRT, ZMod.chineseRemainder, ZMod.castHom_apply, Prod.ext_iff]

/-- The native ring CRT detects the original second complementary residue. -/
lemma nativeRingCRT_second : nativeRingCRT (28 : ZMod 36) = (0, 1) := by
  norm_num [nativeRingCRT, ZMod.chineseRemainder, ZMod.castHom_apply, Prod.ext_iff]

end MathlibExtTest.PrimaryPowerIntegerCRT
