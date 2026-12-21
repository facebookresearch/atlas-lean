/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.IntegerQuotientDerivedCoefficientClient
public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedShiftedUpperAmplitude
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

import Mathlib.Tactic.NormNum

/-!
# A sharp canonical upper-bound client over the integer quotient

The original singleton is concentrated in degree minus two. Exact restriction
from `ZMod 4` modules to integer modules has ordinary dimension zero. The
actual canonical cohomology unit carries its original unit and two to nonzero
classes at that sharp retained degree; all higher canonical targets vanish.

The canonical doubling coefficient component sends the unit class to the two
class, sends the two class to zero, and is itself nonzero with square zero.
The original degree-zero singleton also exercises shift by two and truncation
at minus one before that shift, with the retained ceilings minus two and
minus three. The underlying quotient ring remains nonflat over the integers.
-/

@[expose] public noncomputable section

namespace CategoryTheory.IntegerQuotientCanonicalUpperAmplitudeClient

open Limits IntegerQuotientDerivedCoefficientClient

/-- The quotient coefficient ring with four elements. -/
abbrev R := ZMod 4
/-- The free rank-one module over the quotient coefficient ring. -/
abbrev V : ModuleCat.{0} R := ModuleCat.of R R

local notation "F" => integerQuotientRestriction

/-- The original singleton cochain complex concentrated in degree minus two. -/
abbrev singleton : CochainComplex (ModuleCat.{0} R) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat.{0} R) (-2)).obj V

/-- The original degree-zero singleton used for the shift and truncation bounds. -/
abbrev zeroSingleton : CochainComplex (ModuleCat.{0} R) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj V

instance singleton_isLE_negTwo : singleton.IsLE (-2) := by infer_instance
instance zeroSingleton_isLE_zero : zeroSingleton.IsLE 0 := by infer_instance

/-- Sharp-degree cohomology of the termwise integer restriction of the singleton. -/
abbrev RawCohomology : ModuleCat.{0} ℤ :=
  ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj singleton).homology (-2)

/-- The raw sharp-degree chart is constructed entirely from the native
singleton and coefficient-complex isomorphisms. -/
def rawSharpIso : F.obj V ≅ RawCohomology :=
  (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (-2) (F.obj V)).symm ≪≫
    HomologicalComplex.homologyMapIso
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) (-2)).symm.app V)
      (-2)

/-- The raw sharp-degree class of one through the constructed singleton chart. -/
def rawOne : RawCohomology := rawSharpIso.hom.hom (1 : R)
/-- The raw sharp-degree class of two through the constructed singleton chart. -/
def rawTwo : RawCohomology := rawSharpIso.hom.hom (2 : R)

/-- The sharp-degree homology map of the original doubling coefficient transformation. -/
def rawCoefficient : RawCohomology ⟶ RawCohomology :=
  HomologicalComplex.homologyMap
    ((integerQuotientDouble.mapHomologicalComplex (ComplexShape.up ℤ)).app singleton) (-2)

lemma rawCoefficient_eq_double : rawCoefficient = 𝟙 RawCohomology + 𝟙 RawCohomology := by
  have hc : (integerQuotientDouble.mapHomologicalComplex (ComplexShape.up ℤ)).app singleton =
      𝟙 ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj singleton) +
        𝟙 ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj singleton) := by
    ext i
    rfl
  change (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) (-2)).map
      ((integerQuotientDouble.mapHomologicalComplex (ComplexShape.up ℤ)).app singleton) = _
  simp only [hc, Functor.map_add, Functor.map_id]

@[reassoc]
lemma rawSharpIso_coefficient : rawSharpIso.hom ≫ rawCoefficient =
    integerQuotientDouble.app V ≫ rawSharpIso.hom := by
  rw [rawCoefficient_eq_double]
  change rawSharpIso.hom ≫ (𝟙 RawCohomology + 𝟙 RawCohomology) =
    (𝟙 (F.obj V) + 𝟙 (F.obj V)) ≫ rawSharpIso.hom
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.comp_id, Category.id_comp]

/-- The dimension certificate is earned by the existing exact restriction
instances and the published ordinary exact-functor theorem. -/
lemma restriction_dimension_zero : F.HasOrdinaryRightDerivedDimensionLE 0 :=
  F.hasOrdinaryRightDerivedDimensionLE_zero_of_exact

section Canonical

universe wR wZ

variable [HasDerivedCategory.{wR} (ModuleCat.{0} R)]
  [HasDerivedCategory.{wZ} (ModuleCat.{0} ℤ)]

local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso (ModuleCat.{0} R) (ComplexShape.up ℤ))

/-- Sharp-degree cohomology of the actual canonical total right-derived singleton. -/
abbrev CanonicalCohomology : ModuleCat.{0} ℤ :=
  (DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) (-2)).obj
    (RF.obj (DerivedCategory.Q.obj singleton))

/-- These classes use the actual canonical cohomology unit, before choosing
any computing model. -/
def canonicalOne : CanonicalCohomology :=
  (F.totalRightDerivedCohomologyUnit singleton (-2)).hom rawOne

/-- The class of two under the actual canonical cohomology unit. -/
def canonicalTwo : CanonicalCohomology :=
  (F.totalRightDerivedCohomologyUnit singleton (-2)).hom rawTwo

/-- The sharp-degree component of the canonical total-derived doubling transformation. -/
def canonicalCoefficient : CanonicalCohomology ⟶ CanonicalCohomology :=
  (DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) (-2)).map
    ((Functor.totalRightDerivedCoefficient integerQuotientDouble).app
      (DerivedCategory.Q.obj singleton))

/-- Exactness maps the genuine quasi-isomorphism to a homology isomorphism.
The resulting chart is built with the actual canonical model chart, not
supplied as a desired output isomorphism. -/
def exactModelChart (I : CochainComplex (ModuleCat.{0} R) ℤ)
    (q : singleton ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    F.obj V ≅ CanonicalCohomology := by
  letI : QuasiIso q := hq
  letI : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q) := by infer_instance
  exact rawSharpIso ≪≫
    asIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q) (-2)) ≪≫
    (F.totalRightDerivedHomologyIsoOfKInjectiveModel singleton I q hq (-2)).symm

@[reassoc]
lemma exactModelChart_hom (I : CochainComplex (ModuleCat.{0} R) ℤ)
    (q : singleton ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    (exactModelChart I q hq).hom =
      rawSharpIso.hom ≫ F.totalRightDerivedCohomologyUnit singleton (-2) := by
  letI : QuasiIso q := hq
  letI : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q) := by infer_instance
  change rawSharpIso.hom ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q) (-2) ≫
        (F.totalRightDerivedHomologyIsoOfKInjectiveModel singleton I q hq (-2)).inv = _
  rw [← F.totalRightDerivedCohomologyUnit_comp_model singleton I q hq (-2)]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma exactModelChart_apply (I : CochainComplex (ModuleCat.{0} R) ℤ)
    (q : singleton ⟶ I) (hq : QuasiIso q) [I.IsKInjective] (x : R) :
    (exactModelChart I q hq).hom.hom x =
      (F.totalRightDerivedCohomologyUnit singleton (-2)).hom (rawSharpIso.hom.hom x) := by
  rw [exactModelChart_hom]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]

lemma exactModelChart_apply_one (I : CochainComplex (ModuleCat.{0} R) ℤ)
    (q : singleton ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    (exactModelChart I q hq).hom.hom (1 : R) = canonicalOne := by
  simpa only [rawOne, canonicalOne] using exactModelChart_apply I q hq (1 : R)

lemma exactModelChart_apply_two (I : CochainComplex (ModuleCat.{0} R) ℤ)
    (q : singleton ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    (exactModelChart I q hq).hom.hom (2 : R) = canonicalTwo := by
  simpa only [rawTwo, canonicalTwo] using exactModelChart_apply I q hq (2 : R)

/-- Every actual model chart reads the same original unit and two. -/
lemma exactModelChart_read_one (I : CochainComplex (ModuleCat.{0} R) ℤ)
    (q : singleton ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    (exactModelChart I q hq).inv.hom canonicalOne = (1 : R) := by
  have h := ConcreteCategory.congr_hom (exactModelChart I q hq).hom_inv_id (1 : R)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h
  rw [exactModelChart_apply_one I q hq] at h
  exact h

lemma exactModelChart_read_two (I : CochainComplex (ModuleCat.{0} R) ℤ)
    (q : singleton ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    (exactModelChart I q hq).inv.hom canonicalTwo = (2 : R) := by
  have h := ConcreteCategory.congr_hom (exactModelChart I q hq).hom_inv_id (2 : R)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h
  rw [exactModelChart_apply_two I q hq] at h
  exact h

/-- The sharp-degree class cannot be zero: the actual chart reads it as one. -/
lemma canonicalOne_ne_zero : canonicalOne ≠ 0 := by
  intro hz
  obtain ⟨I, q, hInj, hKI, hq⟩ :=
    CochainComplex.exists_termwiseInjective_kInjective_model (C := ModuleCat.{0} R) singleton
  letI : I.IsKInjective := hKI
  have h := exactModelChart_read_one I q hq
  rw [hz, map_zero] at h
  exact (by decide : (0 : R) ≠ 1) h

lemma canonicalTwo_ne_zero : canonicalTwo ≠ 0 := by
  intro hz
  obtain ⟨I, q, hInj, hKI, hq⟩ :=
    CochainComplex.exists_termwiseInjective_kInjective_model (C := ModuleCat.{0} R) singleton
  letI : I.IsKInjective := hKI
  have h := exactModelChart_read_two I q hq
  rw [hz, map_zero] at h
  exact (by decide : (0 : R) ≠ 2) h

lemma canonicalOne_ne_two : canonicalOne ≠ canonicalTwo := by
  intro hxy
  obtain ⟨I, q, hInj, hKI, hq⟩ :=
    CochainComplex.exists_termwiseInjective_kInjective_model (C := ModuleCat.{0} R) singleton
  letI : I.IsKInjective := hKI
  have h := congrArg (fun x : CanonicalCohomology => (exactModelChart I q hq).inv.hom x) hxy
  rw [exactModelChart_read_one I q hq, exactModelChart_read_two I q hq] at h
  exact (by decide : (1 : R) ≠ 2) h

/-- The actual coefficient component is intertwined with original doubling
by the exact-model chart and the canonical unit coefficient square. -/
@[reassoc]
lemma exactModelChart_coefficient (I : CochainComplex (ModuleCat.{0} R) ℤ)
    (q : singleton ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    (exactModelChart I q hq).hom ≫ canonicalCoefficient =
      integerQuotientDouble.app V ≫ (exactModelChart I q hq).hom := by
  have hu := Functor.totalRightDerivedCohomologyUnit_coefficient_naturality_app
    integerQuotientDouble singleton (-2)
  change rawCoefficient ≫ F.totalRightDerivedCohomologyUnit singleton (-2) =
    F.totalRightDerivedCohomologyUnit singleton (-2) ≫ canonicalCoefficient at hu
  simp only [exactModelChart_hom, Category.assoc]
  rw [← hu, ← Category.assoc, rawSharpIso_coefficient, Category.assoc]

lemma canonicalCoefficient_one : canonicalCoefficient.hom canonicalOne = canonicalTwo := by
  obtain ⟨I, q, hInj, hKI, hq⟩ :=
    CochainComplex.exists_termwiseInjective_kInjective_model (C := ModuleCat.{0} R) singleton
  letI : I.IsKInjective := hKI
  have h := ConcreteCategory.congr_hom (exactModelChart_coefficient I q hq) (1 : R)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  have htwo : (integerQuotientDouble.app V).hom (1 : R) = (2 : R) := by
    rw [integerQuotientDouble_app_apply]
    norm_num
  rw [exactModelChart_apply_one I q hq, htwo, exactModelChart_apply_two I q hq] at h
  exact h

lemma canonicalCoefficient_two : canonicalCoefficient.hom canonicalTwo = 0 := by
  obtain ⟨I, q, hInj, hKI, hq⟩ :=
    CochainComplex.exists_termwiseInjective_kInjective_model (C := ModuleCat.{0} R) singleton
  letI : I.IsKInjective := hKI
  have h := ConcreteCategory.congr_hom (exactModelChart_coefficient I q hq) (2 : R)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  have hzero : (integerQuotientDouble.app V).hom (2 : R) = (0 : R) := by
    rw [integerQuotientDouble_app_apply]
    norm_num
  rw [exactModelChart_apply_two I q hq, hzero, map_zero] at h
  exact h

/-- The canonical coefficient map itself has square zero, proved through the
actual chart from the original coefficient composition law. -/
lemma canonicalCoefficient_comp_self : canonicalCoefficient ≫ canonicalCoefficient = 0 := by
  obtain ⟨I, q, hInj, hKI, hq⟩ :=
    CochainComplex.exists_termwiseInjective_kInjective_model (C := ModuleCat.{0} R) singleton
  letI : I.IsKInjective := hKI
  have hc := exactModelChart_coefficient I q hq
  have hs := congrArg (fun η : F ⟶ F => η.app V) integerQuotientDouble_comp_self
  change integerQuotientDouble.app V ≫ integerQuotientDouble.app V = 0 at hs
  apply (cancel_epi (exactModelChart I q hq).hom).mp
  rw [comp_zero, ← Category.assoc, hc, Category.assoc, hc, ← Category.assoc, hs, zero_comp]

lemma canonicalCoefficient_ne_zero : canonicalCoefficient ≠ 0 := by
  intro hz
  have h := canonicalCoefficient_one
  rw [hz, ModuleCat.hom_zero, LinearMap.zero_apply] at h
  exact canonicalTwo_ne_zero h.symm

lemma canonicalCoefficient_ne_id : canonicalCoefficient ≠ 𝟙 CanonicalCohomology := by
  intro hid
  have h := canonicalCoefficient_one
  rw [hid, ModuleCat.hom_id, LinearMap.id_apply] at h
  exact canonicalOne_ne_two h

/-- The actual canonical target is nonzero at the sharp retained bound. -/
lemma sharpTarget_not_isZero : ¬ IsZero CanonicalCohomology := by
  intro hz
  have hid : (𝟙 CanonicalCohomology : CanonicalCohomology ⟶ CanonicalCohomology) = 0 :=
    (IsZero.iff_id_eq_zero _).1 hz
  have h := ConcreteCategory.congr_hom hid canonicalOne
  simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h
  exact canonicalOne_ne_zero h

/-- The strict inequality is sharp: only degrees above minus two vanish. -/
lemma aboveSharp_isZero (n : ℤ) (hn : (-2 : ℤ) < n) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) n).obj
      (RF.obj (DerivedCategory.Q.obj singleton))) := by
  apply F.isZero_totalRightDerivedHomology_of_isLE restriction_dimension_zero singleton (-2) n
  simpa only [Nat.cast_zero, add_zero] using hn

lemma aboveSharp_unit_eq_zero (n : ℤ) (hn : (-2 : ℤ) < n) :
    F.totalRightDerivedCohomologyUnit singleton n = 0 := by
  apply F.totalRightDerivedCohomologyUnit_eq_zero_of_isLE
    restriction_dimension_zero singleton (-2) n
  simpa only [Nat.cast_zero, add_zero] using hn

lemma aboveSharp_coefficient_eq_zero (n : ℤ) (hn : (-2 : ℤ) < n) :
    (DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) n).map
      ((Functor.totalRightDerivedCoefficient integerQuotientDouble).app
        (DerivedCategory.Q.obj singleton)) = 0 := by
  apply Functor.totalRightDerivedCoefficient_homologyMap_eq_zero_of_target_isLE
    integerQuotientDouble restriction_dimension_zero singleton (-2) n
  simpa only [Nat.cast_zero, add_zero] using hn

/-- The original degree-zero singleton shifted by two uses ceiling minus two,
through the new canonical shifted consumer. -/
lemma shiftTwo_aboveNegTwo_isZero (n : ℤ) (hn : (-2 : ℤ) < n) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) n).obj
      (RF.obj (DerivedCategory.Q.obj (zeroSingleton⟦(2 : ℤ)⟧)))) := by
  apply F.isZero_totalRightDerivedHomology_shift_of_isLE
    restriction_dimension_zero zeroSingleton 0 2 n
  have hbound : (0 : ℤ) - 2 + ((0 : ℕ) : ℤ) = (-2 : ℤ) := by norm_num
  simpa only [hbound] using hn

/-- Truncation at minus one BEFORE shift by two uses ceiling minus three. -/
lemma truncBeforeShift_aboveNegThree_isZero (n : ℤ) (hn : (-3 : ℤ) < n) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) n).obj
      (RF.obj (DerivedCategory.Q.obj ((zeroSingleton.truncLE (-1))⟦(2 : ℤ)⟧)))) := by
  apply F.isZero_totalRightDerivedHomology_truncLE_shift
    restriction_dimension_zero zeroSingleton (-1) 2 n
  have hbound : (-1 : ℤ) - 2 + ((0 : ℕ) : ℤ) = (-3 : ℤ) := by norm_num
  simpa only [hbound] using hn

lemma truncBeforeShift_atNegTwo_isZero :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) (-2)).obj
      (RF.obj (DerivedCategory.Q.obj ((zeroSingleton.truncLE (-1))⟦(2 : ℤ)⟧)))) :=
  truncBeforeShift_aboveNegThree_isZero (-2) (by norm_num)

lemma truncBeforeShift_unit_atNegTwo_eq_zero :
    F.totalRightDerivedCohomologyUnit ((zeroSingleton.truncLE (-1))⟦(2 : ℤ)⟧) (-2) = 0 := by
  apply F.totalRightDerivedCohomologyUnit_truncLE_shift_eq_zero
    restriction_dimension_zero zeroSingleton (-1) 2 (-2)
  norm_num

/-- The concrete canonical coefficient behavior is nonzero and square zero,
with the original unit and two distinguished at the sharp degree. -/
theorem sharpCanonicalCoefficient_regression :
    canonicalOne ≠ 0 ∧ canonicalTwo ≠ 0 ∧
      canonicalCoefficient.hom canonicalOne = canonicalTwo ∧
      canonicalCoefficient.hom canonicalTwo = 0 ∧
      canonicalCoefficient ≫ canonicalCoefficient = 0 ∧ canonicalCoefficient ≠ 0 :=
  ⟨canonicalOne_ne_zero, canonicalTwo_ne_zero, canonicalCoefficient_one,
    canonicalCoefficient_two, canonicalCoefficient_comp_self, canonicalCoefficient_ne_zero⟩

end Canonical

/-- The ring used by this exact restriction client is genuinely nonflat over
integers, as established by the original supported coefficient client. -/
example : ¬ Module.Flat ℤ R := integerQuotient_not_flat

end CategoryTheory.IntegerQuotientCanonicalUpperAmplitudeClient
