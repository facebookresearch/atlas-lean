/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ZeroDifferential
public import MathlibExt.Algebra.Homology.ZeroDifferentialHomology
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Tactic.NormNum

/-!
# Integer classes and the zero-differential homology comparison

The unit is projected from an independently formed native cycle. Multiplication
by two is the actual degree map of the canonical zero-differential complex.
The public natural comparison and equivalence recover its nonzero value.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ZeroDifferentialHomologyComparisonTests

private abbrev V := ModuleCat.{0} ℤ
private abbrev shape := ComplexShape.down ℕ

private def degreeFamily : GradedObject ℕ V := fun _ => ModuleCat.of ℤ ℤ

private def K : HomologicalComplex V shape :=
  (HomologicalComplex.zeroDifferentialFunctor (C := V) shape).obj degreeFamily

private theorem differentials_zero : ∀ i j, K.d i j = 0 :=
  HomologicalComplex.zeroDifferentialFunctor_obj_d degreeFamily

private def twice : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

private def twiceGraded : degreeFamily ⟶ degreeFamily := fun _ => twice

private def twiceComplex : K ⟶ K :=
  (HomologicalComplex.zeroDifferentialFunctor (C := V) shape).map twiceGraded

private theorem twice_degree_zero : (twiceComplex.f 0).hom (1 : ℤ) = (2 : ℤ) := by
  change ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) (1 : ℤ) = 2
  norm_num

private def zeroObject : HomologicalComplex.ZeroDifferential.Complexes V shape :=
  ⟨K, differentials_zero⟩

private def twiceZero : zeroObject ⟶ zeroObject :=
  ObjectProperty.homMk twiceComplex

private def rawUnitCycle : (K.sc 0).cycles :=
  ((K.sc 0).liftCycles (𝟙 (K.X 0))
    (by rw [Category.id_comp]; exact differentials_zero _ _)).hom (1 : ℤ)

private def unitClass : K.homology 0 :=
  ((K.sc 0).homologyπ).hom rawUnitCycle

private theorem unitClass_eq_native :
    unitClass =
      (HomologicalComplex.zeroDifferentialClassMap K 0 differentials_zero).hom (1 : ℤ) := rfl

private def nativeCoordinates : K.homology 0 ⟶ K.X 0 :=
  (HomologicalComplex.zeroDifferentialHomologyIso K 0 differentials_zero).hom

private def comparisonCoordinates : K.homology 0 ⟶ K.X 0 :=
  ((HomologicalComplex.ZeroDifferential.homologyNatIso V shape).hom.app zeroObject) 0

private theorem native_unit_value : nativeCoordinates.hom unitClass = (1 : ℤ) := by
  have h := HomologicalComplex.zeroDifferentialClassMap_homologyIso
    K 0 differentials_zero
  have hv := congrArg (fun f : K.X 0 ⟶ K.X 0 => f.hom (1 : ℤ)) h
  have hcomp :
      (((HomologicalComplex.zeroDifferentialClassMap K 0 differentials_zero) ≫
        (HomologicalComplex.zeroDifferentialHomologyIso K 0 differentials_zero).hom).hom)
          (1 : ℤ) =
      ((HomologicalComplex.zeroDifferentialHomologyIso K 0 differentials_zero).hom).hom
        ((HomologicalComplex.zeroDifferentialClassMap K 0 differentials_zero).hom (1 : ℤ)) :=
    ModuleCat.comp_apply (HomologicalComplex.zeroDifferentialClassMap K 0 differentials_zero)
      (HomologicalComplex.zeroDifferentialHomologyIso K 0 differentials_zero).hom (1 : ℤ)
  have hid : (𝟙 (K.X 0) : K.X 0 ⟶ K.X 0).hom (1 : ℤ) = (1 : ℤ) :=
    ModuleCat.id_apply _ _
  rw [hcomp, hid] at hv
  exact hv

private theorem comparison_eq_native : comparisonCoordinates = nativeCoordinates := rfl

private theorem comparison_square :
    HomologicalComplex.homologyMap twiceComplex 0 ≫ comparisonCoordinates =
      comparisonCoordinates ≫ twiceComplex.f 0 := by
  have h := (HomologicalComplex.ZeroDifferential.homologyNatIso V shape).hom.naturality
    twiceZero
  have h0 := congrArg (fun f :
      (HomologicalComplex.ZeroDifferential.homologyFunctor V shape).obj zeroObject ⟶
        (HomologicalComplex.ZeroDifferential.degrees V shape).obj zeroObject => f 0) h
  change HomologicalComplex.homologyMap twiceComplex 0 ≫ comparisonCoordinates =
    comparisonCoordinates ≫ twiceComplex.f 0 at h0
  exact h0

private theorem mapped_unit_value :
    comparisonCoordinates.hom
      ((HomologicalComplex.homologyMap twiceComplex 0).hom unitClass) = (2 : ℤ) := by
  have h := congrArg (fun f : K.homology 0 ⟶ K.X 0 => f.hom unitClass) comparison_square
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [comparison_eq_native, native_unit_value] at h
  exact h.trans twice_degree_zero

private theorem unitClass_nonzero : unitClass ≠ 0 := by
  intro h
  have hv := native_unit_value
  rw [h, map_zero] at hv
  change (0 : ℤ) = 1 at hv
  exact (by norm_num : (0 : ℤ) ≠ 1) hv

private theorem mappedClass_nonzero :
    (HomologicalComplex.homologyMap twiceComplex 0).hom unitClass ≠ 0 := by
  intro h
  have hv := mapped_unit_value
  rw [h, map_zero] at hv
  change (0 : ℤ) = 2 at hv
  exact (by norm_num : (0 : ℤ) ≠ 2) hv

example : nativeCoordinates.hom unitClass = (1 : ℤ) := native_unit_value

example : comparisonCoordinates.hom unitClass = (1 : ℤ) := by
  rw [comparison_eq_native]
  exact native_unit_value

example : (twiceComplex.f 0).hom (1 : ℤ) = (2 : ℤ) := twice_degree_zero

example :
    comparisonCoordinates.hom
      ((HomologicalComplex.homologyMap twiceComplex 0).hom unitClass) = (2 : ℤ) :=
  mapped_unit_value

example : unitClass ≠ 0 := unitClass_nonzero

example :
    (HomologicalComplex.homologyMap twiceComplex 0).hom unitClass ≠ 0 :=
  mappedClass_nonzero

example :
    HomologicalComplex.homologyMap twiceComplex 0 ≠ 0 := by
  intro h
  apply mappedClass_nonzero
  have hv := congrArg (fun f : K.homology 0 ⟶ K.homology 0 => f.hom unitClass) h
  simpa only [ModuleCat.hom_zero, LinearMap.zero_apply] using hv

example :
    HomologicalComplex.homologyMap twiceComplex 0 ≠ 𝟙 (K.homology 0) := by
  intro h
  have hv := mapped_unit_value
  rw [h, ModuleCat.hom_id, LinearMap.id_apply, comparison_eq_native, native_unit_value] at hv
  change (1 : ℤ) = 2 at hv
  exact (by norm_num : (1 : ℤ) ≠ 2) hv

example :
    comparisonCoordinates.hom
      ((HomologicalComplex.homologyMap (𝟙 K) 0).hom unitClass) = (1 : ℤ) := by
  rw [HomologicalComplex.homologyMap_id, ModuleCat.hom_id, LinearMap.id_apply,
    comparison_eq_native, native_unit_value]

example :
    ((HomologicalComplex.ZeroDifferential.homologyEquivalence V shape).functor.map
      twiceZero) 0 = HomologicalComplex.homologyMap twiceComplex 0 := rfl

example :
    comparisonCoordinates.hom
      ((((HomologicalComplex.ZeroDifferential.homologyEquivalence V shape).functor.map
        twiceZero) 0).hom unitClass) = (2 : ℤ) := mapped_unit_value

example :
    (HomologicalComplex.ZeroDifferential.fromGraded V shape).obj degreeFamily = zeroObject := rfl

end ZeroDifferentialHomologyComparisonTests
