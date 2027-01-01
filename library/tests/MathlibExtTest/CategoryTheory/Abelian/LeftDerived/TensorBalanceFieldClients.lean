/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Abelian.LeftDerived.BifunctorBalance
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.Tactic.NormNum

/-!
# Rational tensor balance and augmentation coordinates

The bifunctor is tensor product of rational vector spaces, covariant in both variables.
Freeness over the field gives flatness; the native flat-tensor exactness lemmas earn both
homology-preservation premises of `balanceIso`. The raw tensor `1 ⊗ 2` defines a nonzero
degree-zero derived class independently of balance. Multiplication by three in the second
variable changes its coordinate from two to six, and the actual balance map respects that map.
Both degree-one augmentation restrictions preserve independently formed nonzero tensors.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Functor.LeftDerivedBalance
open scoped TensorProduct

namespace HorseshoeCartanReviewClients.TensorBalanceField

private abbrev MC := ModuleCat.{0} ℚ
private abbrev V : MC := ModuleCat.of ℚ ℚ
private abbrev F : MC ⥤ MC ⥤ MC := curriedTensor MC
private abbrev c := ComplexShape.down ℕ

attribute [local instance] flippedAdditive flippedObjAdditive

/-- These exactness premises use field freeness and the native flat-tensor theorems. -/
private def tensorExactLeft (X : MC) (_ : Projective X) : (F.obj X).PreservesHomology := by
  letI : Module.Free ℚ X := inferInstance
  letI : Module.Flat ℚ X := inferInstance
  exact Functor.preservesHomology_of_map_exact (tensorLeft X)
    (Module.Flat.lTensor_shortComplex_exact X)

private def tensorExactRight (Y : MC) (_ : Projective Y) : (F.flip.obj Y).PreservesHomology := by
  letI : Module.Free ℚ Y := inferInstance
  letI : Module.Flat ℚ Y := inferInstance
  exact Functor.preservesHomology_of_map_exact (tensorRight Y)
    (Module.Flat.rTensor_shortComplex_exact Y)

private def P : ProjectiveResolution V := ProjectiveResolution.self V

private lemma self_π_zero : P.π.f 0 = 𝟙 V := rfl

private def degreeOne : ChainComplex MC ℕ := (HomologicalComplex.single MC c 1).obj V
private def degreeOneIso : degreeOne.X 1 ≅ V := HomologicalComplex.singleObjXSelf c 1 V

private lemma degreeOne_roundtrip (r : ℚ) :
    degreeOneIso.hom.hom (degreeOneIso.inv.hom r) = r :=
  ConcreteCategory.congr_hom degreeOneIso.inv_hom_id r

private def rightGenerator : (F.obj (degreeOne.X 1)).obj V :=
  degreeOneIso.inv.hom (1 : ℚ) ⊗ₜ[ℚ] (2 : ℚ)

private def leftGenerator : (F.obj V).obj (degreeOne.X 1) :=
  (1 : ℚ) ⊗ₜ[ℚ] degreeOneIso.inv.hom (2 : ℚ)

private def rightDetector : ((F.obj (degreeOne.X 1)).obj V) →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp
    (TensorProduct.map degreeOneIso.hom.hom (LinearMap.id : ℚ →ₗ[ℚ] ℚ))

private def leftDetector : ((F.obj V).obj (degreeOne.X 1)) →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℚ] ℚ) degreeOneIso.hom.hom)

private lemma rightGenerator_value : rightDetector rightGenerator = 2 := by
  let f : degreeOne.X 1 →ₗ[ℚ] ℚ := degreeOneIso.hom.hom
  let g : ℚ →ₗ[ℚ] ℚ := LinearMap.id
  let x : degreeOne.X 1 := degreeOneIso.inv.hom (1 : ℚ)
  have hmap : TensorProduct.map f g (x ⊗ₜ[ℚ] (2 : ℚ)) = f x ⊗ₜ[ℚ] g 2 :=
    TensorProduct.map_tmul f g x (2 : ℚ)
  have hword : f x ⊗ₜ[ℚ] g 2 = (1 : ℚ) ⊗ₜ[ℚ] (2 : ℚ) :=
    congrArg₂ (fun a b : ℚ => a ⊗ₜ[ℚ] b) (degreeOne_roundtrip 1) (show g 2 = 2 from rfl)
  have hvalue : (TensorProduct.lid ℚ ℚ) ((1 : ℚ) ⊗ₜ[ℚ] (2 : ℚ)) = 2 :=
    (TensorProduct.lid_tmul (R := ℚ) (2 : ℚ) (1 : ℚ)).trans (one_smul ℚ (2 : ℚ))
  change (TensorProduct.lid ℚ ℚ) (TensorProduct.map f g (x ⊗ₜ[ℚ] (2 : ℚ))) = 2
  exact (congrArg (fun t : ℚ ⊗[ℚ] ℚ => (TensorProduct.lid ℚ ℚ) t)
    (hmap.trans hword)).trans hvalue

private lemma leftGenerator_value : leftDetector leftGenerator = 2 := by
  let f : ℚ →ₗ[ℚ] ℚ := LinearMap.id
  let g : degreeOne.X 1 →ₗ[ℚ] ℚ := degreeOneIso.hom.hom
  let x : degreeOne.X 1 := degreeOneIso.inv.hom (2 : ℚ)
  have hmap : TensorProduct.map f g ((1 : ℚ) ⊗ₜ[ℚ] x) = f 1 ⊗ₜ[ℚ] g x :=
    TensorProduct.map_tmul f g (1 : ℚ) x
  have hword : f 1 ⊗ₜ[ℚ] g x = (1 : ℚ) ⊗ₜ[ℚ] (2 : ℚ) :=
    congrArg₂ (fun a b : ℚ => a ⊗ₜ[ℚ] b) (show f 1 = 1 from rfl) (degreeOne_roundtrip 2)
  have hvalue : (TensorProduct.lid ℚ ℚ) ((1 : ℚ) ⊗ₜ[ℚ] (2 : ℚ)) = 2 :=
    (TensorProduct.lid_tmul (R := ℚ) (2 : ℚ) (1 : ℚ)).trans (one_smul ℚ (2 : ℚ))
  change (TensorProduct.lid ℚ ℚ) (TensorProduct.map f g ((1 : ℚ) ⊗ₜ[ℚ] x)) = 2
  exact (congrArg (fun t : ℚ ⊗[ℚ] ℚ => (TensorProduct.lid ℚ ℚ) t)
    (hmap.trans hword)).trans hvalue

private def rightWord : (HomologicalComplex.mapBifunctor degreeOne P.complex F c).X 1 :=
  (HomologicalComplex.ιMapBifunctor degreeOne P.complex F c 1 0 1 (by decide)).hom
    rightGenerator

private def leftWord : (HomologicalComplex.mapBifunctor P.complex degreeOne F c).X 1 :=
  (HomologicalComplex.ιMapBifunctor P.complex degreeOne F c 0 1 1 (by decide)).hom
    leftGenerator

/-- The actual `(1,0)` restriction of the right augmentation has nonzero value two. -/
example : ((rightAugmentation F degreeOne P).f 1).hom rightWord = rightGenerator ∧
    rightDetector (((rightAugmentation F degreeOne P).f 1).hom rightWord) = 2 ∧
    rightGenerator ≠ 0 := by
  have hm : HomologicalComplex.ιMapBifunctor degreeOne P.complex F c 1 0 1 (by decide) ≫
      (rightAugmentation F degreeOne P).f 1 = 𝟙 ((F.obj (degreeOne.X 1)).obj V) := by
    have hπ := congrArg (fun f : V ⟶ V => (F.obj (degreeOne.X 1)).map f) self_π_zero
    exact (ι_rightAugmentation F degreeOne P 1).trans
      (hπ.trans ((F.obj (degreeOne.X 1)).map_id V))
  have hv := ConcreteCategory.congr_hom hm rightGenerator
  change ((rightAugmentation F degreeOne P).f 1).hom rightWord = rightGenerator at hv
  refine ⟨hv, ?_, ?_⟩
  · rw [hv]
    exact rightGenerator_value
  · intro h
    have hd := rightGenerator_value
    rw [h, map_zero] at hd
    norm_num at hd

/-- The `(0,1)` restriction of the left augmentation has positive value two. -/
example : ((leftAugmentation F P degreeOne).f 1).hom leftWord = leftGenerator ∧
    leftDetector (((leftAugmentation F P degreeOne).f 1).hom leftWord) = 2 ∧
    leftGenerator ≠ 0 := by
  have hm : HomologicalComplex.ιMapBifunctor P.complex degreeOne F c 0 1 1 (by decide) ≫
      (leftAugmentation F P degreeOne).f 1 = 𝟙 ((F.obj V).obj (degreeOne.X 1)) := by
    have hπ := congrArg (fun f : V ⟶ V => (F.map f).app (degreeOne.X 1)) self_π_zero
    have hid := congrArg (fun η : F.obj V ⟶ F.obj V => η.app (degreeOne.X 1)) (F.map_id V)
    exact (ι_leftAugmentation F P degreeOne 1).trans (hπ.trans hid)
  have hv := ConcreteCategory.congr_hom hm leftGenerator
  change ((leftAugmentation F P degreeOne).f 1).hom leftWord = leftGenerator at hv
  refine ⟨hv, ?_, ?_⟩
  · rw [hv]
    exact leftGenerator_value
  · intro h
    have hd := leftGenerator_value
    rw [h, map_zero] at hd
    norm_num at hd

private def K : ChainComplex MC ℕ := ((F.obj V).mapHomologicalComplex c).obj P.complex

private lemma K_d_zero : K.d 0 0 = 0 := K.shape 0 0 (by decide)

private lemma K_d_one : K.d 1 0 = 0 := by
  change (F.obj V).map (P.complex.d 1 0) = 0
  have hd : P.complex.d 1 0 = 0 := by simp [P, ProjectiveResolution.self] <;> rfl
  exact (congrArg (fun f : P.complex.X 1 ⟶ P.complex.X 0 => (F.obj V).map f) hd).trans
    ((F.obj V).map_zero (P.complex.X 1) (P.complex.X 0))

/-- The degree-zero raw tensor enters the native kernel of the actual zero differential. -/
private def cycleLift : K.X 0 ⟶ K.cycles 0 :=
  K.liftCycles (𝟙 (K.X 0)) 0 (by simp)
    (by simpa only [Category.id_comp] using K_d_zero)

private def rawCycle (r : ℚ) : K.cycles 0 := cycleLift.hom ((1 : ℚ) ⊗ₜ[ℚ] r)
private def rawClass (r : ℚ) : K.homology 0 := (K.homologyπ 0).hom (rawCycle r)

private lemma rawCycle_inclusion (r : ℚ) :
    (K.iCycles 0).hom (rawCycle r) = (1 : ℚ) ⊗ₜ[ℚ] r := by
  have hcomp : cycleLift ≫ K.iCycles 0 = 𝟙 (K.X 0) := by
    simp only [cycleLift, HomologicalComplex.liftCycles_i]
  change (cycleLift ≫ K.iCycles 0).hom ((1 : ℚ) ⊗ₜ[ℚ] r) = _
  exact (congrArg (fun f : K.X 0 ⟶ K.X 0 => f.hom ((1 : ℚ) ⊗ₜ[ℚ] r)) hcomp).trans rfl

/-- Its homology decoder uses the earned zero incoming differential of the self resolution. -/
private def homologyDecode : K.homology 0 ⟶ K.X 0 :=
  (K.isoHomologyπ 1 0 (by simp) K_d_one).inv ≫ K.iCycles 0

private lemma π_decode : K.homologyπ 0 ≫ homologyDecode = K.iCycles 0 := by
  simp only [homologyDecode, ← Category.assoc, HomologicalComplex.isoHomologyπ_hom_inv_id,
    Category.id_comp]

private def resolutionComparison := P.isoLeftDerivedObj (F.obj V) 0

private def secondClass (r : ℚ) : ((deriveSecond F 0).obj V).obj V :=
  resolutionComparison.inv.hom (rawClass r)

private def secondDetector : ((deriveSecond F 0).obj V).obj V ⟶ V :=
  resolutionComparison.hom ≫ homologyDecode ≫ ModuleCat.ofHom (TensorProduct.lid ℚ ℚ).toLinearMap

private lemma resolutionComparison_class (r : ℚ) :
    resolutionComparison.hom.hom (secondClass r) = rawClass r :=
  ConcreteCategory.congr_hom resolutionComparison.inv_hom_id (rawClass r)

private lemma secondDetector_value (r : ℚ) : secondDetector.hom (secondClass r) = r := by
  have hp := ConcreteCategory.congr_hom π_decode (rawCycle r)
  change homologyDecode.hom (rawClass r) = (K.iCycles 0).hom (rawCycle r) at hp
  change (TensorProduct.lid ℚ ℚ)
    (homologyDecode.hom (resolutionComparison.hom.hom (secondClass r))) = r
  simp only [resolutionComparison_class, hp, rawCycle_inclusion, TensorProduct.lid_tmul, one_smul]

private lemma secondClass_ne_zero (r : ℚ) (hr : r ≠ 0) : secondClass r ≠ 0 := by
  intro h
  have hv := secondDetector_value r
  rw [h, map_zero] at hv
  exact hr hv.symm

private def triple : V ⟶ V :=
  ModuleCat.ofHom ((3 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))

private lemma triple_apply (r : ℚ) : triple.hom r = 3 * r := by
  simp [triple, smul_eq_mul]

private lemma triple_ne_id : triple ≠ 𝟙 V := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : ℚ)
  norm_num [triple, smul_eq_mul] at hv

private def scalarLift : P.complex ⟶ P.complex := (ChainComplex.single₀ MC).map triple
private def tripleChains : K ⟶ K := ((F.obj V).mapHomologicalComplex c).map scalarLift

private lemma tripleChains_zero : tripleChains.f 0 = (F.obj V).map triple := by
  change (F.obj V).map (((ChainComplex.single₀ MC).map triple).f 0) = _
  exact congrArg (fun f : V ⟶ V => (F.obj V).map f) (ChainComplex.single₀_map_f_zero triple)

private lemma tripleChains_word (r : ℚ) :
    (tripleChains.f 0).hom ((1 : ℚ) ⊗ₜ[ℚ] r) = (1 : ℚ) ⊗ₜ[ℚ] (3 * r) := by
  have hmap : tripleChains.f 0 = V ◁ triple := tripleChains_zero
  have hword := congrArg (fun f : (V ⊗ V) ⟶ (V ⊗ V) => f.hom ((1 : ℚ) ⊗ₜ[ℚ] r)) hmap
  have hwhisker := ModuleCat.MonoidalCategory.whiskerLeft_apply V triple (show V from (1 : ℚ))
    (show V from r)
  change (V ◁ triple).hom ((1 : ℚ) ⊗ₜ[ℚ] r) = (1 : ℚ) ⊗ₜ[ℚ] triple.hom r at hwhisker
  exact hword.trans (hwhisker.trans (congrArg (fun x : ℚ => (1 : ℚ) ⊗ₜ[ℚ] x) (triple_apply r)))

private lemma tripleCycles_value (r : ℚ) :
    (HomologicalComplex.cyclesMap tripleChains 0).hom (rawCycle r) = rawCycle (3 * r) := by
  apply (ModuleCat.mono_iff_injective (K.iCycles 0)).mp inferInstance
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i tripleChains 0) (rawCycle r)
  change (K.iCycles 0).hom ((HomologicalComplex.cyclesMap tripleChains 0).hom (rawCycle r)) =
    (tripleChains.f 0).hom ((K.iCycles 0).hom (rawCycle r)) at h
  have hword := congrArg (fun z : K.X 0 => (tripleChains.f 0).hom z) (rawCycle_inclusion r)
  exact h.trans (hword.trans ((tripleChains_word r).trans (rawCycle_inclusion (3 * r)).symm))

private lemma tripleHomology_value (r : ℚ) :
    (HomologicalComplex.homologyMap tripleChains 0).hom (rawClass r) = rawClass (3 * r) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality tripleChains 0) (rawCycle r)
  change (HomologicalComplex.homologyMap tripleChains 0).hom (rawClass r) =
    (K.homologyπ 0).hom ((HomologicalComplex.cyclesMap tripleChains 0).hom (rawCycle r)) at h
  exact h.trans (congrArg (K.homologyπ 0).hom (tripleCycles_value r))

private lemma second_map_class (r : ℚ) :
    (((deriveSecond F 0).obj V).map triple).hom (secondClass r) = secondClass (3 * r) := by
  apply (ModuleCat.mono_iff_injective resolutionComparison.hom).mp inferInstance
  have hc : scalarLift.f 0 ≫ P.π.f 0 = P.π.f 0 ≫ triple := by
    change scalarLift.f 0 ≫ (𝟙 V) = (𝟙 V) ≫ triple
    have hzero : scalarLift.f 0 = triple := ChainComplex.single₀_map_f_zero triple
    exact (congrArg (fun f : V ⟶ V => f ≫ 𝟙 V) hzero).trans
      ((Category.comp_id triple).trans (Category.id_comp triple).symm)
  have h := ConcreteCategory.congr_hom
    (ProjectiveResolution.isoLeftDerivedObj_hom_naturality triple P P scalarLift hc (F.obj V) 0)
    (secondClass r)
  change resolutionComparison.hom.hom
      ((((deriveSecond F 0).obj V).map triple).hom (secondClass r)) =
    (HomologicalComplex.homologyMap tripleChains 0).hom
      (resolutionComparison.hom.hom (secondClass r)) at h
  have hclass := congrArg
    (fun z : K.homology 0 => (HomologicalComplex.homologyMap tripleChains 0).hom z)
    (resolutionComparison_class r)
  exact h.trans (hclass.trans ((tripleHomology_value r).trans
    (resolutionComparison_class (3 * r)).symm))

private def comparison : ((deriveSecond F 0).obj V).obj V ≅ ((deriveFirst F 0).obj V).obj V :=
  ((balanceIso F tensorExactLeft tensorExactRight 0).app V).app V

private def balancedClass (r : ℚ) : ((deriveFirst F 0).obj V).obj V :=
  comparison.hom.hom (secondClass r)

private lemma comparison_injective : Function.Injective comparison.hom.hom :=
  (ModuleCat.mono_iff_injective comparison.hom).mp inferInstance

private lemma balancedClass_ne_zero (r : ℚ) (hr : r ≠ 0) : balancedClass r ≠ 0 := by
  intro h
  apply secondClass_ne_zero r hr
  apply comparison_injective
  simpa only [balancedClass, map_zero] using h

/-- The independently formed source reads two; the actual derived coefficient map reads six. -/
example : secondDetector.hom (secondClass 2) = 2 ∧ secondClass 2 ≠ 0 ∧
    balancedClass 2 ≠ 0 ∧
    secondDetector.hom ((((deriveSecond F 0).obj V).map triple).hom (secondClass 2)) = 6 := by
  refine ⟨secondDetector_value 2, secondClass_ne_zero 2 (by norm_num),
    balancedClass_ne_zero 2 (by norm_num), ?_⟩
  have hscalar := congrArg (fun x : ((deriveSecond F 0).obj V).obj V => secondDetector.hom x)
    (second_map_class 2)
  exact hscalar.trans ((secondDetector_value ((3 : ℚ) * 2)).trans (by norm_num))

/-- Canonical balance respects multiplication by three, with a distinct nonzero target value. -/
example : triple ≠ 𝟙 V ∧
    (((deriveFirst F 0).obj V).map triple).hom (balancedClass 2) = balancedClass 6 ∧
    balancedClass 6 ≠ 0 ∧ balancedClass 6 ≠ balancedClass 2 := by
  have hs : (((deriveSecond F 0).obj V).map triple).hom (secondClass 2) = secondClass 6 := by
    simpa only [show (3 : ℚ) * 2 = 6 by norm_num] using second_map_class 2
  have hn := ConcreteCategory.congr_hom
    (((balanceIso F tensorExactLeft tensorExactRight 0).hom.app V).naturality triple)
    (secondClass 2)
  change comparison.hom.hom ((((deriveSecond F 0).obj V).map triple).hom (secondClass 2)) =
    (((deriveFirst F 0).obj V).map triple).hom (comparison.hom.hom (secondClass 2)) at hn
  refine ⟨triple_ne_id, hn.symm.trans (congrArg comparison.hom.hom hs),
    balancedClass_ne_zero 6 (by norm_num), ?_⟩
  intro h
  have hc : secondClass 6 = secondClass 2 := comparison_injective h
  have hv := congrArg secondDetector.hom hc
  rw [secondDetector_value, secondDetector_value] at hv
  norm_num at hv

/-- The specified self resolutions also give a concrete nonzero resolution-level balance. -/
example :
    let e := resolutionBalanceIso F tensorExactLeft tensorExactRight 0 P P
    e.hom.hom (secondClass 2) ≠ 0 := by
  intro e h
  have he : Function.Injective e.hom.hom :=
    (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  have hz : e.hom.hom (secondClass 2) = e.hom.hom 0 := h.trans e.hom.hom.map_zero.symm
  exact secondClass_ne_zero 2 (by norm_num) (he hz)

end HorseshoeCartanReviewClients.TensorBalanceField
