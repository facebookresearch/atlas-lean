/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Category.ModuleCat.TensorProjectiveResolutionAssociativityUniverse
import MathlibExt.CategoryTheory.Abelian.Projective.PresentationComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Positive Tor of two multiplication-by-three resolutions

The tensor total of two copies of `ℤ ⟶ ℤ ⟶ ℤ/3` has a degree-one cycle given
by the difference of the two summand generators. The `(1,1)` summand in degree
two maps to minus three times this cycle. Reducing the first coordinate modulo
three detects the class in homology and, via the tensor-resolution comparison,
in first Tor. The tensor augmentation is consequently not a quasi-isomorphism.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ModuleCat.UniverseTensor TensorProduct ZeroObject

namespace MathlibExtTest.TensorResolutionTorsionPositive

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev M : C := ModuleCat.of ℤ (ZMod 3)

local instance integerTensorStructure : MonoidalCategoryStruct C :=
  ModuleCat.UniverseTensor.tensorStructure.{0, 0} (R := ℤ)
local instance integerTensor : MonoidalCategory C :=
  ModuleCat.UniverseTensor.monoidalCategory.{0, 0} (R := ℤ)
local instance integerTensorPreadditive : MonoidalPreadditive C :=
  ModuleCat.UniverseTensor.monoidalPreadditive.{0, 0} (R := ℤ)

private def three : Z ⟶ Z := (3 : ℤ) • 𝟙 Z
private def reduction : Z ⟶ M :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 3)).toIntLinearMap

private theorem three_reduction_zero : three ≫ reduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (((3 : ℤ) • x : ℤ) : ZMod 3) = 0
  rw [zsmul_eq_mul, Int.cast_mul]
  have hthree : ((3 : ℤ) : ZMod 3) = 0 := by decide
  exact (congrArg (fun a : ZMod 3 => a * ((x : ℤ) : ZMod 3)) hthree).trans (zero_mul _)

private def presentation : ShortComplex C :=
  ShortComplex.mk three reduction three_reduction_zero

private theorem presentation_shortExact : presentation.ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · rw [ShortComplex.moduleCat_exact_iff]
    change ∀ (x : ℤ), (x : ZMod 3) = 0 → ∃ y : ℤ, (3 : ℤ) • y = x
    intro x hx
    have hx' : (x : ZMod 3) = 0 := hx
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hx'
    refine ⟨y, ?_⟩
    change (3 : ℤ) • y = x
    rw [zsmul_eq_mul]
    exact (show x = (3 : ℤ) * y from hy).symm
  · change Mono three
    rw [ModuleCat.mono_iff_injective]
    change Function.Injective (fun x : ℤ => (3 : ℤ) • x)
    intro x y h
    simp only [zsmul_eq_mul, Int.cast_id] at h
    omega
  · change Epi reduction
    apply (ModuleCat.epi_iff_surjective reduction).mpr
    change Function.Surjective (fun x : ℤ => (x : ZMod 3))
    exact ZMod.intCast_surjective

private def resolution : ProjectiveResolution M := by
  let hZ : Projective Z := ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ ℤ)
  letI : Projective presentation.X₁ := hZ
  letI : Projective presentation.X₂ := hZ
  exact ProjectiveResolution.ofPresentation presentation presentation_shortExact

private abbrev K := resolution.complex
private abbrev T := HomologicalComplex.tensorObj K K
private abbrev W : C := Z ⊗ Z
private abbrev shape : ComplexShape ℕ := ComplexShape.down ℕ
private abbrev F := curriedTensor C

private theorem differential_one : K.d 1 0 = three :=
  ProjectiveResolution.presentationComplex_d_zero presentation

private theorem degree_two_isZero : IsZero (K.X 2) := isZero_zero C

private abbrev tensorInclusion (p q n : ℕ) (h : p + q = n) :
    (K.X p ⊗ K.X q) ⟶ T.X n :=
  HomologicalComplex.ιTensorObj K K p q n h

private abbrev ι₀₀ : W ⟶ T.X 0 := tensorInclusion 0 0 0 rfl
private abbrev ι₁₀ : W ⟶ T.X 1 := tensorInclusion 1 0 1 rfl
private abbrev ι₀₁ : W ⟶ T.X 1 := tensorInclusion 0 1 1 rfl
private abbrev ι₁₁ : W ⟶ T.X 2 := tensorInclusion 1 1 2 rfl

private theorem tensorRight_three : (tensorRight Z).map three = (3 : ℤ) • 𝟙 W := by
  simp only [three, Functor.map_zsmul]
  exact congrArg (fun f : W ⟶ W => (3 : ℤ) • f) ((tensorRight Z).map_id Z)

private theorem tensorLeft_three : (tensorLeft Z).map three = (3 : ℤ) • 𝟙 W := by
  simp only [three, Functor.map_zsmul]
  exact congrArg (fun f : W ⟶ W => (3 : ℤ) • f) ((tensorLeft Z).map_id Z)

private abbrev firstTensorDifferential : W ⟶ W := (tensorRight Z).map (K.d 1 0)

private abbrev secondTensorDifferential : W ⟶ W := (tensorLeft Z).map (K.d 1 0)

private theorem firstTensorDifferential_eq : firstTensorDifferential = (3 : ℤ) • 𝟙 W :=
  (congrArg (fun f : Z ⟶ Z => (tensorRight Z).map f) differential_one).trans tensorRight_three

private theorem secondTensorDifferential_eq : secondTensorDifferential = (3 : ℤ) • 𝟙 W :=
  (congrArg (fun f : Z ⟶ Z => (tensorLeft Z).map f) differential_one).trans tensorLeft_three

private theorem no_down_from_zero : ¬ (ComplexShape.down ℕ).Rel 0
    ((ComplexShape.down ℕ).next 0) := by
  change ¬ ((ComplexShape.down ℕ).next 0 + 1 = 0)
  omega

private theorem down_one_zero : (ComplexShape.down ℕ).Rel 1 0 := rfl

private theorem next_one_zero : (ComplexShape.down ℕ).next 1 = 0 :=
  (ComplexShape.down ℕ).next_eq' down_one_zero

private theorem tensorInclusion_d (p q n m : ℕ) (h : p + q = n) :
    tensorInclusion p q n h ≫ T.d n m =
      HomologicalComplex.mapBifunctor.d₁ K K F shape p q m +
        HomologicalComplex.mapBifunctor.d₂ K K F shape p q m := by
  change HomologicalComplex.ιMapBifunctor K K F shape p q n h ≫
    (HomologicalComplex.mapBifunctor K K F shape).d n m = _
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂]

private theorem differential_10 : ι₁₀ ≫ T.d 1 0 = (3 : ℤ) • ι₀₀ := by
  change tensorInclusion 1 0 1 rfl ≫ T.d 1 0 = _
  rw [tensorInclusion_d,
    HomologicalComplex.mapBifunctor.d₁_eq K K F shape down_one_zero 0 0 rfl,
    HomologicalComplex.mapBifunctor.d₂_eq_zero K K F shape 1 0 0 no_down_from_zero,
    add_zero]
  change (1 : ℤ) • (firstTensorDifferential ≫ ι₀₀) = _
  calc
    _ = (1 : ℤ) • (((3 : ℤ) • 𝟙 W) ≫ ι₀₀) :=
      congrArg (fun f : W ⟶ W => (1 : ℤ) • (f ≫ ι₀₀)) firstTensorDifferential_eq
    _ = _ := by rw [one_smul, Preadditive.zsmul_comp, Category.id_comp]

private theorem differential_01 : ι₀₁ ≫ T.d 1 0 = (3 : ℤ) • ι₀₀ := by
  change tensorInclusion 0 1 1 rfl ≫ T.d 1 0 = _
  rw [tensorInclusion_d,
    HomologicalComplex.mapBifunctor.d₁_eq_zero K K F shape 0 1 0 no_down_from_zero,
    HomologicalComplex.mapBifunctor.d₂_eq K K F shape 0 down_one_zero 0 rfl,
    zero_add]
  change (1 : ℤ) • (secondTensorDifferential ≫ ι₀₀) = _
  calc
    _ = (1 : ℤ) • (((3 : ℤ) • 𝟙 W) ≫ ι₀₀) :=
      congrArg (fun f : W ⟶ W => (1 : ℤ) • (f ≫ ι₀₀)) secondTensorDifferential_eq
    _ = _ := by rw [one_smul, Preadditive.zsmul_comp, Category.id_comp]

private def signed : W ⟶ T.X 1 := ι₁₀ - ι₀₁

/-- The difference of the degree-one inclusions maps to cycles. -/
theorem signed_degreeOne_cycle : signed ≫ T.d 1 0 = 0 := by
  rw [signed, Preadditive.sub_comp, differential_10, differential_01, sub_self]

/-- The actual degree-two differential sends the `(1,1)` generator to minus
three times the signed degree-one generator. -/
theorem signed_degreeTwo_boundary : ι₁₁ ≫ T.d 2 1 = (-3 : ℤ) • signed := by
  change tensorInclusion 1 1 2 rfl ≫ T.d 2 1 = _
  rw [tensorInclusion_d,
    HomologicalComplex.mapBifunctor.d₁_eq K K F shape down_one_zero 1 1 rfl,
    HomologicalComplex.mapBifunctor.d₂_eq K K F shape 1 down_one_zero 1 rfl]
  change (1 : ℤ) • (firstTensorDifferential ≫ ι₀₁) +
    (-1 : ℤ) • (secondTensorDifferential ≫ ι₁₀) = _
  have h₁ := congrArg (fun f : W ⟶ W => (1 : ℤ) • (f ≫ ι₀₁)) firstTensorDifferential_eq
  have h₂ := congrArg (fun f : W ⟶ W => (-1 : ℤ) • (f ≫ ι₁₀)) secondTensorDifferential_eq
  calc
    _ = (1 : ℤ) • (((3 : ℤ) • 𝟙 W) ≫ ι₀₁) +
        (-1 : ℤ) • (((3 : ℤ) • 𝟙 W) ≫ ι₁₀) := congrArg₂ (· + ·) h₁ h₂
    _ = _ := by
      simp only [one_smul, neg_one_smul, Preadditive.zsmul_comp, Category.id_comp, signed]
      abel

private def residueMap : W ⟶ M :=
  ModuleCat.ofHom (reduction.hom.comp (TensorProduct.lid ℤ ℤ).toLinearMap)

private def selectFirst (p q : ℕ) :
    (ComplexShape.down ℕ).π (ComplexShape.down ℕ) shape (p, q) = 1 →
      ((F.obj (K.X p)).obj (K.X q) ⟶ M) :=
  match p, q with
  | 1, 0 => fun _ => residueMap
  | _, _ => fun _ => 0

private def detector : T.X 1 ⟶ M :=
  HomologicalComplex.mapBifunctorDesc (K₁ := K) (K₂ := K) (F := F) (c := shape) (j := 1)
    selectFirst

private theorem signed_detector : signed ≫ detector = residueMap := by
  have hp : ι₁₀ ≫ detector = residueMap :=
    HomologicalComplex.ι_mapBifunctorDesc (K₁ := K) (K₂ := K) (F := F) (c := shape)
      (j := 1) selectFirst 1 0 rfl
  have hq : ι₀₁ ≫ detector = 0 :=
    HomologicalComplex.ι_mapBifunctorDesc (K₁ := K) (K₂ := K) (F := F) (c := shape)
      (j := 1) selectFirst 0 1 rfl
  rw [signed, Preadditive.sub_comp, hp, hq, sub_zero]

private theorem residueMap_three : (-3 : ℤ) • residueMap = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y : ℤ := TensorProduct.lid ℤ ℤ x
  change (-3 : ℤ) • (y : ZMod 3) = 0
  rw [zsmul_eq_mul, show ((-3 : ℤ) : ZMod 3) = 0 from by decide, zero_mul]

private theorem detector_kills_boundaries : T.d 2 1 ≫ detector = 0 := by
  apply HomologicalComplex.mapBifunctor.hom_ext (K₁ := K) (K₂ := K) (F := F) (c := shape)
    (j := 2)
  intro p q h
  change p + q = 2 at h
  have hs : (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 1) := by omega
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ((tensorLeft Z).map_isZero degree_two_isZero).eq_of_src _ _
  · exact ((tensorRight Z).map_isZero degree_two_isZero).eq_of_src _ _
  · change ι₁₁ ≫ T.d 2 1 ≫ detector = ι₁₁ ≫ (0 : T.X 2 ⟶ M)
    rw [← Category.assoc, signed_degreeTwo_boundary, Preadditive.zsmul_comp,
      signed_detector, residueMap_three, comp_zero]

private theorem detector_kills_toCycles :
    (T.sc 1).toCycles ≫ (T.iCycles 1 ≫ detector) = 0 := by
  have hf : (T.sc 1).toCycles ≫ T.iCycles 1 = T.d ((ComplexShape.down ℕ).prev 1) 1 :=
    ShortComplex.toCycles_i (T.sc 1)
  have hprev : (ComplexShape.down ℕ).prev 1 = 2 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)
  have hzero (n : ℕ) (hn : n = 2) : T.d n 1 ≫ detector = 0 := by
    subst n
    exact detector_kills_boundaries
  rw [← Category.assoc, hf]
  exact hzero ((ComplexShape.down ℕ).prev 1) hprev

private def homologyDetector : T.homology 1 ⟶ M :=
  (T.sc 1).descHomology (T.iCycles 1 ≫ detector) detector_kills_toCycles

private def signedLift : W ⟶ T.cycles 1 :=
  T.liftCycles signed 0 next_one_zero signed_degreeOne_cycle

private def signedClassMap : W ⟶ T.homology 1 :=
  signedLift ≫ T.homologyπ 1

private theorem signedClassMap_detector : signedClassMap ≫ homologyDetector = residueMap := by
  have hp : T.homologyπ 1 ≫ homologyDetector = T.iCycles 1 ≫ detector :=
    (T.sc 1).π_descHomology _ detector_kills_toCycles
  have hi : signedLift ≫ T.iCycles 1 = signed :=
    T.liftCycles_i signed 0 next_one_zero signed_degreeOne_cycle
  calc
    signedClassMap ≫ homologyDetector = signedLift ≫ (T.iCycles 1 ≫ detector) := by
      rw [signedClassMap, Category.assoc, hp]
    _ = signed ≫ detector := by rw [← Category.assoc, hi]
    _ = residueMap := signed_detector

private def pairOfUnits : W := (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)

private theorem residueMap_pairOfUnits : residueMap.hom pairOfUnits = (1 : ZMod 3) := by
  change ((TensorProduct.lid ℤ ℤ ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) : ℤ) : ZMod 3) = _
  rw [TensorProduct.lid_tmul, one_smul, Int.cast_one]

private abbrev TorOne : C := ((Tor C 1).obj M).obj M

private def comparison : T.homology 1 ≅ TorOne :=
  ModuleCat.UniverseTensor.tensorResolutionHomologyIso.{0, 0} ℤ resolution resolution 1

private def torOneClass : TorOne :=
  comparison.hom.hom (signedClassMap.hom pairOfUnits)

private def torOneDetector : TorOne ⟶ M := comparison.inv ≫ homologyDetector

/-- The image of the signed cycle under the public Tor comparison has residue one. -/
theorem signed_TorOne_class_value : torOneDetector.hom torOneClass = (1 : ZMod 3) := by
  have hcomp : comparison.hom ≫ torOneDetector = homologyDetector :=
    Iso.hom_inv_id_assoc comparison homologyDetector
  have h : signedClassMap ≫ comparison.hom ≫ torOneDetector = residueMap :=
    (congrArg (fun f : T.homology 1 ⟶ M => signedClassMap ≫ f) hcomp).trans
      signedClassMap_detector
  have hv := congrArg (fun f : W ⟶ M => f.hom pairOfUnits) h
  change torOneDetector.hom torOneClass = residueMap.hom pairOfUnits at hv
  exact hv.trans residueMap_pairOfUnits

/-- The signed class in the actual first Tor object is nonzero. -/
theorem signed_TorOne_class_ne_zero : torOneClass ≠ 0 := by
  intro h
  have hz : torOneDetector.hom torOneClass = 0 :=
    (congrArg torOneDetector.hom h).trans torOneDetector.hom.map_zero
  exact (by decide : (1 : ZMod 3) ≠ 0) (signed_TorOne_class_value.symm.trans hz)

/-- Nonzero first Tor prevents the tensor augmentation from being a quasi-isomorphism. -/
theorem tensorResolutionAugmentation_not_quasiIso :
    ¬ QuasiIso
      (ModuleCat.UniverseTensor.tensorResolutionAugmentation.{0, 0} ℤ resolution resolution) := by
  intro h
  have hz : IsZero TorOne :=
    (ModuleCat.UniverseTensor.tensorResolutionAugmentation_quasiIso_iff.{0, 0}
      ℤ resolution resolution).mp h 0
  exact signed_TorOne_class_ne_zero ((ModuleCat.isZero_iff_subsingleton.mp hz).elim torOneClass 0)

end MathlibExtTest.TensorResolutionTorsionPositive
