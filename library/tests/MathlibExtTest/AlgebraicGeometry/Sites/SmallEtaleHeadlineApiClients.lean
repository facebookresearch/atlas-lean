/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleBaseChangeComparisons
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleBaseChangeObjects
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleInverseImageExact
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Polynomial.Eval.Defs
public meta import Mathlib.Tactic.NormNum

/-!
# Headline small étale inverse-image APIs on an affine square map

The scheme is the affine line over ℤ. Its endomorphism is induced by T ↦ T²,
and evaluation at T = 2 proves that this is not the identity. The étale object
is the principal open D(T), with its map to the terminal étale object.
Both existing base-change comparisons are read on this object and map, and
their underlying schemes are compared with the cartesian pullback.

The inverse-image exactness theorem transports a split short exact
sequence of constant integral sheaves. The constant-sheaf isomorphism and the
global-sections pullback transport canonical integral sections 3 and 6.
The latter calculation uses the published unit equation; no exactness of Γ or
an isomorphism from the global-section group to ℤ is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.DerivedSections
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels (etaleBaseChange)

namespace MathlibExtTest.SmallEtaleHeadlineApiClients

attribute [local instance] smallEtaleBaseChange_isContinuous
attribute [local instance] smallEtaleBaseChange_preservesFiniteLimits

private abbrev polynomialRing : CommRingCat.{0} := CommRingCat.of (Polynomial ℤ)
private abbrev affineLine : Scheme.{0} := Spec polynomialRing

private def squareRing : polynomialRing ⟶ polynomialRing :=
  CommRingCat.ofHom (Polynomial.eval₂RingHom Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ 2))

private def squareMap : affineLine ⟶ affineLine := Spec.map squareRing

private theorem squareMap_ne_identity : squareMap ≠ 𝟙 affineLine := by
  intro h
  have hRing : squareRing = 𝟙 polynomialRing := Spec.map_eq_id.mp h
  have hX : (Polynomial.X : Polynomial ℤ) ^ 2 = Polynomial.X := by
    simpa [squareRing] using
      congrArg (fun a : polynomialRing ⟶ polynomialRing => a.hom Polynomial.X) hRing
  have hValue := congrArg (Polynomial.eval (2 : ℤ)) hX
  norm_num [Polynomial.eval_pow] at hValue

example : squareMap ≠ 𝟙 affineLine := squareMap_ne_identity

private def principalOpen : affineLine.Opens :=
  PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℤ)

private abbrev principalEtale : affineLine.Etale := Scheme.Etale.mk principalOpen.ι
private abbrev terminalEtale : affineLine.Etale := Scheme.Etale.mk (𝟙 affineLine)

private def principalToTerminal : principalEtale ⟶ terminalEtale :=
  IsTerminal.from (C := affineLine.Etale) (X := terminalEtale)
    (MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale.{0}) affineLine) principalEtale

example : AlgebraicGeometry.Etale principalOpen.ι := inferInstance

private abbrev geometricComparison := smallEtaleBaseChangeGeometryIso squareMap
private abbrev kummerComparison := smallEtaleBaseChangeKummerIso squareMap

private def geometricToCartesian :
    ((MathlibExt.AlgebraicGeometry.SmallEtaleGeometry.etaleBaseChange squareMap).obj
      principalEtale).left ⟶ pullback squareMap principalEtale.hom :=
  (geometricComparison.inv.app principalEtale).left ≫
    (smallEtaleBaseChangeObjIso squareMap principalEtale).hom

private def kummerToCartesian :
    ((MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality.baseChange squareMap).obj
      principalEtale).left ⟶ pullback squareMap principalEtale.hom :=
  (kummerComparison.inv.app principalEtale).left ≫
    (smallEtaleBaseChangeObjIso squareMap principalEtale).hom

private theorem geometric_first_projection :
    geometricToCartesian ≫ pullback.fst squareMap principalEtale.hom =
      ((MathlibExt.AlgebraicGeometry.SmallEtaleGeometry.etaleBaseChange squareMap).obj
        principalEtale).hom := by
  unfold geometricToCartesian
  rw [Category.assoc, smallEtaleBaseChangeObjIso_hom_fst]
  exact Over.w ((Scheme.Etale.forget affineLine).map
    (geometricComparison.inv.app principalEtale))

private theorem kummer_first_projection :
    kummerToCartesian ≫ pullback.fst squareMap principalEtale.hom =
      ((MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality.baseChange squareMap).obj
        principalEtale).hom := by
  unfold kummerToCartesian
  rw [Category.assoc, smallEtaleBaseChangeObjIso_hom_fst]
  exact Over.w ((Scheme.Etale.forget affineLine).map
    (kummerComparison.inv.app principalEtale))

example : geometricToCartesian ≫ pullback.fst squareMap principalEtale.hom =
    ((MathlibExt.AlgebraicGeometry.SmallEtaleGeometry.etaleBaseChange squareMap).obj
      principalEtale).hom := geometric_first_projection

example : kummerToCartesian ≫ pullback.fst squareMap principalEtale.hom =
    ((MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality.baseChange squareMap).obj
      principalEtale).hom := kummer_first_projection

example : geometricToCartesian ≫ pullback.snd squareMap principalEtale.hom ≫
      principalEtale.hom =
    ((MathlibExt.AlgebraicGeometry.SmallEtaleGeometry.etaleBaseChange squareMap).obj
      principalEtale).hom ≫ squareMap := by
  calc
    _ = geometricToCartesian ≫ (pullback.fst squareMap principalEtale.hom ≫ squareMap) := by
      rw [pullback.condition]
    _ = (geometricToCartesian ≫ pullback.fst squareMap principalEtale.hom) ≫ squareMap :=
      (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun a => a ≫ squareMap) geometric_first_projection

example : kummerToCartesian ≫ pullback.snd squareMap principalEtale.hom ≫
      principalEtale.hom =
    ((MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality.baseChange squareMap).obj
      principalEtale).hom ≫ squareMap := by
  calc
    _ = kummerToCartesian ≫ (pullback.fst squareMap principalEtale.hom ≫ squareMap) := by
      rw [pullback.condition]
    _ = (kummerToCartesian ≫ pullback.fst squareMap principalEtale.hom) ≫ squareMap :=
      (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun a => a ≫ squareMap) kummer_first_projection

example : (etaleBaseChange squareMap).map principalToTerminal ≫
      geometricComparison.hom.app terminalEtale =
    geometricComparison.hom.app principalEtale ≫
      (MathlibExt.AlgebraicGeometry.SmallEtaleGeometry.etaleBaseChange squareMap).map
        principalToTerminal :=
  geometricComparison.hom.naturality principalToTerminal

example : (etaleBaseChange squareMap).map principalToTerminal ≫
      kummerComparison.hom.app terminalEtale =
    kummerComparison.hom.app principalEtale ≫
      (MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality.baseChange squareMap).map
        principalToTerminal :=
  kummerComparison.hom.naturality principalToTerminal

private abbrev coefficients := AddCommGrpCat.{0}
private abbrev integers : coefficients := AddCommGrpCat.of ℤ
private abbrev site := affineLine.smallEtaleTopology
private abbrev constants := constantSheaf site coefficients
private abbrev sections := Sheaf.Γ site coefficients
private abbrev integralSheaf := constants.obj integers
private abbrev inverseImage := smallEtaleInverseImageAbelian.{0, 0} squareMap
private abbrev constantComparison :=
  (smallEtaleInverseImageConstantIso.{0, 0} squareMap).app integers

private def integralSplitSequence : ShortComplex (Sheaf site coefficients) :=
  ShortComplex.mk (biprod.inl : integralSheaf ⟶ integralSheaf ⊞ integralSheaf)
    (biprod.snd : integralSheaf ⊞ integralSheaf ⟶ integralSheaf) biprod.inl_snd

private def integralSplitting : integralSplitSequence.Splitting where
  r := biprod.fst
  s := biprod.inr
  f_r := biprod.inl_fst
  s_g := biprod.inr_snd
  id := biprod.total

example : (integralSplitSequence.map inverseImage).ShortExact := by
  have h := (exactFunctor_iff inverseImage).1
    (smallEtaleInverseImageAbelian_exact.{0, 0} squareMap)
  have : PreservesFiniteLimits inverseImage := h.1
  have : PreservesFiniteColimits inverseImage := h.2
  exact integralSplitting.shortExact.map_of_exact inverseImage

example : inverseImage.map integralSplitSequence.f ≫
      inverseImage.map integralSplitting.r = 𝟙 (inverseImage.obj integralSheaf) := by
  rw [← inverseImage.map_comp, integralSplitting.f_r, inverseImage.map_id]
  rfl

example : constantComparison.hom ≫ constantComparison.inv =
    𝟙 (inverseImage.obj integralSheaf) := constantComparison.hom_inv_id

private def two : integers ⟶ integers := (2 : ℤ) • 𝟙 integers
private def scaleConstant : integralSheaf ⟶ integralSheaf := constants.map two

example : inverseImage.map scaleConstant ≫ constantComparison.hom =
    constantComparison.hom ≫ scaleConstant :=
  (smallEtaleInverseImageConstantIso.{0, 0} squareMap).hom.naturality two

private def constantSection (n : ℤ) : sections.obj integralSheaf :=
  (constantSheafΓAdj site coefficients).unit.app integers n

private def globalTransfer : sections.obj integralSheaf ⟶ sections.obj integralSheaf :=
  (smallEtaleGlobalSectionsPullback.{0, 0} squareMap).app integralSheaf ≫
    sections.map constantComparison.hom

private theorem constantUnit_restriction :
    (constantSheafΓAdj site coefficients).unit.app integers ≫
        (smallEtaleGlobalSectionsPullback.{0, 0} squareMap).app integralSheaf =
      (constantSheafΓAdj site coefficients).unit.app integers ≫
        sections.map constantComparison.inv :=
  Functor.sheafPullbackGlobalSectionsMap_unit (etaleBaseChange squareMap)
    coefficients site site inverseImage (smallEtaleInverseImageAbelianAdj.{0, 0} squareMap)
    (MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale.{0}) affineLine) integers

private theorem globalTransfer_constant (n : ℤ) :
    globalTransfer (constantSection n) = constantSection n := by
  have h : (constantSheafΓAdj site coefficients).unit.app integers ≫ globalTransfer =
      (constantSheafΓAdj site coefficients).unit.app integers := by
    unfold globalTransfer
    rw [← Category.assoc, constantUnit_restriction, Category.assoc, ← sections.map_comp,
      constantComparison.inv_hom_id, sections.map_id]
    exact Category.comp_id _
  simpa only [constantSection, ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom h n

example : globalTransfer (constantSection 3) = constantSection 3 :=
  globalTransfer_constant 3

example : globalTransfer (constantSection (-2)) = constantSection (-2) :=
  globalTransfer_constant (-2)

private theorem scaleConstant_three :
    sections.map scaleConstant (constantSection 3) = constantSection 6 := by
  have h := ConcreteCategory.congr_hom
    ((constantSheafΓAdj site coefficients).unit.naturality two) (3 : ℤ)
  change constantSection (two (3 : ℤ)) = sections.map scaleConstant (constantSection 3) at h
  have htwo : two (3 : ℤ) = 6 := by
    change (2 : ℤ) • (3 : ℤ) = 6
    norm_num
  rw [htwo] at h
  exact h.symm

example : globalTransfer (sections.map scaleConstant (constantSection 3)) =
    constantSection 6 := by
  rw [scaleConstant_three, globalTransfer_constant]

example : sections.map scaleConstant (globalTransfer (constantSection 3)) =
    constantSection 6 := by
  rw [globalTransfer_constant, scaleConstant_three]

end MathlibExtTest.SmallEtaleHeadlineApiClients
