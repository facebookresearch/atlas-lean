/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofreeMilnorSign
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialDerivedLimOneNaturality
public import MathlibExt.Algebra.Homology.SequentialMilnorNaturality

/-!
# Naturality of the computed signed cofree Milnor comparison

An actual sequence map acts on the cofree two-term complex through the original cofree functors
and their natural difference. Native passage to towers, integer extension, limit and homology
gives its actual degree-one coefficient map. The published Milnor short-complex map and original
stage-unit comparisons prove naturality of the native Milnor reader. The computed minus sign
then gives naturality of the direct Roos reader and of their comparison.

The original quotient, cofree unit and derived connecting projections retain the same sign.
Diagram laws use native whiskering and the existing derived-limit natural isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u v uJ vJ

namespace CategoryTheory.Limits.SequentialCofree

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCountableProducts C]

/-- The original two cofree coefficient maps commute with the actual two-term differential. -/
def complexMap {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) : complex C X ⟶ complex C Y :=
  CochainComplex.ofHom (fun k => match k with
    | 0 => (sequentialCofreeFunctor C).map α
    | 1 => (sequentialCofreeSecondFunctor C).map α
    | k + 2 => 0) (fun k => by
      cases k with
      | zero =>
        simpa only [complex, CochainComplex.of_d, differential] using
          sequentialCofreeDifference_naturality C α
      | succ k => simp only [complex, CochainComplex.of_d, differential, comp_zero, zero_comp])

/-- The actual complex coefficient map preserves the identity in every original degree. -/
theorem complexMap_id (X : ℕᵒᵖ ⥤ C) : complexMap C (𝟙 X) = 𝟙 (complex C X) := by
  apply HomologicalComplex.hom_ext
  intro k
  rcases k with _ | _ | k
  · simp only [complexMap, Functor.map_id, HomologicalComplex.id_f]
  · simp only [complexMap, Functor.map_id, HomologicalComplex.id_f]
  · exact (isZero_zero (ℕᵒᵖ ⥤ C)).eq_of_src _ _

/-- The actual complex coefficient map preserves composition. -/
theorem complexMap_comp {X Y Z : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) (β : Y ⟶ Z) :
    complexMap C (α ≫ β) = complexMap C α ≫ complexMap C β := by
  apply HomologicalComplex.hom_ext
  intro k
  rcases k with _ | _ | k
  · simp only [complexMap, Functor.map_comp, HomologicalComplex.comp_f]
  · simp only [complexMap, Functor.map_comp, HomologicalComplex.comp_f]
  · simp only [complexMap, HomologicalComplex.comp_f, zero_comp]

/-- Native functorial passage from the actual complex map to its natural map of stage towers. -/
def towerMap {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) : tower C X ⟶ tower C Y :=
  HomologicalComplex.complexOfFunctorsToFunctorToComplex.map (complexMap C α)

/-- Native integer extension of the actual stage-tower coefficient map. -/
def integerModelMap {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) : integerTower C X ⟶ integerTower C Y :=
  ((Functor.whiskeringRight ℕᵒᵖ (CochainComplex C ℕ) (CochainComplex C ℤ)).obj
    (ComplexShape.embeddingUpNat.extendFunctor C)).map (towerMap C α)

/-- Native coefficient maps of integer cofree towers preserve identity. -/
theorem integerModelMap_id (X : ℕᵒᵖ ⥤ C) : integerModelMap C (𝟙 X) = 𝟙 (integerTower C X) := by
  simp only [integerModelMap, towerMap, complexMap_id, Functor.map_id]

/-- Native coefficient maps of integer cofree towers preserve composition. -/
theorem integerModelMap_comp {X Y Z : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) (β : Y ⟶ Z) :
    integerModelMap C (α ≫ β) = integerModelMap C α ≫ integerModelMap C β := by
  simp only [integerModelMap, towerMap, complexMap_comp, Functor.map_comp]

/-- The actual cofree integer-tower model is functorial in the original inverse sequence. -/
def integerModelFunctor : (ℕᵒᵖ ⥤ C) ⥤ (ℕᵒᵖ ⥤ CochainComplex C ℤ) where
  obj := integerTower C
  map := integerModelMap C
  map_id := integerModelMap_id C
  map_comp := integerModelMap_comp C

/-- The actual degree-one homology functor of the native cofree integer limit model. -/
abbrev integerModelHomologyOneFunctor : (ℕᵒᵖ ⥤ C) ⥤ C :=
  integerModelFunctor C ⋙ lim ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 1

/-- Original stage-unit homology comparisons commute with the actual coefficient map. -/
@[reassoc]
theorem stageHomologyZero_coefficient {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) (n : ℕ) :
    HomologicalComplex.homologyMap ((towerMap C α).app (op n)) 0 ≫
        (stageHomologyZeroIso C Y n).hom =
      (stageHomologyZeroIso C X n).hom ≫ α.app (op n) := by
  haveI : Mono (((sequentialCofreeUnit C).app Y).app (op n)) :=
    mono_of_isLimit_fork (stageUnitIsKernel C Y n)
  have hu := congr_app ((sequentialCofreeUnit C).naturality α) (op n)
  simp only [NatTrans.comp_app] at hu
  apply (cancel_mono (((sequentialCofreeUnit C).app Y).app (op n))).1
  calc
    _ = (stage C X n).isoHomologyπ₀.inv ≫ (stage C X n).iCycles 0 ≫
        ((sequentialCofreeFunctor C).map α).app (op n) := by
      rw [Category.assoc, stageHomologyZeroIso_hom_unit,
        CochainComplex.isoHomologyπ₀_inv_naturality_assoc, HomologicalComplex.cyclesMap_i]
    _ = (stageHomologyZeroIso C X n).hom ≫
        ((sequentialCofreeUnit C).app X).app (op n) ≫
          ((sequentialCofreeFunctor C).map α).app (op n) := by
      rw [stageHomologyZeroIso_hom_unit_assoc]
    _ = _ := by rw [Category.assoc, ← hu]

/-- Native extension preserves the original integer stage-unit coefficient square. -/
@[reassoc]
theorem integerStageHomologyZero_coefficient {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) (n : ℕ) :
    HomologicalComplex.homologyMap ((integerModelMap C α).app (op n)) 0 ≫
        (integerStageHomologyZeroNatIso C Y).hom.app (op n) =
      (integerStageHomologyZeroNatIso C X).hom.app (op n) ≫ α.app (op n) := by
  change HomologicalComplex.homologyMap
      (HomologicalComplex.extendMap ((towerMap C α).app (op n)) ComplexShape.embeddingUpNat) 0 ≫
        (((stage C Y n).extendHomologyIso ComplexShape.embeddingUpNat
          (j := 0) (j' := 0) rfl).hom ≫ (stageHomologyZeroIso C Y n).hom) =
    (((stage C X n).extendHomologyIso ComplexShape.embeddingUpNat
      (j := 0) (j' := 0) rfl).hom ≫ (stageHomologyZeroIso C X n).hom) ≫ α.app (op n)
  rw [Category.assoc, HomologicalComplex.extendHomologyIso_hom_naturality_assoc,
    stageHomologyZero_coefficient]

/-- The original degree-zero stage comparison gives an actual natural-transformation square. -/
theorem integerStageHomologyZero_coefficient_square {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    whiskerRight (integerModelMap C α)
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0) ≫
      (integerStageHomologyZeroNatIso C Y).hom =
    (integerStageHomologyZeroNatIso C X).hom ≫ α := by
  apply NatTrans.ext
  funext t
  exact integerStageHomologyZero_coefficient C α t.unop

section ExactProducts

variable [HasExactLimitsOfShape (Discrete ℕ) C]

/-- The published native Milnor short-complex map proves inverse-reader naturality for the actual
cofree coefficient map; no naturality equation is supplied as an input. -/
@[reassoc]
theorem integerMilnor_inverse_naturality {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    sequentialLimOneMap α ≫ (integerMilnorHomologyOneIso C Y).inv =
      (integerMilnorHomologyOneIso C X).inv ≫
        HomologicalComplex.homologyMap (limMap (integerModelMap C α)) 1 := by
  let F := (sequentialLimOneFunctor : (ℕᵒᵖ ⥤ C) ⥤ C)
  let eX := F.mapIso (integerStageHomologyZeroNatIso C X)
  let eY := F.mapIso (integerStageHomologyZeroNatIso C Y)
  let τ := HomologicalComplex.sequentialMilnorShortComplexMap 1
    (integerSections C X) (integerSections_id C X)
    (integerSections C Y) (integerSections_id C Y) (integerModelMap C α)
  have h := congrArg F.map (integerStageHomologyZero_coefficient_square C α)
  simp only [Functor.map_comp] at h
  apply (cancel_epi eX.hom).1
  calc
    _ = sequentialLimOneMap (whiskerRight (integerModelMap C α)
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0)) ≫ eY.hom ≫
          (integerMilnorHomologyOneIso C Y).inv := by
      simpa only [Category.assoc] using
        congrArg (fun f => f ≫ (integerMilnorHomologyOneIso C Y).inv) h.symm
    _ = sequentialLimOneMap (whiskerRight (integerModelMap C α)
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0)) ≫
          (integerMilnorShortComplex C Y 1).f := by
      rw [integerMilnorHomologyOneIso_first_map]
    _ = (integerMilnorShortComplex C X 1).f ≫
        HomologicalComplex.homologyMap (limMap (integerModelMap C α)) 1 := τ.comm₁₂
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun f => f ≫ HomologicalComplex.homologyMap
          (limMap (integerModelMap C α)) 1) (integerMilnorHomologyOneIso_first_map C X).symm

/-- The actual native degree-one model map commutes with the original Milnor homology reader. -/
@[reassoc]
theorem integerMilnor_hom_naturality {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    HomologicalComplex.homologyMap (limMap (integerModelMap C α)) 1 ≫
        (integerMilnorHomologyOneIso C Y).hom =
      (integerMilnorHomologyOneIso C X).hom ≫ sequentialLimOneMap α := by
  apply (cancel_epi (integerMilnorHomologyOneIso C X).inv).1
  simp only [Category.assoc, ← integerMilnor_inverse_naturality_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The computed minus sign proves direct Roos reader naturality for the same actual model map.
-/
@[reassoc]
theorem integerRoos_hom_naturality {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    HomologicalComplex.homologyMap (limMap (integerModelMap C α)) 1 ≫
        (integerLimitHomologyOneIso C Y).hom =
      (integerLimitHomologyOneIso C X).hom ≫ sequentialLimOneMap α := by
  simpa only [integerMilnorHomologyOneIso_hom_signed,
    Preadditive.comp_neg, Preadditive.neg_comp, neg_neg] using
    congrArg (fun f => -f) (integerMilnor_hom_naturality C α)

/-- The computed signed comparison is natural for every actual original sequence map. -/
theorem computedComparison_naturality {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    sequentialLimOneMap α ≫
        ((integerMilnorHomologyOneIso C Y).inv ≫ (integerLimitHomologyOneIso C Y).hom) =
      ((integerMilnorHomologyOneIso C X).inv ≫ (integerLimitHomologyOneIso C X).hom) ≫
        sequentialLimOneMap α := by
  calc
    _ = (integerMilnorHomologyOneIso C X).inv ≫
        HomologicalComplex.homologyMap (limMap (integerModelMap C α)) 1 ≫
          (integerLimitHomologyOneIso C Y).hom := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (integerLimitHomologyOneIso C Y).hom) (integerMilnor_inverse_naturality C α)
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun f => (integerMilnorHomologyOneIso C X).inv ≫ f) (integerRoos_hom_naturality C α)

/-- Conjugation by the two computed comparison components preserves every original coefficient map.
-/
theorem computedComparison_conjugate {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    ((integerMilnorHomologyOneIso C X).inv ≫ (integerLimitHomologyOneIso C X).hom) ≫
        sequentialLimOneMap α ≫
          ((integerMilnorHomologyOneIso C Y).inv ≫ (integerLimitHomologyOneIso C Y).hom) =
      sequentialLimOneMap α := by
  rw [integerMilnorInv_direct_eq_neg_id, integerMilnorInv_direct_eq_neg_id]
  simp only [Preadditive.neg_comp, Preadditive.comp_neg,
    Category.id_comp, Category.comp_id, neg_neg]

/-- Conjugated signed coefficient maps retain the original composition law, with both comparison
components present. -/
theorem computedComparison_conjugate_comp {X Y Z : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) (β : Y ⟶ Z) :
    ((integerMilnorHomologyOneIso C X).inv ≫ (integerLimitHomologyOneIso C X).hom) ≫
        sequentialLimOneMap (α ≫ β) ≫
          ((integerMilnorHomologyOneIso C Z).inv ≫ (integerLimitHomologyOneIso C Z).hom) =
      (((integerMilnorHomologyOneIso C X).inv ≫ (integerLimitHomologyOneIso C X).hom) ≫
        sequentialLimOneMap α ≫
          ((integerMilnorHomologyOneIso C Y).inv ≫ (integerLimitHomologyOneIso C Y).hom)) ≫
      (((integerMilnorHomologyOneIso C Y).inv ≫ (integerLimitHomologyOneIso C Y).hom) ≫
        sequentialLimOneMap β ≫
          ((integerMilnorHomologyOneIso C Z).inv ≫ (integerLimitHomologyOneIso C Z).hom)) := by
  rw [computedComparison_conjugate, computedComparison_conjugate,
    computedComparison_conjugate, sequentialLimOneMap_comp]

/-- The original quotient projection preserves the computed sign under every sequence map. -/
theorem computedComparison_π_naturality {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    sequentialProductMap α ≫ (sequentialLimOneπ Y ≫
        ((integerMilnorHomologyOneIso C Y).inv ≫ (integerLimitHomologyOneIso C Y).hom)) =
      (sequentialLimOneπ X ≫
        ((integerMilnorHomologyOneIso C X).inv ≫ (integerLimitHomologyOneIso C X).hom)) ≫
          sequentialLimOneMap α := by
  simpa only [integerMilnorInv_direct_eq_neg_id, Preadditive.comp_neg,
    Preadditive.neg_comp, Category.comp_id] using
    congrArg (fun f => -f) (sequentialLimOneπ_comp_map α).symm

/-- The signed original cofree unit retains its original product normalization and coefficient
naturality; no model-reader equation is assumed. -/
theorem cofreeUnit_signed_naturality {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    limMap α ≫ (-((lim (J := ℕᵒᵖ) (C := C)).map ((sequentialCofreeUnit C).app Y))) ≫
        (sequentialCofreeLimitProductIso C Y).hom =
      (-((lim (J := ℕᵒᵖ) (C := C)).map ((sequentialCofreeUnit C).app X))) ≫
        (sequentialCofreeLimitProductIso C X).hom ≫ sequentialProductMap α := by
  simpa only [Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc,
    sequentialCofreeLimitProductIso_unit, sequentialCofreeLimitProductIso_unit_assoc] using
    congrArg (fun f => -f) (sequentialLimitToProduct_naturality α).symm

/-- Arbitrary diagram coefficient transformations retain the actual native cofree model maps and
the computed signed reader relation, using native whiskering. -/
theorem integerRoos_diagram_naturality {J : Type uJ} [Category.{vJ} J]
    {A B : J ⥤ (ℕᵒᵖ ⥤ C)} (η : A ⟶ B) (j : J) :
    (whiskerRight η (integerModelHomologyOneFunctor C)).app j ≫
        (integerLimitHomologyOneIso C (B.obj j)).hom =
      (integerLimitHomologyOneIso C (A.obj j)).hom ≫
        (whiskerRight η (sequentialLimOneFunctor : (ℕᵒᵖ ⥤ C) ⥤ C)).app j :=
  integerRoos_hom_naturality C (η.app j)

/-- The actual original quotient diagram preserves the signed comparison componentwise. -/
theorem computedComparison_diagram_naturality {J : Type uJ} [Category.{vJ} J]
    {A B : J ⥤ (ℕᵒᵖ ⥤ C)} (η : A ⟶ B) (j : J) :
    sequentialLimOneMap (η.app j) ≫
        ((integerMilnorHomologyOneIso C (B.obj j)).inv ≫
          (integerLimitHomologyOneIso C (B.obj j)).hom) =
      ((integerMilnorHomologyOneIso C (A.obj j)).inv ≫
        (integerLimitHomologyOneIso C (A.obj j)).hom) ≫ sequentialLimOneMap (η.app j) :=
  computedComparison_naturality C (η.app j)

section Derived

variable [EnoughInjectives C]

local instance exactDiscreteOppNat : HasExactLimitsOfShape (Discrete ℕᵒᵖ) C :=
  HasExactLimitsOfShape.of_domain_equivalence (C := C)
    (Discrete.equivalence (⟨op, unop, fun _ => rfl, fun _ => rfl⟩ : ℕ ≃ ℕᵒᵖ))

/-- The computed comparison preserves the minus sign in the existing original quotient-to-derived
boundary formula. The public derived-limit natural isomorphism is reused unchanged. -/
theorem computedComparison_π_derived_boundary (X : ℕᵒᵖ ⥤ C) :
    sequentialLimOneπ X ≫
        ((integerMilnorHomologyOneIso C X).inv ≫ (integerLimitHomologyOneIso C X).hom) ≫
          (sequentialRightDerivedOneIsoLimOne C X).inv =
      -((sequentialCofreeSecondLimitProductIso C X).inv ≫
        sequentialCofreeDerivedConnecting C X) := by
  simp only [integerMilnorInv_direct_eq_neg_id, Preadditive.neg_comp, Category.id_comp,
    Preadditive.comp_neg, sequentialLimOneπ_comp_rightDerivedOneIso_inv]

/-- Original coefficient maps preserve the signed quotient-to-derived boundary projection. -/
theorem computedComparison_π_derived_naturality {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    sequentialProductMap α ≫ (sequentialLimOneπ Y ≫
        ((integerMilnorHomologyOneIso C Y).inv ≫ (integerLimitHomologyOneIso C Y).hom) ≫
          (sequentialRightDerivedOneIsoLimOne C Y).inv) =
      (sequentialLimOneπ X ≫
        ((integerMilnorHomologyOneIso C X).inv ≫ (integerLimitHomologyOneIso C X).hom) ≫
          (sequentialRightDerivedOneIsoLimOne C X).inv) ≫
        ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map α := by
  simpa only [integerMilnorInv_direct_eq_neg_id, Preadditive.comp_neg,
    Preadditive.neg_comp, Category.id_comp] using
    congrArg (fun f => -f) (sequentialLimOneπ_comp_rightDerivedOneIso_inv_naturality C α)

/-- The same minus sign is retained by the actual native derived connecting coefficient square.
-/
theorem cofreeDerivedConnecting_signed_naturality {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    (lim (J := ℕᵒᵖ) (C := C)).map ((sequentialCofreeSecondFunctor C).map α) ≫
        (-sequentialCofreeDerivedConnecting C Y) =
      (-sequentialCofreeDerivedConnecting C X) ≫
        ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map α := by
  simpa only [Preadditive.comp_neg, Preadditive.neg_comp] using
    congrArg (fun f => -f) (sequentialCofreeDerivedConnecting_naturality C α)

/-- For arbitrary diagrams, the public derived-limit natural isomorphism transports the native
negative-identity comparison without constructing another natural isomorphism. -/
theorem derivedDiagram_signedComparison {J : Type uJ} [Category.{vJ} J]
    (A : J ⥤ (ℕᵒᵖ ⥤ C)) :
    (sequentialRightDerivedOneDiagramIsoLimOne C A).hom ≫
        (-𝟙 (A ⋙ (sequentialLimOneFunctor : (ℕᵒᵖ ⥤ C) ⥤ C))) ≫
          (sequentialRightDerivedOneDiagramIsoLimOne C A).inv =
      -𝟙 (A ⋙ (lim (J := ℕᵒᵖ) (C := C)).rightDerived 1) := by
  simp only [Preadditive.comp_neg, Preadditive.neg_comp,
    Category.id_comp, Iso.hom_inv_id]

end Derived

end ExactProducts

end CategoryTheory.Limits.SequentialCofree
