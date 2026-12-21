/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrationClassComparison
public import MathlibExt.AlgebraicTopology.ModelCategory.FunctorialFramings
public import MathlibExt.AlgebraicTopology.ModelCategory.GeneratedFunctorialReplacements

/-!
# Original generation and arbitrary maps in the constructed framings

This client uses the selected generation data to construct every frame.
It checks the complete I/J factor records, transports arbitrary frame maps
through the original Q/R degree-zero isomorphisms, and constructs the two
whole augmentation squares. The boundary and weak maps are outputs of the
same source construction, with no framing or localized model supplied.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v w

open CategoryTheory Limits MorphismProperty Simplicial
open HomotopicalAlgebra HomotopicalAlgebra.FunctorialFramings

variable {C : Type u} [Category.{v} C] [M₀ : ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)

local notation "cof" => CofibrantGenerationData.cofibrantFactorizationData
local notation "fib" => CofibrantGenerationData.fibrantFactorizationData

-- The same original whole coefficient factories drive both normalized Reedy factors.
example :
    leftFactor (cof d) = ReedyStructure.DegreeFactorization.classifiedFactor
      SimplexCategory.reedy (leftEndpointArrow (cof d))
      (fun {_ _} f ↦ FramingCoefficientFactory.cofibrant (cof d) f) ∧
    rightFactor (fib d) = ReedyStructure.DegreeFactorization.classifiedFactor
      SimplicialObject.reedyStructure (rightEndpointArrow (fib d))
      (fun {_ _} f ↦ FramingCoefficientFactory.fibrant (fib d) f) :=
  ⟨rfl, rfl⟩

private theorem oppositeReedy_eq : SimplexCategory.reedy.op = SimplicialObject.reedyStructure :=
  CategoryTheory.ReedyStructure.ext _ _ rfl rfl rfl

-- The canonical opposite index retains the previous complete normalized J-factor record.
example :
    letI : ∀ j, HasLimitsOfShape (SimplexCategory.reedy.op.Matching j) (C ⥤ C) :=
      oppositeReedy_eq.symm ▸ inferInstanceAs
        (∀ j, HasLimitsOfShape (SimplicialObject.reedyStructure.Matching j) (C ⥤ C))
    letI : ∀ j, HasColimitsOfShape (SimplexCategory.reedy.op.Latching j) (C ⥤ C) :=
      oppositeReedy_eq.symm ▸ inferInstanceAs
        (∀ j, HasColimitsOfShape (SimplicialObject.reedyStructure.Latching j) (C ⥤ C))
    HEq (rightFactor (fib d)) (ReedyStructure.DegreeFactorization.classifiedFactor
      (SimplexCategory.reedy.op) (rightEndpointArrow (fib d))
      (fun {_ _} f ↦ FramingCoefficientFactory.fibrant (fib d) f)) := by
  let compare (s : CategoryTheory.ReedyStructure SimplexCategoryᵒᵖ ℕ)
      [∀ j, HasLimitsOfShape (s.Matching j) (C ⥤ C)]
      [∀ j, HasColimitsOfShape (s.Latching j) (C ⥤ C)]
      (h : s = SimplicialObject.reedyStructure) :
      HEq (rightFactor (fib d)) (ReedyStructure.DegreeFactorization.classifiedFactor s
        (rightEndpointArrow (fib d))
        (fun {_ _} f ↦ FramingCoefficientFactory.fibrant (fib d) f)) := by
    subst s
    rfl
  exact @compare _
    (oppositeReedy_eq.symm ▸ inferInstanceAs
      (∀ j, HasLimitsOfShape (SimplicialObject.reedyStructure.Matching j) (C ⥤ C)))
    (oppositeReedy_eq.symm ▸ inferInstanceAs
      (∀ j, HasColimitsOfShape (SimplicialObject.reedyStructure.Latching j) (C ⥤ C)))
    oppositeReedy_eq

/-- At degree zero the maps to and from `X` use the selected replacement counit and unit. -/
theorem generatedAugmentationAtZero (X : C) :
    ((augmentation (cof d)).app X).app ⦋0⦌ = (leftZeroIso (cof d)).hom.app X ≫
      (CofibrantReplacementData.fromGeneration d).q.app X ∧
    ((coaugmentation (fib d)).app X).app (.op ⦋0⦌) =
      (FibrantReplacementData.fromGeneration d).r.app X ≫ (rightZeroIso (fib d)).hom.app X :=
  ⟨augmentation_zero (cof d) X, coaugmentation_zero (fib d) X⟩

-- Functor composition recovers the original Q and R maps without endpoint-specific lemmas.
example {X Y : C} (f : X ⟶ Y) :
    (FrameEndpoints.originalLeft (cof d)).map f =
      FramingEndpoints.leftFree.map ((CofibrantReplacementData.fromGeneration d).Q.map f) ∧
    (FrameEndpoints.originalRight (fib d)).map f =
      (SimplicialObject.CofreeMatching.cofree 0).map
        ((FibrantReplacementData.fromGeneration d).R.map f) := by
  simp only [FrameEndpoints.originalLeft, FrameEndpoints.originalRight, Functor.comp_map]
  exact ⟨rfl, rfl⟩

-- Both full factor equations hold at every original coefficient and every degree.
example (X : C) (n : SimplexCategory) :
    ((leftFactor (cof d)).i.app n).app X ≫ ((leftFactor (cof d)).p.app n).app X =
        ((leftEndpointArrow (cof d)).app n).app X ∧
      ((rightFactor (fib d)).i.app (.op n)).app X ≫
        ((rightFactor (fib d)).p.app (.op n)).app X =
        ((rightEndpointArrow (fib d)).app (.op n)).app X := by
  constructor
  · simpa only [NatTrans.comp_app] using
      NatTrans.congr_app (NatTrans.congr_app (leftFactor (cof d)).fac n) X
  · simpa only [NatTrans.comp_app] using
      NatTrans.congr_app (NatTrans.congr_app (rightFactor (fib d)).fac (.op n)) X

-- These are whole Arrow isomorphisms for an arbitrary original map, with both endpoint maps.
example {X Y : C} (f : X ⟶ Y) :
    (CategoryTheory.Arrow.mk (((leftFrame (cof d)).map f).app ⦋0⦌) ≅
      CategoryTheory.Arrow.mk ((CofibrantReplacementData.fromGeneration d).Q.map f)) ×
    (CategoryTheory.Arrow.mk (((rightFrame (fib d)).map f).app (.op ⦋0⦌)) ≅
      CategoryTheory.Arrow.mk ((FibrantReplacementData.fromGeneration d).R.map f)) := by
  let eL := leftZeroIso (cof d)
  let eR := rightZeroIso (fib d)
  refine ⟨CategoryTheory.Arrow.isoMk (eL.app X) (eL.app Y) ?_,
    CategoryTheory.Arrow.isoMk (eR.app X).symm (eR.app Y).symm ?_⟩
  · have h := eL.hom.naturality f
    change ((leftFrame (cof d)).map f).app ⦋0⦌ ≫ eL.hom.app Y =
      eL.hom.app X ≫ (CofibrantReplacementData.fromGeneration d).Q.map f at h
    exact h.symm
  · have h := eR.inv.naturality f
    change ((rightFrame (fib d)).map f).app (.op ⦋0⦌) ≫ eR.inv.app Y =
      eR.inv.app X ≫ (FibrantReplacementData.fromGeneration d).R.map f at h
    exact h.symm

-- The original q and r remain in the two full commuting squares for all degrees.
example {X Y : C} (f : X ⟶ Y) (n : SimplexCategory) :
    CommSq (((augmentation (cof d)).app X).app n) (((leftFrame (cof d)).map f).app n)
      f (((augmentation (cof d)).app Y).app n) ∧
    CommSq f (((coaugmentation (fib d)).app X).app (.op n))
      (((coaugmentation (fib d)).app Y).app (.op n))
      (((rightFrame (fib d)).map f).app (.op n)) := by
  constructor
  · refine ⟨?_⟩
    have h := NatTrans.congr_app ((augmentation (cof d)).naturality f) n
    simpa only [NatTrans.comp_app, CosimplicialObject.const,
      Functor.const_obj_obj, Functor.const_map_app] using h.symm
  · refine ⟨?_⟩
    have h := NatTrans.congr_app ((coaugmentation (fib d)).naturality f) (.op n)
    simpa only [NatTrans.comp_app, SimplicialObject.const,
      Functor.const_obj_obj, Functor.const_map_app] using h

-- Source weakness and all original boundary classes are earned from the chosen factors.
example (X : C) (n : SimplexCategory) :
    weakEquivalences C (((augmentation (cof d)).app X).app n) ∧
      weakEquivalences C (((coaugmentation (fib d)).app X).app (.op n)) ∧
      cofibrations C (ReedyStructure.latchingMap SimplexCategory.reedy
        ((leftFrame (cof d)).obj X) n) ∧
      fibrations C (ReedyStructure.matchingMap SimplicialObject.reedyStructure
        ((rightFrame (fib d)).obj X) (.op n)) :=
  ⟨augmentation_weak (cof d) X n, coaugmentation_weak (fib d) X (.op n),
    leftFrame_latching_cofibration (cof d) X n, rightFrame_matching_fibration (fib d) X (.op n)⟩

-- The same actual I-resolution remains a trivial fibration after an actual cofibration change.
example (M₁ : ModelCategory C)
    (hCof : (let : ModelCategory C := M₀; cofibrations C) =
      (let : ModelCategory C := M₁; cofibrations C)) (X : C) (n : SimplexCategory) :
    let p := (let : ModelCategory C := M₀; ((leftResolution (cof d)).app X).app n)
    let : ModelCategory C := M₁
    trivialFibrations C p := by
  let : ModelCategory C := M₀
  have hp : trivialFibrations C (((leftResolution (cof d)).app X).app n) :=
    leftResolution_trivialFibration (cof d) X n
  exact (ModelCategory.trivialFibrations_eq_of_cofibrations_eq M₀ M₁ hCof).le _ hp
