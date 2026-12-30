/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ProjectiveBifunctorBalance

/-!
# Naturality of the biadditive projective balance comparison

Actual maps of the two original projective resolutions commute with both
augmentation maps and single-factor charts. Their native computing
isomorphisms use the degree-zero equations obtained from the full
augmentation squares. The two readers of the common total therefore give
a comparison natural in both source variables.

The proof is independent of module categories and all three category
universes remain independent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u₁ v₁ u₂ v₂ uE vE

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasProjectiveResolutions C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasProjectiveResolutions C₂]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C₁ ⥤ C₂ ⥤ E) [F.Additive] [∀ X : C₁, (F.obj X).Additive]
  [hF : ProjectivePartialExact F]

local notation "CX" => C₁
local notation "CY" => C₂
local notation "CZ" => E
local notation "c" => ComplexShape.down ℕ

protected abbrev G : ChainComplex CX ℕ ⥤ ChainComplex CY ℕ ⥤ HomologicalComplex₂ CZ c c :=
  F.mapBifunctorHomologicalComplex c c

variable {X X' : C₁} {Y Y' : C₂}

protected def doubleMap (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : (P.complex : ChainComplex C₁ ℕ) ⟶ P'.complex)
    (q : (Q.complex : ChainComplex C₂ ℕ) ⟶ Q'.complex) :
    projectiveResolutionBifunctorBicomplex F P Q ⟶
      projectiveResolutionBifunctorBicomplex F P' Q' :=
  ((Functor.G F).map p).app Q.complex ≫ ((Functor.G F).obj P'.complex).map q

protected def rightStageMap (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (p : (P.complex : ChainComplex C₁ ℕ) ⟶ P'.complex) (g : Y ⟶ Y') :
    ((Functor.G F).obj P.complex).obj ((ChainComplex.single₀ CY).obj Y) ⟶
      ((Functor.G F).obj P'.complex).obj ((ChainComplex.single₀ CY).obj Y') :=
  ((Functor.G F).map p).app ((ChainComplex.single₀ CY).obj Y) ≫
    ((Functor.G F).obj P'.complex).map ((ChainComplex.single₀ CY).map g)

protected def leftStageMap (Q : ProjectiveResolution Y) (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (q : (Q.complex : ChainComplex C₂ ℕ) ⟶ Q'.complex) :
    ((Functor.G F).obj ((ChainComplex.single₀ CX).obj X)).obj Q.complex ⟶
      ((Functor.G F).obj ((ChainComplex.single₀ CX).obj X')).obj Q'.complex :=
  ((Functor.G F).map ((ChainComplex.single₀ CX).map f)).app Q.complex ≫
    ((Functor.G F).obj ((ChainComplex.single₀ CX).obj X')).map q

private def firstModelMap (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (p : (P.complex : ChainComplex C₁ ℕ) ⟶ P'.complex) (g : Y ⟶ Y') :
    ((F.flip.obj Y).mapHomologicalComplex c).obj P.complex ⟶
      ((F.flip.obj Y').mapHomologicalComplex c).obj P'.complex :=
  ((F.flip.obj Y).mapHomologicalComplex c).map p ≫
    (NatTrans.mapHomologicalComplex (F.flip.map g) c).app P'.complex

private def secondModelMap (Q : ProjectiveResolution Y) (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (q : (Q.complex : ChainComplex C₂ ℕ) ⟶ Q'.complex) :
    ((F.obj X).mapHomologicalComplex c).obj Q.complex ⟶
      ((F.obj X').mapHomologicalComplex c).obj Q'.complex :=
  (NatTrans.mapHomologicalComplex (F.map f) c).app Q.complex ≫
    ((F.obj X').mapHomologicalComplex c).map q

private def firstDerivedMap (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    ((F.flip.obj Y).leftDerived n).obj X ⟶ ((F.flip.obj Y').leftDerived n).obj X' :=
  ((F.flip.obj Y).leftDerived n).map f ≫ (NatTrans.leftDerived (F.flip.map g) n).app X'

private def secondDerivedMap (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    ((F.obj X).leftDerived n).obj Y ⟶ ((F.obj X').leftDerived n).obj Y' :=
  (NatTrans.leftDerived (F.map f) n).app Y ≫ ((F.obj X').leftDerived n).map g

theorem projectiveResolutionBifunctorRightAugmentation_naturality
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex) (g : Y ⟶ Y')
    (hq : q ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ CY).map g) :
    Functor.doubleMap F P Q P' Q' p q ≫ projectiveResolutionBifunctorRightAugmentation F P' Q' =
      projectiveResolutionBifunctorRightAugmentation F P Q ≫ Functor.rightStageMap F P P' p g := by
  dsimp only [Functor.doubleMap, Functor.rightStageMap, projectiveResolutionBifunctorRightAugmentation]
  calc
    (((Functor.G F).map p).app Q.complex ≫ ((Functor.G F).obj P'.complex).map q) ≫
        ((Functor.G F).obj P'.complex).map Q'.π =
      ((Functor.G F).map p).app Q.complex ≫ ((Functor.G F).obj P'.complex).map (q ≫ Q'.π) := by
        rw [Functor.map_comp, Category.assoc]
    _ = ((Functor.G F).map p).app Q.complex ≫
        ((Functor.G F).obj P'.complex).map (Q.π ≫ (ChainComplex.single₀ CY).map g) := by rw [hq]
    _ = ((Functor.G F).obj P.complex).map Q.π ≫
        ((Functor.G F).map p).app ((ChainComplex.single₀ CY).obj Y) ≫
          ((Functor.G F).obj P'.complex).map ((ChainComplex.single₀ CY).map g) := by
      rw [Functor.map_comp, ← NatTrans.naturality_assoc]

theorem projectiveResolutionBifunctorLeftAugmentation_naturality
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex) (f : X ⟶ X')
    (hp : p ≫ P'.π = P.π ≫ (ChainComplex.single₀ CX).map f) :
    Functor.doubleMap F P Q P' Q' p q ≫ projectiveResolutionBifunctorLeftAugmentation F P' Q' =
      projectiveResolutionBifunctorLeftAugmentation F P Q ≫ Functor.leftStageMap F Q Q' f q := by
  dsimp only [Functor.doubleMap, Functor.leftStageMap, projectiveResolutionBifunctorLeftAugmentation]
  calc
    (((Functor.G F).map p).app Q.complex ≫ ((Functor.G F).obj P'.complex).map q) ≫
        ((Functor.G F).map P'.π).app Q'.complex =
      ((Functor.G F).map p).app Q.complex ≫ ((Functor.G F).map P'.π).app Q.complex ≫
        ((Functor.G F).obj ((ChainComplex.single₀ CX).obj X')).map q := by
          rw [Category.assoc, NatTrans.naturality]
    _ = ((Functor.G F).map (p ≫ P'.π)).app Q.complex ≫
        ((Functor.G F).obj ((ChainComplex.single₀ CX).obj X')).map q := by
      rw [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    _ = ((Functor.G F).map (P.π ≫ (ChainComplex.single₀ CX).map f)).app Q.complex ≫
        ((Functor.G F).obj ((ChainComplex.single₀ CX).obj X')).map q := by rw [hp]
    _ = ((Functor.G F).map P.π).app Q.complex ≫
        ((Functor.G F).map ((ChainComplex.single₀ CX).map f)).app Q.complex ≫
          ((Functor.G F).obj ((ChainComplex.single₀ CX).obj X')).map q := by
      rw [Functor.map_comp, NatTrans.comp_app, Category.assoc]

protected def doubleTotalMap (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : (P.complex : ChainComplex C₁ ℕ) ⟶ P'.complex)
    (q : (Q.complex : ChainComplex C₂ ℕ) ⟶ Q'.complex) :
    projectiveResolutionBifunctorTotal F P Q ⟶ projectiveResolutionBifunctorTotal F P' Q' :=
  HomologicalComplex₂.total.map (Functor.doubleMap F P Q P' Q' p q) c

protected def rightTotalMap (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (Q : ProjectiveResolution Y) (Q' : ProjectiveResolution Y')
    (p : (P.complex : ChainComplex C₁ ℕ) ⟶ P'.complex) (g : Y ⟶ Y') :
    projectiveResolutionBifunctorRightTotal F P Q ⟶ projectiveResolutionBifunctorRightTotal F P' Q' :=
  HomologicalComplex₂.total.map (Functor.rightStageMap F P P' p g) c

protected def leftTotalMap (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (Q : ProjectiveResolution Y) (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (q : (Q.complex : ChainComplex C₂ ℕ) ⟶ Q'.complex) :
    projectiveResolutionBifunctorLeftTotal F P Q ⟶ projectiveResolutionBifunctorLeftTotal F P' Q' :=
  HomologicalComplex₂.total.map (Functor.leftStageMap F Q Q' f q) c

private theorem total_map_square
    {A B D T : HomologicalComplex₂ E c c}
    {α : A ⟶ B} {β : B ⟶ T} {γ : A ⟶ D} {δ : D ⟶ T}
    (h : α ≫ β = γ ≫ δ) :
    HomologicalComplex₂.total.map α c ≫ HomologicalComplex₂.total.map β c =
      HomologicalComplex₂.total.map γ c ≫ HomologicalComplex₂.total.map δ c := by
  have hMap := congrArg (fun k : A ⟶ T => HomologicalComplex₂.total.map k c) h
  exact Eq.trans (HomologicalComplex₂.total.map_comp (φ := α) (ψ := β) (c₁₂ := c)).symm
    (Eq.trans hMap (HomologicalComplex₂.total.map_comp (φ := γ) (ψ := δ) (c₁₂ := c)))

theorem projectiveResolutionBifunctorRightTotalAugmentation_naturality
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex) (g : Y ⟶ Y')
    (hq : q ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ CY).map g) :
    Functor.doubleTotalMap F P Q P' Q' p q ≫
        projectiveResolutionBifunctorRightTotalAugmentation F P' Q' =
      projectiveResolutionBifunctorRightTotalAugmentation F P Q ≫ Functor.rightTotalMap F P P' Q Q' p g := by
  let t := Functor.doubleMap F P Q P' Q' p q
  let a := projectiveResolutionBifunctorRightAugmentation F P' Q'
  let b := projectiveResolutionBifunctorRightAugmentation F P Q
  let s := Functor.rightStageMap F P P' p g
  change HomologicalComplex₂.total.map t c ≫ HomologicalComplex₂.total.map a c =
    HomologicalComplex₂.total.map b c ≫ HomologicalComplex₂.total.map s c
  have h : t ≫ a = b ≫ s :=
    projectiveResolutionBifunctorRightAugmentation_naturality F P Q P' Q' p q g hq
  exact total_map_square h

theorem projectiveResolutionBifunctorLeftTotalAugmentation_naturality
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex) (f : X ⟶ X')
    (hp : p ≫ P'.π = P.π ≫ (ChainComplex.single₀ CX).map f) :
    Functor.doubleTotalMap F P Q P' Q' p q ≫
        projectiveResolutionBifunctorLeftTotalAugmentation F P' Q' =
      projectiveResolutionBifunctorLeftTotalAugmentation F P Q ≫ Functor.leftTotalMap F P P' Q Q' f q := by
  rw [projectiveResolutionBifunctorLeftTotalAugmentation_eq_native,
    projectiveResolutionBifunctorLeftTotalAugmentation_eq_native]
  let t := Functor.doubleMap F P Q P' Q' p q
  let a := projectiveResolutionBifunctorLeftAugmentation F P' Q'
  let b := projectiveResolutionBifunctorLeftAugmentation F P Q
  let s := Functor.leftStageMap F Q Q' f q
  change HomologicalComplex₂.total.map t c ≫ HomologicalComplex₂.total.map a c =
    HomologicalComplex₂.total.map b c ≫ HomologicalComplex₂.total.map s c
  have h : t ≫ a = b ≫ s :=
    projectiveResolutionBifunctorLeftAugmentation_naturality F P Q P' Q' p q f hp
  exact total_map_square h

private theorem rightStageMap_cell
    (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (p : P.complex ⟶ P'.complex) (g : Y ⟶ Y') (n : ℕ) :
    ((Functor.rightStageMap F P P' p g).f n).f 0 = (firstModelMap F P P' p g).f n := by
  change (F.map (p.f n)).app Y ≫ (F.obj (P'.complex.X n)).map
    (((ChainComplex.single₀ CY).map g).f 0) = _
  rw [ChainComplex.single₀_map_f_zero]
  rfl

private theorem leftStageMap_cell
    (Q : ProjectiveResolution Y) (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (q : Q.complex ⟶ Q'.complex) (n : ℕ) :
    ((Functor.leftStageMap F Q Q' f q).f 0).f n = (secondModelMap F Q Q' f q).f n := by
  change (F.map (((ChainComplex.single₀ CX).map f).f 0)).app (Q.complex.X n) ≫
    (F.obj X').map (q.f n) = _
  rw [ChainComplex.single₀_map_f_zero]
  rfl

private theorem rightChart_square
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (g : Y ⟶ Y') :
    firstModelMap F P P' p g ≫ (projectiveResolutionBifunctorRightSingleTotalIso F P' Q').hom =
      (projectiveResolutionBifunctorRightSingleTotalIso F P Q).hom ≫
        Functor.rightTotalMap F P P' Q Q' p g := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f,
    projectiveResolutionBifunctorRightSingleTotalIso_hom_f]
  rw [← rightStageMap_cell F P P' p g n]
  exact (HomologicalComplex₂.ιTotal_map _ _ (Functor.rightStageMap F P P' p g)
    c n 0 n (Nat.add_zero n)).symm

private theorem leftChart_square
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (q : Q.complex ⟶ Q'.complex) :
    secondModelMap F Q Q' f q ≫ (projectiveResolutionBifunctorLeftSingleTotalIso F P' Q').hom =
      (projectiveResolutionBifunctorLeftSingleTotalIso F P Q).hom ≫
        Functor.leftTotalMap F P P' Q Q' f q := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f,
    projectiveResolutionBifunctorLeftSingleTotalIso_hom_f]
  rw [← leftStageMap_cell F Q Q' f q n]
  exact (HomologicalComplex₂.ιTotal_map _ _ (Functor.leftStageMap F Q Q' f q)
    c 0 n n (Nat.zero_add n)).symm

@[reassoc]
private theorem rightChart_homology_square
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (g : Y ⟶ Y') (n : ℕ) :
    HomologicalComplex.homologyMap (firstModelMap F P P' p g) n ≫
        (HomologicalComplex.homologyMapIso
          (projectiveResolutionBifunctorRightSingleTotalIso F P' Q') n).hom =
      (HomologicalComplex.homologyMapIso
        (projectiveResolutionBifunctorRightSingleTotalIso F P Q) n).hom ≫
          HomologicalComplex.homologyMap (Functor.rightTotalMap F P P' Q Q' p g) n := by
  simpa only [HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMap_comp] using
    congrArg (fun f => HomologicalComplex.homologyMap f n)
      (rightChart_square F P Q P' Q' p g)

@[reassoc]
private theorem leftChart_homology_square
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (q : Q.complex ⟶ Q'.complex) (n : ℕ) :
    HomologicalComplex.homologyMap (secondModelMap F Q Q' f q) n ≫
        (HomologicalComplex.homologyMapIso
          (projectiveResolutionBifunctorLeftSingleTotalIso F P' Q') n).hom =
      (HomologicalComplex.homologyMapIso
        (projectiveResolutionBifunctorLeftSingleTotalIso F P Q) n).hom ≫
          HomologicalComplex.homologyMap (Functor.leftTotalMap F P P' Q Q' f q) n := by
  simpa only [HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMap_comp] using
    congrArg (fun f => HomologicalComplex.homologyMap f n)
      (leftChart_square F P Q P' Q' f q)

@[reassoc]
private theorem rightAugmentation_homology_square
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex) (g : Y ⟶ Y')
    (hq : q ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ CY).map g) (n : ℕ) :
    HomologicalComplex.homologyMap (Functor.doubleTotalMap F P Q P' Q' p q) n ≫
        HomologicalComplex.homologyMap
          (projectiveResolutionBifunctorRightTotalAugmentation F P' Q') n =
      HomologicalComplex.homologyMap (projectiveResolutionBifunctorRightTotalAugmentation F P Q) n ≫
        HomologicalComplex.homologyMap (Functor.rightTotalMap F P P' Q Q' p g) n := by
  simpa only [HomologicalComplex.homologyMap_comp] using
    congrArg (fun f => HomologicalComplex.homologyMap f n)
      (projectiveResolutionBifunctorRightTotalAugmentation_naturality F P Q P' Q' p q g hq)

@[reassoc]
private theorem leftAugmentation_homology_square
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex) (f : X ⟶ X')
    (hp : p ≫ P'.π = P.π ≫ (ChainComplex.single₀ CX).map f) (n : ℕ) :
    HomologicalComplex.homologyMap (Functor.doubleTotalMap F P Q P' Q' p q) n ≫
        HomologicalComplex.homologyMap
          (projectiveResolutionBifunctorLeftTotalAugmentation F P' Q') n =
      HomologicalComplex.homologyMap (projectiveResolutionBifunctorLeftTotalAugmentation F P Q) n ≫
        HomologicalComplex.homologyMap (Functor.leftTotalMap F P P' Q Q' f q) n := by
  simpa only [HomologicalComplex.homologyMap_comp] using
    congrArg (fun f => HomologicalComplex.homologyMap f n)
      (projectiveResolutionBifunctorLeftTotalAugmentation_naturality F P Q P' Q' p q f hp)

private theorem coefficient_computing_square
    {A D : Type*} [Category* A] [Category* D] [Abelian A] [Abelian D]
    [HasProjectiveResolutions A] (F₀ F₁ : A ⥤ D) [F₀.Additive] [F₁.Additive]
    (α : F₀ ⟶ F₁) {Z : A} (P : ProjectiveResolution Z) (n : ℕ) :
    (NatTrans.leftDerived α n).app Z ≫ (P.isoLeftDerivedObj F₁ n).hom =
      (P.isoLeftDerivedObj F₀ n).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α c).app P.complex) n := by
  rw [ProjectiveResolution.leftDerived_app_eq α P n]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

private theorem resolution_augmentation_f_zero
    {A : Type*} [Category* A] [Abelian A] {U U' : A}
    (P : ProjectiveResolution U) (P' : ProjectiveResolution U')
    (f : U ⟶ U') (p : P.complex ⟶ P'.complex)
    (hp : p ≫ P'.π = P.π ≫ (ChainComplex.single₀ A).map f) :
    p.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ f := by
  let π₀ : P.complex.X 0 ⟶ U := P.π.f 0
  let π₀' : P'.complex.X 0 ⟶ U' := P'.π.f 0
  let f₀ : U ⟶ U' := ((ChainComplex.single₀ A).map f).f 0
  have h : p.f 0 ≫ π₀' = π₀ ≫ f₀ :=
    congrArg (fun k : P.complex ⟶ (ChainComplex.single₀ A).obj U' =>
      (k.f 0 : P.complex.X 0 ⟶ U')) hp
  have hf₀ : f₀ = f := ChainComplex.single₀_map_f_zero f
  change p.f 0 ≫ π₀' = π₀ ≫ f
  exact Eq.trans h (congrArg (fun k : U ⟶ U' => π₀ ≫ k) hf₀)

@[reassoc]
private theorem firstComputing_square
    (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (f : X ⟶ X') (g : Y ⟶ Y') (p : P.complex ⟶ P'.complex)
    (hp : p ≫ P'.π = P.π ≫ (ChainComplex.single₀ CX).map f) (n : ℕ) :
    firstDerivedMap F f g n ≫ (P'.isoLeftDerivedObj (F.flip.obj Y') n).hom =
      (P.isoLeftDerivedObj (F.flip.obj Y) n).hom ≫
        HomologicalComplex.homologyMap (firstModelMap F P P' p g) n := by
  have hp0 : p.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ f :=
    resolution_augmentation_f_zero P P' f p hp
  dsimp only [firstDerivedMap]
  calc
    (((F.flip.obj Y).leftDerived n).map f ≫
        (NatTrans.leftDerived (F.flip.map g) n).app X') ≫
          (P'.isoLeftDerivedObj (F.flip.obj Y') n).hom =
      ((F.flip.obj Y).leftDerived n).map f ≫
        (P'.isoLeftDerivedObj (F.flip.obj Y) n).hom ≫
          HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex (F.flip.map g) c).app P'.complex) n := by
      rw [Category.assoc, coefficient_computing_square]
    _ = (P.isoLeftDerivedObj (F.flip.obj Y) n).hom ≫
        HomologicalComplex.homologyMap
          (((F.flip.obj Y).mapHomologicalComplex c).map p) n ≫
            HomologicalComplex.homologyMap
              ((NatTrans.mapHomologicalComplex (F.flip.map g) c).app P'.complex) n := by
      rw [← Category.assoc,
        ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P P' p hp0
          (F.flip.obj Y) n, Category.assoc] <;> rfl
    _ = _ := by rw [firstModelMap, HomologicalComplex.homologyMap_comp]

@[reassoc]
private theorem secondComputing_square
    (Q : ProjectiveResolution Y) (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (g : Y ⟶ Y') (q : Q.complex ⟶ Q'.complex)
    (hq : q ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ CY).map g) (n : ℕ) :
    secondDerivedMap F f g n ≫ (Q'.isoLeftDerivedObj (F.obj X') n).hom =
      (Q.isoLeftDerivedObj (F.obj X) n).hom ≫
        HomologicalComplex.homologyMap (secondModelMap F Q Q' f q) n := by
  have hq0 : q.f 0 ≫ Q'.π.f 0 = Q.π.f 0 ≫ g :=
    resolution_augmentation_f_zero Q Q' g q hq
  dsimp only [secondDerivedMap]
  calc
    ((NatTrans.leftDerived (F.map f) n).app Y ≫ ((F.obj X').leftDerived n).map g) ≫
        (Q'.isoLeftDerivedObj (F.obj X') n).hom =
      (NatTrans.leftDerived (F.map f) n).app Y ≫
        (Q.isoLeftDerivedObj (F.obj X') n).hom ≫
          HomologicalComplex.homologyMap (((F.obj X').mapHomologicalComplex c).map q) n := by
      rw [Category.assoc,
        ProjectiveResolution.isoLeftDerivedObj_hom_naturality g Q Q' q hq0 (F.obj X') n] <;> rfl
    _ = (Q.isoLeftDerivedObj (F.obj X) n).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (F.map f) c).app Q.complex) n ≫
            HomologicalComplex.homologyMap (((F.obj X').mapHomologicalComplex c).map q) n := by
      rw [← Category.assoc, coefficient_computing_square, Category.assoc]
    _ = _ := by rw [secondModelMap, HomologicalComplex.homologyMap_comp]

@[reassoc]
private theorem firstReader_square
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (g : Y ⟶ Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex)
    (hp : p ≫ P'.π = P.π ≫ (ChainComplex.single₀ CX).map f)
    (hq : q ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ CY).map g) (n : ℕ) :
    HomologicalComplex.homologyMap (Functor.doubleTotalMap F P Q P' Q' p q) n ≫
        (projectiveBifunctorFirstDerivedReader F P' Q' n).hom =
      (projectiveBifunctorFirstDerivedReader F P Q n).hom ≫ firstDerivedMap F f g n := by
  apply (cancel_mono ((P'.isoLeftDerivedObj (F.flip.obj Y') n).hom ≫
    (HomologicalComplex.homologyMapIso
      (projectiveResolutionBifunctorRightSingleTotalIso F P' Q') n).hom)).1
  dsimp only [projectiveBifunctorFirstDerivedReader, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [firstComputing_square_assoc F P P' f g p hp n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [rightChart_homology_square F P Q P' Q' p g n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact rightAugmentation_homology_square F P Q P' Q' p q g hq n

@[reassoc]
private theorem secondReader_square
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (g : Y ⟶ Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex)
    (hp : p ≫ P'.π = P.π ≫ (ChainComplex.single₀ CX).map f)
    (hq : q ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ CY).map g) (n : ℕ) :
    HomologicalComplex.homologyMap (Functor.doubleTotalMap F P Q P' Q' p q) n ≫
        (projectiveBifunctorSecondDerivedReader F P' Q' n).hom =
      (projectiveBifunctorSecondDerivedReader F P Q n).hom ≫ secondDerivedMap F f g n := by
  apply (cancel_mono ((Q'.isoLeftDerivedObj (F.obj X') n).hom ≫
    (HomologicalComplex.homologyMapIso
      (projectiveResolutionBifunctorLeftSingleTotalIso F P' Q') n).hom)).1
  dsimp only [projectiveBifunctorSecondDerivedReader, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [secondComputing_square_assoc F Q Q' f g q hq n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [leftChart_homology_square F P Q P' Q' f q n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact leftAugmentation_homology_square F P Q P' Q' p q f hp n

/-- The balanced comparison is natural in both source arguments for their actual
resolution lifts. -/
@[reassoc]
theorem projectiveBifunctorLeftDerivedBalanceIso_naturality
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (g : Y ⟶ Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex)
    (hp : p ≫ P'.π = P.π ≫ (ChainComplex.single₀ CX).map f)
    (hq : q ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ CY).map g) (n : ℕ) :
    ((F.flip.obj Y).leftDerived n).map f ≫
        (NatTrans.leftDerived (F.flip.map g) n).app X' ≫
          (projectiveBifunctorLeftDerivedBalanceIso F P' Q' n).hom =
      (projectiveBifunctorLeftDerivedBalanceIso F P Q n).hom ≫
        (NatTrans.leftDerived (F.map f) n).app Y ≫ ((F.obj X').leftDerived n).map g := by
  have hBalance : firstDerivedMap F f g n ≫ (projectiveBifunctorLeftDerivedBalanceIso F P' Q' n).hom =
      (projectiveBifunctorLeftDerivedBalanceIso F P Q n).hom ≫ secondDerivedMap F f g n := by
    let r := projectiveBifunctorFirstDerivedReader F P Q n
    let r' := projectiveBifunctorFirstDerivedReader F P' Q' n
    let s := projectiveBifunctorSecondDerivedReader F P Q n
    let s' := projectiveBifunctorSecondDerivedReader F P' Q' n
    let b := projectiveBifunctorLeftDerivedBalanceIso F P Q n
    let b' := projectiveBifunctorLeftDerivedBalanceIso F P' Q' n
    let t : (projectiveResolutionBifunctorTotal F P Q).homology n ⟶
        (projectiveResolutionBifunctorTotal F P' Q').homology n :=
      HomologicalComplex.homologyMap (Functor.doubleTotalMap F P Q P' Q' p q) n
    have hStart : r.hom ≫ firstDerivedMap F f g n ≫ b'.hom = t ≫ r'.hom ≫ b'.hom :=
      (firstReader_square_assoc F P Q P' Q' f g p q hp hq n b'.hom).symm
    have hTarget : t ≫ r'.hom ≫ b'.hom = t ≫ s'.hom :=
      congrArg (fun k : (projectiveResolutionBifunctorTotal F P' Q').homology n ⟶
        ((F.obj X').leftDerived n).obj Y' => t ≫ k)
        (projectiveBifunctorLeftDerivedBalanceIso_reader F P' Q' n)
    have hMiddle : t ≫ s'.hom = s.hom ≫ secondDerivedMap F f g n :=
      secondReader_square F P Q P' Q' f g p q hp hq n
    have hEnd : r.hom ≫ b.hom ≫ secondDerivedMap F f g n =
        s.hom ≫ secondDerivedMap F f g n :=
      projectiveBifunctorLeftDerivedBalanceIso_reader_assoc F P Q n (secondDerivedMap F f g n)
    exact (cancel_epi r.hom).1 (Eq.trans hStart (Eq.trans hTarget (Eq.trans hMiddle hEnd.symm)))
  simpa only [firstDerivedMap, secondDerivedMap, Category.assoc] using hBalance

include hF in
/-- The same-order balance comparison using the native selected resolutions. -/
def leftDerivedBalanceObjectIso (X : C₁) (Y : C₂) (n : ℕ) :
    ((F.flip.obj Y).leftDerived n).obj X ≅ ((F.obj X).leftDerived n).obj Y :=
  projectiveBifunctorLeftDerivedBalanceIso F (projectiveResolution X) (projectiveResolution Y) n

/-- The selected-resolution comparison is natural in both original variables. -/
@[reassoc]
theorem leftDerivedBalanceObjectIso_naturality
    {X X' : C₁} {Y Y' : C₂} (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    ((F.flip.obj Y).leftDerived n).map f ≫
      (NatTrans.leftDerived (F.flip.map g) n).app X' ≫
        (leftDerivedBalanceObjectIso F X' Y' n).hom =
          (leftDerivedBalanceObjectIso F X Y n).hom ≫
            (NatTrans.leftDerived (F.map f) n).app Y ≫ ((F.obj X').leftDerived n).map g := by
  exact projectiveBifunctorLeftDerivedBalanceIso_naturality F
    (projectiveResolution X) (projectiveResolution Y)
    (projectiveResolution X') (projectiveResolution Y') f g
    (ProjectiveResolution.lift f _ _) (ProjectiveResolution.lift g _ _)
    (ProjectiveResolution.lift_commutes f _ _) (ProjectiveResolution.lift_commutes g _ _) n

/-- Every pair of original projective resolutions computes the same natural comparison. -/
theorem leftDerivedBalanceObjectIso_eq_of_resolutions
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ) :
    leftDerivedBalanceObjectIso F X Y n = projectiveBifunctorLeftDerivedBalanceIso F P Q n := by
  apply Iso.ext
  have h := projectiveBifunctorLeftDerivedBalanceIso_naturality F P Q
    (projectiveResolution X) (projectiveResolution Y) (𝟙 X) (𝟙 Y)
    (ProjectiveResolution.lift (𝟙 X) P _) (ProjectiveResolution.lift (𝟙 Y) Q _)
    (ProjectiveResolution.lift_commutes (𝟙 X) P _)
    (ProjectiveResolution.lift_commutes (𝟙 Y) Q _) n
  simpa only [Functor.map_id, NatTrans.leftDerived_id, NatTrans.id_app,
    Category.id_comp, Category.comp_id, leftDerivedBalanceObjectIso] using h

local instance (X : C₁) : (F.flip.flip.obj X).Additive := by
  change (F.obj X).Additive
  infer_instance

include hF in
/-- For a biadditive functor whose projective-input partial functors preserve
homology, left derivation in the first and second variables is naturally
isomorphic in the same order. The input contains no balance isomorphism. -/
def leftDerivedBalanceIso (n : ℕ) :
    F.leftDerivedBifunctor n ≅ (F.flip.leftDerivedBifunctor n).flip := by
  refine NatIso.ofComponents (fun X => ?_) ?_
  · refine NatIso.ofComponents (fun Y => leftDerivedBalanceObjectIso F X Y n) ?_
    intro Y Y' g
    change (NatTrans.leftDerived (F.flip.map g) n).app X ≫
        (leftDerivedBalanceObjectIso F X Y' n).hom =
      (leftDerivedBalanceObjectIso F X Y n).hom ≫ ((F.obj X).leftDerived n).map g
    simpa only [Functor.map_id, NatTrans.leftDerived_id, NatTrans.id_app,
      Category.id_comp] using leftDerivedBalanceObjectIso_naturality F (𝟙 X) g n
  · intro X X' f
    ext Y
    change ((F.flip.obj Y).leftDerived n).map f ≫
        (leftDerivedBalanceObjectIso F X' Y n).hom =
      (leftDerivedBalanceObjectIso F X Y n).hom ≫ (NatTrans.leftDerived (F.map f) n).app Y
    simpa only [Functor.map_id, NatTrans.leftDerived_id, NatTrans.id_app,
      Category.id_comp, Category.comp_id] using leftDerivedBalanceObjectIso_naturality F f (𝟙 Y) n

@[simp]
theorem leftDerivedBalanceIso_app_app (X : C₁) (Y : C₂) (n : ℕ) :
    ((leftDerivedBalanceIso F n).app X).app Y = leftDerivedBalanceObjectIso F X Y n := rfl

/-- The natural comparison retains the characteristic equation on the
common total of any supplied pair of projective resolutions. -/
@[reassoc]
theorem leftDerivedBalanceIso_reader
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ) :
    (projectiveBifunctorFirstDerivedReader F P Q n).hom ≫
      (((leftDerivedBalanceIso F n).app X).app Y).hom =
        (projectiveBifunctorSecondDerivedReader F P Q n).hom := by
  rw [leftDerivedBalanceIso_app_app, leftDerivedBalanceObjectIso_eq_of_resolutions]
  exact projectiveBifunctorLeftDerivedBalanceIso_reader F P Q n

end CategoryTheory.Functor
