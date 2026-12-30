/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfFunctorialResolutions
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Right derived functors on unbounded derived categories

Right derived functors of additive functors from a Grothendieck abelian category, on unbounded
derived categories, are computed by K-injective complexes (`isIso_unit`) and are triangulated
(`isTriangulated`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace MathlibExt.RightDerivedKInjective

universe w v u v' u' wC wD

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{wD} D]

variable (C) in
-- K-injective complexes.
abbrev kInj : ObjectProperty (CochainComplex C ℤ) := fun K => K.IsKInjective

variable (C) in
-- The inclusion of the K-injective complexes.
@[simps]
def localizer : LocalizerMorphism
    ((HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).inverseImage (kInj C).ι)
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) where
  functor := (kInj C).ι
  map := le_rfl

variable (C) in
/-- **K-injective complexes give a right derivability structure.** For a Grothendieck abelian
category, the inclusion of the K-injective complexes into the cochain complexes, both with their
quasi-isomorphisms, is a right derivability structure. -/
instance isRightDerivabilityStructure : (localizer C).IsRightDerivabilityStructure := by
  let ρ : CochainComplex C ℤ ⥤ (kInj C).FullSubcategory :=
    (kInj C).lift (CochainComplex.kInjectiveResolutionFunctor.{w} C) (fun K => inferInstance)
  have : (localizer C).functor.Full := inferInstanceAs (kInj C).ι.Full
  have : (localizer C).functor.Faithful := inferInstanceAs (kInj C).ι.Faithful
  exact LocalizerMorphism.isRightDerivabilityStructure_of_functorial_resolutions
    (localizer C) (ρ := ρ) (CochainComplex.kInjectiveResolutionInclusion.{w} C)
    (fun K => (CochainComplex.kInjectiveResolutionInclusion_quasiIso.{w} C K :)) rfl

variable (G : C ⥤ D) [G.Additive] {RG : DerivedCategory C ⥤ DerivedCategory D}
  (α : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RG)
  [RG.IsRightDerivedFunctor α (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))]

omit [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C] in
lemma derives : (localizer C).Derives
    (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) := by
  intro K L f hf
  have := K.property
  have := L.property
  have h1 : HomologicalComplex.homotopyEquivalences C (.up ℤ) f.hom :=
    (CochainComplex.IsKInjective.quasiIso_iff f.hom).1 hf
  obtain ⟨e, he⟩ := h1
  have h2 : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) := by
    rw [← he]
    exact (G.mapHomotopyEquiv e).quasiIso_hom
  exact (inferInstance : IsIso (DerivedCategory.Q.map
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)))

/-- **Right derived functors at K-injective complexes.** Let `G` be an additive functor from a
Grothendieck abelian category to an abelian category and `RG` a right derived functor of `G` on
unbounded derived categories, with unit `α`. If `J` is a K-injective complex, then `α` is an
isomorphism at `J`. -/
lemma isIso_unit (J : CochainComplex C ℤ) [hJ : J.IsKInjective] : IsIso (α.app J) :=
  (derives G).isIso_of_isRightDerivedFunctor α ⟨J, hJ⟩

omit [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C] in
lemma isKInjective_mappingCone {K L : CochainComplex C ℤ} (f : K ⟶ L) [hK : K.IsKInjective]
    [hL : L.IsKInjective] : (CochainComplex.mappingCone f).IsKInjective := by
  rw [CochainComplex.isKInjective_iff_rightOrthogonal] at hK hL ⊢
  exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ _
    (HomotopyCategory.mappingCone_triangleh_distinguished f) hK hL

/-- **Right derived functors are triangulated.** Let `G` be an additive functor from a Grothendieck
abelian category to an abelian category and `RG` a right derived functor of `G` on unbounded derived
categories, with unit `α`. If `RG` commutes with shifts and `α` is compatible with them, then `RG`
is a triangulated functor. -/
lemma isTriangulated [RG.CommShift ℤ] [NatTrans.CommShift α ℤ] : RG.IsTriangulated where
  map_distinguished T hT := by
    rw [DerivedCategory.mem_distTriang_iff] at hT
    obtain ⟨X, Y, f, ⟨e⟩⟩ := hT
    let I := CochainComplex.kInjectiveResolutionFunctor.{w} C
    let ι := CochainComplex.kInjectiveResolutionInclusion.{w} C
    let φ := DerivedCategory.Q.mapTriangle.map (CochainComplex.mappingCone.triangleMap f (I.map f)
      (ι.app X) (ι.app Y) (ι.naturality f))
    have h1 : IsIso φ.hom₁ := (inferInstance : IsIso (DerivedCategory.Q.map (ι.app X)))
    have h2 : IsIso φ.hom₂ := (inferInstance : IsIso (DerivedCategory.Q.map (ι.app Y)))
    have h3 : IsIso φ.hom₃ := isIso₃_of_isIso₁₂ φ
      (DerivedCategory.mappingCone_triangle_distinguished f)
      (DerivedCategory.mappingCone_triangle_distinguished (I.map f)) h1 h2
    have h4 : IsIso φ := Triangle.isIso_of_isIsos _ h1 h2 h3
    refine isomorphic_distinguished _ ?_ _ (RG.mapTriangle.mapIso (e ≪≫ asIso φ))
    have : (CochainComplex.mappingCone (I.map f)).IsKInjective := isKInjective_mappingCone _
    have a1 : IsIso (α.app (I.obj X)) := isIso_unit G α _
    have a2 : IsIso (α.app (I.obj Y)) := isIso_unit G α _
    have a3 : IsIso (α.app (CochainComplex.mappingCone (I.map f))) := isIso_unit G α _
    refine isomorphic_distinguished _
      (DerivedCategory.mappingCone_triangle_distinguished
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map (I.map f))) _ ?_
    refine ?_ ≪≫ DerivedCategory.Q.mapTriangle.mapIso
      (CochainComplex.mappingCone.mapTriangleIso (I.map f) G)
    refine (Triangle.isoMk _ _ (@asIso _ _ _ _ _ a1) (@asIso _ _ _ _ _ a2)
      (@asIso _ _ _ _ _ a3) ?_ ?_ ?_).symm
    · exact α.naturality _
    · exact α.naturality _
    · have h5 := NatTrans.shift_app_comm α (1 : ℤ) (I.obj X)
      have h6 := α.naturality (CochainComplex.mappingCone.triangle (I.map f)).mor₃
      simp only [Functor.commShiftIso_comp_hom_app, Functor.comp_map, Functor.comp_obj] at h5 h6
      dsimp [Functor.mapTriangle]
      simp only [Functor.map_comp, Category.assoc] at h5 ⊢
      let a := DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (CochainComplex.mappingCone.triangle (I.map f)).mor₃)
      exact (congrArg (a ≫ ·) h5).trans ((reassoc_of% h6) _)

end MathlibExt.RightDerivedKInjective
