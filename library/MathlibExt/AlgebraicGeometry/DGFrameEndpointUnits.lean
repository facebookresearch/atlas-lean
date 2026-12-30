/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DGFrameAllSimplexUnits
import MathlibExt.CategoryTheory.DGFrameMappingKan
import MathlibExt.CategoryTheory.DGPathCategory
import MathlibExt.CategoryTheory.DGInductionUnitQuasiIso
import Mathlib.Algebra.Homology.BifunctorHomotopy

/-!
# Endpoint units of a DG frame are quasi-isomorphisms

All vertices of a cosimplicial term of a DG frame restrict the same unit of induction
along the common degeneracy, tensored with a coefficient DG algebra. These restrictions are
quasi-isomorphisms at every object, over any commutative ground ring and for every coefficient
algebra, with no flatness assumption.

Source: Toen--Vaquie math/0503269v5, Section3.1 pp36--37 and the DG-module
mapping-space description; original normalized DG/module source
revisions and licenses remain in the imported models.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MathlibExt.AlgebraicGeometry.DGFrameEndpointUnits

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.Opposite
open HomologicalComplex (tensorHom_eq_mapBifunctorMap)
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGPathCategory
open MathlibExt.CategoryTheory.DGModuleAcyclicHom
open MathlibExt.CategoryTheory.DGInductionUnitQuasiIso
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DGFrameCoefficientUnits
open scoped Simplicial

universe u
variable {k : Type u} [CommRing k]

/-- Tensoring a homotopy equivalence of complexes with a fixed complex is a quasi-isomorphism. -/
theorem quasiIso_tensorHom_id {X Y : Cochains k} (f : X ⟶ Y) (Z : Cochains k)
    [IsIso ((HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)).map f)] :
    QuasiIso (f ⊗ₘ 𝟙 Z) := by
  obtain ⟨g, hg⟩ := (HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)).map_surjective
    (inv ((HomotopyCategory.quotient _ _).map f))
  let κ {V W : Cochains k} (a : V ⟶ W) :=
    (HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)).map a
  have tensor {V W : Cochains k} {a b : V ⟶ W} (h : κ a = κ b) :
      Homotopy (a ⊗ₘ 𝟙 Z) (b ⊗ₘ 𝟙 Z) := by
    rw [tensorHom_eq_mapBifunctorMap, tensorHom_eq_mapBifunctorMap]
    exact HomologicalComplex.mapBifunctorMapHomotopy₁ (HomotopyCategory.homotopyOfEq _ _ h) _ _ _
  let e : HomotopyEquiv (X ⊗ Z) (Y ⊗ Z) :=
    { hom := f ⊗ₘ 𝟙 Z
      inv := g ⊗ₘ 𝟙 Z
      homotopyHomInvId := (Homotopy.ofEq (by simp)).trans
        ((tensor (a := f ≫ g) (b := 𝟙 X) (by
          simp only [κ, Functor.map_comp, hg, IsIso.hom_inv_id,
            CategoryTheory.Functor.map_id])).trans
            (Homotopy.ofEq (by simp)))
      homotopyInvHomId := (Homotopy.ofEq (by simp)).trans
        ((tensor (a := g ≫ f) (b := 𝟙 Y) (by
          simp only [κ, Functor.map_comp, hg, IsIso.inv_hom_id,
            CategoryTheory.Functor.map_id])).trans
            (Homotopy.ofEq (by simp))) }
  exact e.quasiIso_hom

theorem isQuasiEquivalence_map {C : DGCat k} (F : DGFrame k C) {m n : SimplexCategory}
    (a : m ⟶ n) : EnrichedFunctor.IsQuasiEquivalence (F.diagram.map a) := by
  have h : F.diagram.map a ≫ F.augmentation.app n = F.augmentation.app m := by
    rw [F.augmentation.naturality]
    exact Category.comp_id _
  have hm := F.augmentation_weak m
  have hn := F.augmentation_weak n
  rw [← h] at hm
  change EnrichedFunctor.IsQuasiEquivalence _ at hm hn
  rw [EnrichedFunctor.isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj] at hm hn ⊢
  have := EnrichedFunctor.IsQuasiFullyFaithful.full_mapDGHomotopyCategory hn.1
  have := EnrichedFunctor.IsQuasiFullyFaithful.faithful_mapDGHomotopyCategory hn.1
  refine ⟨?_, ⟨fun y => ?_⟩⟩
  · rw [EnrichedFunctor.isQuasiFullyFaithful_iff_isIso_homologyMap]
    intro x y i
    have h₁ : QuasiIso ((F.diagram.map a).map x y ≫ (F.augmentation.app n).map _ _) :=
      EnrichedFunctor.IsQuasiFullyFaithful.quasiIso_map hm.1 x y
    have := EnrichedFunctor.IsQuasiFullyFaithful.quasiIso_map hn.1 ((F.diagram.map a).obj x)
      ((F.diagram.map a).obj y)
    have := quasiIso_of_comp_right ((F.diagram.map a).map x y) ((F.augmentation.app n).map
      ((F.diagram.map a).obj x) ((F.diagram.map a).obj y))
    infer_instance
  · obtain ⟨x, ⟨e⟩⟩ := hm.2.mem_essImage
      ((F.augmentation.app n).mapDGHomotopyCategory.obj y)
    exact ⟨DGHomotopyCategory.of k (DGHomotopyCategory.underlying k x),
      ⟨(F.augmentation.app n).mapDGHomotopyCategory.preimageIso e⟩⟩

/-- Restriction preserves quasi-isomorphisms at an object. -/
theorem quasiIso_restriction {A B : DGCat k} (f : A ⟶ B) (R : RestrictionModel f)
    {M N : RightModule k B} (a : DGHom k 0 M N) (ha : dgDifferential k 0 a = 0)
    (ha' : dgDifferential k 0 (R.functor.dgMap 0 a) = 0) (x : Aᵒᵖ)
    (h : QuasiIso (moduleComponent (ofCycle a ha) (op (f.obj x.unop)))) :
    QuasiIso (moduleComponent (ofCycle (R.functor.dgMap 0 a) ha') x) := by
  obtain ⟨⟨obj, map, map_id, map_comp⟩, hobj, hR⟩ := R
  obtain rfl : obj = restrictModule f := funext hobj
  have e : moduleComponent (ofCycle _ ha') x =
      moduleComponent (ofCycle a ha) (op (f.obj x.unop)) := by
    ext1 i
    rw [moduleComponent_f_eq, moduleComponent_f_eq, moduleCycle_ofCycle, moduleCycle_ofCycle,
      eq_of_heq (hR _ _ 0 a x)]
  rw [e]
  exact h

open MathlibExt.AlgebraicGeometry.DGFrameAllSimplexUnits
open MathlibExt.CategoryTheory.DGFibrations (isCofibrant_diagram_obj)

variable {T : DGCat k} (F : DGFrame k (oppositeCategory T))
  {N : ShuffleAlgebraFunctor k} (A : SAlg k) (n : SimplexCategory)
  (B : SimplexEnvelopeRetraction F (N := N) A n)
  (R : RestrictionModel B.retraction.functor) (E : ExtensionModel B.retraction.functor R)
  (S : ∀ i, RestrictionModel (B.endpoint i).functor)
  (I : ∀ i, RestrictionCompositeIdentity (B.endpoint i).functor
    B.retraction.functor (B.commutes i) (S i) R)
  (M : DGDerivedModules k (frameEnvelope F (N := N) A n))

/-- The retraction of frame envelopes is a quasi-isomorphism on every Hom complex. -/
private theorem quasiIso_retraction_map (x y : frameEnvelope F (N := N) A n) :
    QuasiIso (B.retraction.functor.map x y) := by
  have := isIso_quotient_map_of_retraction
    (isQuasiEquivalence_map F (SimplexCategory.const ⦋0⦌ n 0)) (isCofibrant_diagram_obj F n)
    (simplexRetraction F n) (simplexEndpoint_retraction F n 0) y.1.unop x.1.unop
  have h := B.retraction.map_eq x y
  have : QuasiIso (B.retraction.functor.map x y ≫ eqToHom (by
      rw [B.retraction.object_eq x, B.retraction.object_eq y])) := by
    rw [h]
    exact quasiIso_tensorHom_id ((simplexRetraction F n).map y.1.unop x.1.unop) _
  exact (quasiIso_iff_comp_right _ _).1 this

/-- For a cofibrant module over a simplex envelope of a DG frame, the induction unit
along the common degeneracy, restricted at any vertex and identified by `I`, is a
quasi-isomorphism at every object. The ground ring need only be commutative. -/
public theorem quasiIso_simplexInductionUnit (i : Fin (n.len + 1))
    (x : (frameEnvelope F (N := N) A ⦋0⦌)ᵒᵖ) :
    QuasiIso (moduleComponent (simplexInductionUnit F A n B R E S I M i) x) := by
  rw [simplexInductionUnit, moduleComponent_comp]
  have h := quasiIso_restriction (B.endpoint i).functor (S i) (E.unit M) (E.unit_closed M)
    (by rw [← (S i).functor.dgMap_dgDifferential, E.unit_closed, map_zero]) x
    (quasiIso_moduleComponent_unit E M _ (quasiIso_retraction_map F A n B _))
  have : IsIso (moduleComponent ((I i).iso (E.functor.obj M).obj).hom x) := by
    rw [(I i).component_eq]
    infer_instance
  exact quasiIso_comp _ _ (hφ := h) (hφ' := quasiIso_of_isIso _)

end MathlibExt.AlgebraicGeometry.DGFrameEndpointUnits

namespace WantedExt.AlgebraicGeometry.DGFrameCoefficientUnitsWanted

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DGFrameCoefficientUnits
open MathlibExt.AlgebraicGeometry.DGFrameEndpointUnits
open MathlibExt.CategoryTheory.DGPathCategory
open MathlibExt.CategoryTheory.DGModuleAcyclicHom
open MathlibExt.CategoryTheory.DGInductionUnitQuasiIso
open scoped Simplicial

universe u

variable {k : Type u} [CommRing k] {T : DGCat k} (F : DGFrame k (oppositeCategory T))
  {N : ShuffleAlgebraFunctor k} (A : SAlg k)
  (B : FrameEnvelopeRetraction F (N := N) A)
  (R : RestrictionModel B.retraction.functor) (E : ExtensionModel B.retraction.functor R)
  (S : ∀ i : Fin 2, RestrictionModel (B.endpoint i).functor)
  (I : ∀ i : Fin 2, RestrictionCompositeIdentity (B.endpoint i).functor
    B.retraction.functor (B.commutes i) (S i) R)
  (M : DGDerivedModules k (frameEnvelope F (N := N) A ⦋1⦌))

/-- Each actual endpoint map restricts the same induction unit, and is an objectwise weak module comparison. -/
public theorem native_endpoint_induction_unit_quasi_isomorphism (i : Fin 2)
    (x : (frameEnvelope F (N := N) A ⦋0⦌)ᵒᵖ) :
  QuasiIso (moduleComponent (endpointInductionUnit F A B R E S I M i) x) :=
  quasiIso_simplexInductionUnit F A ⦋1⦌ ⟨B.endpoint, B.retraction, B.commutes⟩ R E S I M i x

end WantedExt.AlgebraicGeometry.DGFrameCoefficientUnitsWanted
