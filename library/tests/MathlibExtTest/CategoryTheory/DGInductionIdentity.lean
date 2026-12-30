/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGInductionIdentity

/-! The mate condition determines the comparison maps. With the identity as restriction and as
induction, the comparison is the identity of every cofibrant module. -/

namespace MathlibExtTest.CategoryTheory.DGInductionIdentity

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.DGInductionCoherenceModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

universe u

variable {k : Type u} [Field k] (A : DGCat k)

-- Any comparison maps with the prescribed mates are the constructed ones.
example (T : EnvelopingMap (𝟙 A)) (R : RestrictionModel T.functor) (L : ExtensionModel T.functor R)
    (I : RestrictionIdentityModel A T R) (J : InductionIdentityModel L I)
    (M : DGDerivedModules k (enveloping A A)) :
    J.map M = (dg_induction_identity k A T R L I).map M := by
  apply (DGFunctor.homEquivDGCycles k _ _).injective
  apply Subtype.ext
  apply (ConcreteCategory.bijective_of_isIso ((L.homIso M M.obj).hom.f 0)).1
  exact (J.mate_eq M).trans ((dg_induction_identity k A T R L I).mate_eq M).symm

/-- The identity as an enveloping map of the identity. -/
noncomputable def idEnveloping : EnvelopingMap (𝟙 A) where
  functor := 𝟙 (enveloping A A)
  object_eq _ := rfl
  map_eq x y := by
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ⊗ₘ 𝟙 _
    simp only [tensorHom_id, id_whiskerRight, Category.comp_id]

/-- The identity as a restriction along the identity. -/
noncomputable def idRestriction : RestrictionModel (idEnveloping A).functor where
  functor := EnrichedFunctor.id (Cochains k) _
  object_eq _ := rfl
  component_eq _ _ n a z :=
    heq_of_eq (congrArg (DGFunctor.dgApp k n z) (EnrichedFunctor.id_dgMap a))

/-- The identity as an induction along the identity. -/
noncomputable def idExtension : ExtensionModel (idEnveloping A).functor (idRestriction A) where
  functor := EnrichedFunctor.id (Cochains k) _
  unit M := dgId k M.obj
  unit_closed M := dgDifferential_dgId k M.obj
  homIso _ _ := Iso.refl _
  hom_formula M N n a :=
    ((congrArg (fun c : DGHom k n M.obj N ↦ dgComp k (dgId k M.obj) c (zero_add n))
      (EnrichedFunctor.id_dgMap a)).trans (dgId_dgComp k a)).symm
  target_naturality _ N P _ q _ a b h :=
    (congrArg (fun c : DGHom k q N P ↦ dgComp k a c h) (EnrichedFunctor.id_dgMap b)).symm
  source_naturality M N _ p _ _ a b h :=
    congrArg (fun c : DGHom k p M.obj N.obj ↦ dgComp k c b h) (EnrichedFunctor.id_dgMap a)

/-- The identity as an identification of the identity restriction with the identity. -/
noncomputable def idRestrictionIdentity :
    RestrictionIdentityModel A (idEnveloping A) (idRestriction A) where
  iso N := Iso.refl N
  value_eq N x y := (moduleEvaluationFunctor (moduleIndex A A x y)).map_id N

-- These identity data exist for every `A`, and their comparison is the identity.
example (M : DGDerivedModules k (enveloping A A)) :
    (dg_induction_identity k A (idEnveloping A) (idRestriction A) (idExtension A)
      (idRestrictionIdentity A)).map M = 𝟙 M.obj := by
  apply (DGFunctor.homEquivDGCycles k _ _).injective
  exact Subtype.ext ((dg_induction_identity k A _ _ (idExtension A)
    (idRestrictionIdentity A)).mate_eq M)

end MathlibExtTest.CategoryTheory.DGInductionIdentity
