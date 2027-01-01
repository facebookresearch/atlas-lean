/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGInductionCoherenceModels

/-!
# Induction of right DG modules along the identity

Let `A` be a DG category over a field, `R` a restriction along an enveloping map of the identity
of `A`, and `L` an induction with its enriched adjunction to `R`. Given isomorphisms `R N ≅ N`
that are the canonical identifications on module values, the maps `L M ⟶ M` adjoint to their
inverses, for cofibrant right modules `M` over the enveloping category of `A`, are homotopy
equivalences and are natural for morphisms of every degree.

Source: the definitions are those of `MathlibExt.CategoryTheory.DGInductionCoherenceModels`; the
construction is derived here.
-/

open CategoryTheory Opposite
open CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.DGInductionCoherenceModels

universe u

section

variable {k : Type u} [CommRing k] {C : DGCat k}

private theorem moduleCycle_comp {M N P : RightModule k C} (f : M ⟶ N) (g : N ⟶ P) :
    moduleCycle (f ≫ g) = dgComp k (moduleCycle f) (moduleCycle g) (add_zero 0) :=
  (DGFunctor.homEquivDGCycles_comp k f g).trans (dgCompZero_def k _ _)

private theorem moduleCycle_id (M : RightModule k C) : moduleCycle (𝟙 M) = dgId k M :=
  DGFunctor.homEquivDGCycles_id k

private theorem moduleCycle_symm {M N : RightModule k C} (z : dgCycles k M N) :
    moduleCycle ((DGFunctor.homEquivDGCycles k M N).symm z) = z :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ z)

private theorem dgApp_moduleCycle {M N : RightModule k C} (f : M ⟶ N) (z : Cᵒᵖ) :
    DGFunctor.dgApp k 0 z (moduleCycle f) = Cochain.ofHom (moduleComponent f z) :=
  (DGFunctor.dgApp_homEquivDGCycles_apply k f z).trans <| (f.dgApp_eq_dgClosedHom z).symm.trans <|
    Cochain.ext₀ _ _ fun p ↦ (Cochain.ofHom_v (moduleComponent f z) p).symm

/-- Composing with an isomorphism and then with its inverse gives back the first morphism. -/
private theorem dgComp_hom_inv {M N P : RightModule k C} (e : N ≅ P) {n : ℤ} (a : DGHom k n M N) :
    dgComp k (dgComp k a (moduleCycle e.hom) (add_zero n)) (moduleCycle e.inv) (add_zero n) =
      a := by
  rw [dgComp_assoc k _ _ _ (add_zero n) (add_zero 0) (by omega), ← moduleCycle_comp, e.hom_inv_id,
    moduleCycle_id, dgComp_dgId]

/-- Homogeneous cochains that agree up to equalities of their source and target complexes
commute with the transports along these equalities. -/
private theorem dgComp_eqToHom_of_heq {K L K' L' : Cochains k} (hK : K' = K) (hL : L' = L)
    {n : ℤ} {a : DGHom k n K' L'} {b : DGHom k n K L} (h : HEq a b) :
    dgComp k a (Cochain.ofHom (eqToHom hL) : DGHom k 0 L' L) (add_zero n) =
      dgComp k (Cochain.ofHom (eqToHom hK) : DGHom k 0 K' K) b (zero_add n) := by
  subst hK hL
  obtain rfl := eq_of_heq h
  rw [eqToHom_refl, eqToHom_refl, ← dgId_linearHomComplex, ← dgId_linearHomComplex, dgComp_dgId,
    dgId_dgComp]

variable {f : C ⟶ C} {R : RestrictionModel f} {i : ∀ N : RightModule k C, R.functor.obj N ≅ N}

/-- If `f` fixes every object and the components of the isomorphisms `R N ≅ N` are transports along
equalities, then these isomorphisms are natural for morphisms of every degree. -/
private theorem restriction_naturality (hf : ∀ x : C, f.obj x = x)
    (hi : ∀ N z h, moduleComponent (i N).hom z = eqToHom h)
    {M N : RightModule k C} {n : ℤ} (a : DGHom k n M N) :
    dgComp k (R.functor.dgMap n a) (moduleCycle (i N).hom) (add_zero n) =
      dgComp k (moduleCycle (i M).hom) a (zero_add n) := by
  refine DGFunctor.dgHom_ext k fun z ↦ ?_
  have h (N : RightModule k C) :
      (R.functor.obj N).toEnrichedFunctor.obj z = N.toEnrichedFunctor.obj z := by
    rw [R.object_eq, restrictModule_value, hf]
  rw [DGFunctor.dgApp_dgComp, DGFunctor.dgApp_dgComp, dgApp_moduleCycle, dgApp_moduleCycle,
    hi M z (h M), hi N z (h N)]
  exact dgComp_eqToHom_of_heq (h M) (h N) ((R.component_eq M N n a z).trans
    (congr_arg_heq (fun x ↦ DGFunctor.dgApp k n (op x) a) (hf z.unop)))

variable (L : ExtensionModel f R)

/-- The map `M ⟶ L M` given by the adjunction unit followed by the identification of the
restriction with the identity. -/
private noncomputable def unitMap (i : ∀ N : RightModule k C, R.functor.obj N ≅ N)
    (M : DGDerivedModules k C) : M.obj ⟶ (L.functor.obj M).obj :=
  (DGFunctor.homEquivDGCycles k _ _).symm ⟨L.unit M, (mem_dgCycles k).mpr (L.unit_closed M)⟩ ≫
    (i (L.functor.obj M).obj).hom

/-- The map `L M ⟶ M` adjoint to the inverse of the identification of the restriction with the
identity. -/
private noncomputable def counitMap (i : ∀ N : RightModule k C, R.functor.obj N ≅ N)
    (M : DGDerivedModules k C) : (L.functor.obj M).obj ⟶ M.obj :=
  (DGFunctor.homEquivDGCycles k _ _).symm ⟨_, map_mem_dgCycles k (L.homIso M M.obj).inv
    (DGFunctor.homEquivDGCycles k _ _ (i M.obj).inv).property⟩

private theorem homIso_counitMap (M : DGDerivedModules k C) :
    (L.homIso M M.obj).hom.f 0 (moduleCycle (counitMap L i M)) = moduleCycle (i M.obj).inv := by
  rw [counitMap, moduleCycle_symm]
  exact Iso.inv_hom_id_apply (HomologicalComplex.Hom.isoApp (L.homIso M M.obj) 0) _

variable (hR : ∀ {M N : RightModule k C} {n : ℤ} (a : DGHom k n M N),
  dgComp k (R.functor.dgMap n a) (moduleCycle (i N).hom) (add_zero n) =
    dgComp k (moduleCycle (i M).hom) a (zero_add n))

include hR

/-- The adjunct of `a`, followed by the identification of the restriction with the identity, is
`unitMap` followed by `a`. -/
private theorem homIso_comp_hom (M : DGDerivedModules k C) {N : RightModule k C} {n : ℤ}
    (a : DGHom k n (L.functor.obj M).obj N) :
    dgComp k ((L.homIso M N).hom.f n a) (moduleCycle (i N).hom) (add_zero n) =
      dgComp k (moduleCycle (unitMap L i M)) a (zero_add n) := by
  rw [unitMap, moduleCycle_comp, moduleCycle_symm, L.hom_formula,
    dgComp_assoc k _ _ _ (zero_add n) (add_zero n) (by omega), hR,
    dgComp_assoc k _ _ _ (add_zero 0) (zero_add n) (by omega)]

/-- A morphism out of `L M` is determined by its composite with `unitMap`. -/
private theorem unitMap_cancel (M : DGDerivedModules k C) {N : RightModule k C} {n : ℤ}
    {a b : DGHom k n (L.functor.obj M).obj N}
    (h : dgComp k (moduleCycle (unitMap L i M)) a (zero_add n) =
      dgComp k (moduleCycle (unitMap L i M)) b (zero_add n)) : a = b := by
  rw [← homIso_comp_hom L hR, ← homIso_comp_hom L hR] at h
  apply (ConcreteCategory.bijective_of_isIso ((L.homIso M N).hom.f n)).1
  rw [← dgComp_hom_inv (i N) ((L.homIso M N).hom.f n a), h, dgComp_hom_inv]

private theorem unitMap_counitMap (M : DGDerivedModules k C) :
    dgComp k (moduleCycle (unitMap L i M)) (moduleCycle (counitMap L i M)) (add_zero 0) =
      dgId k M.obj := by
  rw [← homIso_comp_hom L hR, homIso_counitMap, ← moduleCycle_comp, Iso.inv_hom_id, moduleCycle_id]

private theorem counitMap_unitMap (M : DGDerivedModules k C) :
    dgComp k (moduleCycle (counitMap L i M)) (moduleCycle (unitMap L i M)) (add_zero 0) =
      dgId k (L.functor.obj M).obj := by
  apply unitMap_cancel L hR M
  rw [← dgComp_assoc k _ _ _ (add_zero 0) (add_zero 0) (by omega), unitMap_counitMap L hR,
    dgId_dgComp, dgComp_dgId]

/-- The maps `counitMap` are natural for morphisms of every degree. -/
private theorem counitMap_naturality (M N : DGDerivedModules k C) (n : ℤ) (a : DGHom k n M N) :
    dgComp k (L.functor.dgMap n a) (moduleCycle (counitMap L i N)) (add_zero n) =
      dgComp k (moduleCycle (counitMap L i M)) a (zero_add n) := by
  rw [DGFullSubcategory.dgComp_eq]
  apply unitMap_cancel L hR M
  rw [← homIso_comp_hom L hR, L.source_naturality, homIso_counitMap]
  refine (dgComp_hom_inv (i N.obj).symm a).trans ?_
  rw [← dgComp_assoc k _ _ _ (add_zero 0) (zero_add n) (by omega), unitMap_counitMap L hR,
    dgId_dgComp]

/-- Each map `counitMap` is a homotopy equivalence. -/
private noncomputable def counitEquivalence (M : DGDerivedModules k C) :
    ModuleHomotopyEquivalence (counitMap L i M) where
  inverse := unitMap L i M
  left := 0
  right := 0
  left_eq := by rw [map_zero, moduleCycle_comp, counitMap_unitMap L hR, sub_self]
  right_eq := by rw [map_zero, moduleCycle_comp, unitMap_counitMap L hR, sub_self]

end

/-- Isomorphisms `R N ≅ N` that are the canonical identifications on module values are natural for
morphisms of every degree. -/
private theorem restrictionIdentity_naturality {k : Type u} [Field k] {A : DGCat k}
    {T : EnvelopingMap (𝟙 A)} {R : RestrictionModel T.functor} (I : RestrictionIdentityModel A T R)
    {M N : RightModule k (enveloping A A)} {n : ℤ} (a : DGHom k n M N) :
    dgComp k (R.functor.dgMap n a) (moduleCycle (I.iso N).hom) (add_zero n) =
      dgComp k (moduleCycle (I.iso M).hom) a (zero_add n) :=
  restriction_naturality T.object_eq (fun N z _ ↦ I.value_eq N z.unop.1.unop (op z.unop.2)) a

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

/-- The actual induction identity is its fixed enriched-adjunction mate. -/
@[nolint defsWithUnderscore]
public noncomputable def dg_induction_identity (k : Type u) [Field k] (A : DGCat k)
    (T : EnvelopingMap (𝟙 A)) (R : RestrictionModel T.functor) (L : ExtensionModel T.functor R)
    (I : RestrictionIdentityModel A T R) : InductionIdentityModel L I where
  map := counitMap L I.iso
  mate_eq := homIso_counitMap L
  equivalence := counitEquivalence L (restrictionIdentity_naturality I)
  naturality := counitMap_naturality L (restrictionIdentity_naturality I)

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
