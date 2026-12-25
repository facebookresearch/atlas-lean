/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels

/-!
# Étale realization of the homotopy category of coefficient modules

A primitive for the difference of two module maps gives an ordinary linear
homotopy through the prescribed homogeneous realization. After termwise étale
realization the derived quotient identifies the two maps.
-/

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.DGSource DGHomotopyCategory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedGlobalSectionBaseChange
open CochainComplex.HomComplex

universe u

noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels.OrdinaryModuleSource

variable {k : Type u} [CommRing k]

set_option backward.isDefEq.respectTransparency false

/-- Use `DGFunctor.homEquivDGCycles` to read closed arrows as module maps. -/
private def closedModules (B : DGCat k) :
    ForgetEnrichment (Cochains k) (RightModule k B) ⥤ RightModule k B where
  obj M := ForgetEnrichment.to (Cochains k) M
  map f := (DGFunctor.homEquivDGCycles k _ _).symm (dgClosedHomEquiv k _ _ f)
  map_id M := by
    apply (DGFunctor.homEquivDGCycles k _ _).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, dgClosedHomEquiv_apply_coe, dgClosedHom_id,
      DGFunctor.homEquivDGCycles_id]
  map_comp f g := by
    apply (DGFunctor.homEquivDGCycles k _ _).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, dgClosedHomEquiv_apply_coe, dgClosedHom_comp,
      DGFunctor.homEquivDGCycles_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      dgClosedHomEquiv_apply_coe, dgClosedHomEquiv_apply_coe]

variable {N : ShuffleAlgebraFunctor k} {A : CommAlgCat.{u} k}
  {C : OrdinaryCoefficientSource N A} (V : OrdinaryModuleSource C)
  {M M' : RightModule k (coefficientCategory N (ordinaryAlgebras.obj A))}

private lemma boundaryHomotopy (f g : M ⟶ M') (b : DGHom k (-1) M M')
    (hb : dgDifferential k (-1) b =
      (DGFunctor.homEquivDGCycles k M M' f).val - (DGFunctor.homEquivDGCycles k M M' g).val) :
    Nonempty (Homotopy (V.functor.map f) (V.functor.map g)) := by
  let U := ModuleCat.restrictScalars (algebraMap k A)
  let x : (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ := op PUnit.unit
  let z := V.homogeneousMap M M' (-1) b
  let w : Cochain (M.toEnrichedFunctor.obj x) (M'.toEnrichedFunctor.obj x) (-1) :=
    DGFunctor.dgApp k (-1) x b
  -- At the unique coefficient object the DG differential is the cochain differential.
  have hw : δ (-1) 0 w = Cochain.ofHom ((moduleEvaluationFunctor x).map f) -
      Cochain.ofHom ((moduleEvaluationFunctor x).map g) := by
    have h := (DGFunctor.dgApp_dgDifferential k b x).symm
    rw [hb, map_sub, dgDifferential_linearHomComplex] at h
    change δ (-1) 0 w = DGFunctor.dgApp k 0 x (DGFunctor.homEquivDGCycles k M M' f).val -
      DGFunctor.dgApp k 0 x (DGFunctor.homEquivDGCycles k M M' g).val at h
    rw [DGFunctor.dgApp_homEquivDGCycles_apply, DGFunctor.dgApp_homEquivDGCycles_apply] at h
    simpa only [moduleEvaluationFunctor, moduleComponent, Cocycle.cochain_ofHom_homOf_eq_coe,
      Cocycle.mk, DGNatTrans.dgApp_eq_dgClosedHom] using! h
  -- The prescribed A-linear cochain becomes that same primitive after restriction.
  have hz : (z.map U).comp (Cochain.ofHom (V.underlyingIso.hom.app M')) (add_zero _) =
      (Cochain.ofHom (V.underlyingIso.hom.app M)).comp w (zero_add _) := by
    apply Cochain.ext
    intro p q hpq
    rw [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
      Cochain.ofHom_v, Cochain.ofHom_v, Cochain.map_v]
    ext a
    have h := V.homogeneousMap_eq M M' (-1) p q hpq b a
    rw [cochainEval_apply] at h
    exact h
  -- Differentiate the square and cancel the underlying isomorphism degree by degree.
  have hd := congrArg (δ (-1) 0) hz
  rw [δ_comp_ofHom, δ_ofHom_comp, hw, Cochain.comp_sub, ← Cochain.ofHom_comp,
    ← Cochain.ofHom_comp, ← V.underlyingIso.hom.naturality,
    ← V.underlyingIso.hom.naturality, Cochain.ofHom_comp, Cochain.ofHom_comp,
    ← Cochain.sub_comp, δ_map] at hd
  refine ⟨(Cochain.equivHomotopy _ _).symm ⟨z, ?_⟩⟩
  rw [← sub_eq_iff_eq_add]
  symm
  apply Cochain.ext
  intro p q hpq
  obtain rfl : p = q := by omega
  apply U.map_injective
  apply (cancel_mono ((V.underlyingIso.hom.app M').f p)).mp
  have h := congrArg (fun c => Cochain.v c p p (add_zero p)) hd
  simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.map_v, Cochain.sub_v,
    Functor.comp_map, Functor.mapHomologicalComplex_map_f] at h
  rw [Cochain.sub_v, Functor.map_sub, Cochain.ofHom_v, Cochain.ofHom_v]
  exact h

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X}
  (J : AffineEtaleModuleSource O (ordinaryRing A))

attribute [local instance] HasDerivedCategory.standard

/-- For the ordinary module source `V` over `A` and affine étale realization `J`,
`DGHomotopyCategory.lift` descends the termwise realization followed by the derived
quotient to H⁰ of the right DG modules over the constant coefficients. -/
public def etaleRealization :
    DGHomotopyCategory k (RightModule k (coefficientCategory N (ordinaryAlgebras.obj A))) ⥤
      EtaleDerived O (Spec (ordinaryRing A)) :=
  DGHomotopyCategory.lift k (closedModules _ ⋙ V.functor ⋙
    J.functor.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) (by
      intro X Y f g h
      obtain ⟨b, hb⟩ := (mem_dgBoundaries k).mp ((dgClosedToHomotopy_map_eq_iff k f g).mp h)
      have hfg := V.boundaryHomotopy ((closedModules _).map f) ((closedModules _).map g) b
        (by simp only [closedModules, Equiv.apply_symm_apply, dgClosedHomEquiv_apply_coe, hb])
      exact DerivedCategory.Q_map_eq_of_homotopy _ (J.functor.mapHomotopy hfg.some))

/-- For each right DG module `M` over the constant coefficients of `A`,
`DGHomotopyCategory.lift_obj_of` identifies its image with the associated derived
étale object of its ordinary complex under `V` and `J`. -/
public theorem etaleRealization_obj (M : RightModule k
    (coefficientCategory N (ordinaryAlgebras.obj A))) :
    (V.etaleRealization J).obj (of k M) = associatedEtaleDerived J (V.functor.obj M) := by
  unfold etaleRealization
  exact lift_obj_of k _ _ M

/-- For any closed degree-zero map of right DG modules over the constant coefficients
of `A`, the image of its H⁰ class under the realization from `V` and `J` is the derived
image of the actual module map, by `DGHomotopyCategory.lift_map_dgClosedToHomotopy_map`. -/
public theorem etaleRealization_map (a : DGHom k 0 M M') (ha : dgDifferential k 0 a = 0) :
    HEq ((V.etaleRealization J).map (homOf k a ((mem_dgCycles k).mpr ha)))
      (DerivedCategory.Q.map ((J.functor.mapHomologicalComplex (.up ℤ)).map
        (V.functor.map (closedModuleMap a ha)))) := by
  rw [← conj_eqToHom_iff_heq _ _ (V.etaleRealization_obj J M) (V.etaleRealization_obj J M')]
  rw [← dgClosedToHomotopy_map_dgClosedHomOf]
  unfold etaleRealization
  rw [lift_map_dgClosedToHomotopy_map]
  have h : (closedModules _).map (dgClosedHomOf k a ((mem_dgCycles k).mpr ha)) =
      closedModuleMap a ha := by
    apply congrArg (DGFunctor.homEquivDGCycles k M M').symm
    exact Subtype.ext ((dgClosedHomEquiv_apply_coe k _).trans (dgClosedHom_dgClosedHomOf k _ _))
  simp only [Functor.comp_map, h]

end MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels.OrdinaryModuleSource
