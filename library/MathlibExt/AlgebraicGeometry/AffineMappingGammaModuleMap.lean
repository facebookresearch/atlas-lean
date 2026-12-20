/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedSourceMappingCoefficientMaps

/-!
# The affine evaluation mate as a coefficient-module morphism

The closed affine evaluation mate determines a transformation out of a representable by DG
Yoneda. Restricting this transformation along the coefficient functor keeps the action in every
degree. At the coefficient unit, source naturality of the projection adjunction gives the
specified global-sections map. This construction does not require compactness.
-/

open CategoryTheory Opposite CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedPrestackEvaluation
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedSquareZeroFamilies
open MathlibExt.AlgebraicGeometry.DerivedCompactOrientations
open MathlibExt.AlgebraicGeometry.DerivedSourcedOrientations
open MathlibExt.AlgebraicGeometry.DerivedSourceMappingTangents
open MathlibExt.AlgebraicGeometry.DerivedSourceMappingCoefficientMaps
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams

set_option backward.isDefEq.respectTransparency false

universe u

namespace WantedExt.AlgebraicGeometry.DerivedSourceMappingWanted

section Yoneda

variable {K : Type u} [CommRing K] {A D T : DGCat K}

private noncomputable abbrev restrictedRep (I : A ⟶ D) (Y : D) : RightModule K A :=
  ⟨(EnrichedFunctor.op (V := Cochains K) I).comp (Cochains K) (dgRepresentable K Y)⟩

/-- Restrict the Yoneda transformation of `b : P Y ⟶ Z` along `I`. -/
private noncomputable def restrictedMate (I : A ⟶ D) (P : D ⟶ T) (J : A ⟶ T)
    (h : I.comp (Cochains K) P = J) {Y : D} {Z : T} (b : dgCycles K (P.obj Y) Z) :
    restrictedRep I Y ⟶ restrictedRep J Z := by
  subst J
  let Iop := EnrichedFunctor.op (V := Cochains K) I
  let F := (EnrichedFunctor.op (V := Cochains K) P).comp (Cochains K) (dgRepresentable K Z)
  let α := (dgYonedaEquiv Y F).symm ⟨b.val, (mem_dgCycles K).1 b.property⟩
  exact DGNatTrans.ofDGApp (fun x ↦ α.dgApp (Iop.obj x))
    (fun x ↦ α.dgApp_mem_dgCycles (Iop.obj x))
    (fun n g ↦ by
      simpa only [restrictedRep, F, Iop, EnrichedFunctor.op_comp, EnrichedFunctor.comp_dgMap]
        using! α.dgComp_dgMap_dgApp (Iop.dgMap n g))

/-- At the distinguished object, Yoneda applies `P` and then composes with `b`.
The three transports allow independently named units on both sides. -/
private theorem restrictedMate_at_unit (I : A ⟶ D) (P : D ⟶ T) (J : A ⟶ T)
    (h : I.comp (Cochains K) P = J) {Y : D} {Z : T} (b : dgCycles K (P.obj Y) Z)
    (o : A) (s : D) (t : T) (hs : I.obj o = s) (hp : P.obj s = t) (ht : J.obj o = t)
    (φ : ∀ x : D, dgHomComplex K x Y ⟶ dgHomComplex K (P.obj x) Z)
    (hφ : ∀ (x : D) (n : ℤ) (g : DGHom K n x Y),
      ((φ x).f n).hom g = dgComp K (P.dgMap n g) b.val (add_zero n)) :
    moduleComponent (restrictedMate I P J h b) (op o) =
      eqToHom (congrArg (fun x ↦ dgHomComplex K x Y) hs) ≫ φ s ≫
      eqToHom (congrArg (fun x ↦ dgHomComplex K x Z) hp) ≫
      eqToHom (congrArg (fun x ↦ dgHomComplex K x Z) ht.symm) := by
  subst J s t
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  ext n g
  change (((restrictedMate I P _ rfl b).dgApp (op o) : Cochain _ _ 0).v n n _).hom g = _
  let F := (EnrichedFunctor.op (V := Cochains K) P).comp (Cochains K) (dgRepresentable K Z)
  let c : LinearMap.ker ((F.obj (op Y)).d 0 1).hom := ⟨b.val, (mem_dgCycles K).1 b.property⟩
  let α := (dgYonedaEquiv Y F).symm c
  have hres : (restrictedMate I P _ rfl b).dgApp (op o) = α.dgApp (op (I.obj o)) := by
    unfold restrictedMate
    let Iop := EnrichedFunctor.op (V := Cochains K) I
    refine DGNatTrans.dgApp_ofDGApp (F := (restrictedRep I Y).toEnrichedFunctor)
      (G := (restrictedRep (I.comp (Cochains K) P) Z).toEnrichedFunctor)
      (fun x ↦ α.dgApp (Iop.obj x)) (fun x ↦ α.dgApp_mem_dgCycles (Iop.obj x)) ?_ (op o)
    intro x y i m
    simpa only [restrictedRep, F, Iop, EnrichedFunctor.op_comp, EnrichedFunctor.comp_dgMap]
      using! α.dgComp_dgMap_dgApp (Iop.dgMap i m)
  rw [hres]
  refine (dgApp_dgYonedaEquiv_symm_v Y F c (Y := I.obj o) g).trans ?_
  refine Eq.trans ?_ (hφ _ n g).symm
  change ((F.dgMap n (X := op Y) (Y := op (I.obj o)) g : Cochain _ _ n).v 0 n _).hom b.val = _
  have hj : F.dgMap n (X := op Y) (Y := op (I.obj o)) g =
      dgPrecomp K Z n (P.dgMap n g) := by
    dsimp only [F]
    erw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.op_dgMap]
    exact dgRepresentable_dgMap K Z (P.dgMap n g)
  exact (congrArg (fun z : Cochain (dgHomComplex K (P.obj Y) Z)
    (dgHomComplex K (P.obj (I.obj o)) Z) n ↦ (z.v 0 n (zero_add n)).hom b.val) hj).trans
    (dgPrecomp_v K Z (P.dgMap n g) 0 n (zero_add n) b.val)

end Yoneda

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k]
    {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q}
    {NC : NegativeCyclicDiagram D.functor (2 : ℤ)} {N : ShuffleAlgebraFunctor k}
    {S : AffineScalarSystem N} {M : AffineModuleFibration N S} {U : RegularUnitSystem M}
    {R : RawModuleRealization M} {L : CochainLiftModel k} {V : NerveLiftModel L}

-- The affine square and adjunction determine the map; retain compactness for the stated API.
/-- Lift the already computed projection/counit mate to its actual native A-linear module map. -/
public noncomputable def native_affine_mapping_gamma_module_map
    {X F : Prestack k} {RF : FibrantReplacement F} (E : EvaluationModel Q X F RF)
    (B : MappingTangentSources (U := U) (R := R) (L := L) (D := D) (NC := NC) E)
    (BX : SourcedScalarFamily M U R Q L V X) (_compact : IsSourcedOCompact BX.family)
    (A : SAlg k) (f : affineMapping k Q A ⟶ mappingPrestackFunctor k Q X F RF)
    (C : AffineMappingGammaSources E B BX.family.model A f) :
    AffineGammaModuleMap E B BX.family.model A f C := by
  let Y := C.point.functor.obj (evaluationGamma E B)
  let Z := C.evaluation.functor.obj B.target.tangent.object
  have hc : globalEvaluationCounit E B ∈ dgCycles (LargeScalar k) _ _ :=
    map_mem_dgCycles _ _ ((mem_dgCycles _).2 (dgDifferential_dgId _ _))
  let b : dgCycles (LargeScalar k) (C.projection.functor.obj Y) Z :=
    ⟨affineEvaluationMate E B BX.family.model A f C, by
      simpa only [affineEvaluationMate, dgCompZero_def, Y, Z] using!
        dgCompZero_mem_dgCycles _ (dgCompZero_mem_dgCycles _ (C.square.dgApp_mem_dgCycles _)
          (C.inclusion.functor.dgMap_mem_dgCycles hc)) (C.evaluationSquare.dgApp_mem_dgCycles _)⟩
  let v := affineGammaComparison E B BX.family.model A f C
  have hv : v ∈ dgCycles (LargeScalar k) _ _ := map_mem_dgCycles _ _ b.property
  let a := dgClosedHomOf (LargeScalar k) v hv
  refine ⟨(mem_dgCycles _).1 hv, restrictedMate _ _ _ C.projectionScalar b, ?_⟩
  let φ := fun x : C.spec.model.category ↦
    eHomWhiskerLeft (Cochains (LargeScalar k)) (ForgetEnrichment.of _ x) a ≫
      (C.pushforward.hom x Z).inv
  have hφ (x : C.spec.model.category) (n : ℤ) (g : DGHom (LargeScalar k) n x Y) :
      ((φ x).f n).hom g = dgComp (LargeScalar k) (C.projection.functor.dgMap n g) b.val
        (add_zero n) := by
    have hn := C.pushforward.sourceNatural Y x Z n 0 n g b.val (add_zero n)
    have hi := congrArg (fun w ↦ (((C.pushforward.hom x Z).inv.f n).hom w)) hn
    have hcancel (w : DGHom (LargeScalar k) n (C.projection.functor.obj x) Z) :
        ((C.pushforward.hom x Z).inv.f n).hom (((C.pushforward.hom x Z).hom.f n).hom w) = w :=
      congrArg (fun j ↦ (j.f n).hom w) (C.pushforward.hom x Z).hom_inv_id
    rw [hcancel] at hi
    simpa only [φ, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      eHomWhiskerLeft_f_apply, a, dgClosedHom_dgClosedHomOf] using! hi.symm
  simpa only [affineGammaValueMap, specGammaValueIso, gammaValueIso, φ, Category.assoc,
    eqToIso.hom, eqToIso.inv] using!
    restrictedMate_at_unit _ _ _ C.projectionScalar b (coefficientObject L N A)
      C.spec.model.unit (BX.family.model.model A).unit C.spec.scalar.unit_value C.projectionUnit
      (BX.family.model.scalar A).unit_value φ hφ

end WantedExt.AlgebraicGeometry.DerivedSourceMappingWanted
