/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources

/-!
# Raw DG pullback on the small étale sites of algebraic spaces

References: Stacks 03G8, 06YY, 0DKN, 0DKR, 0DLD and 0DLE;
AxiomMath/Stacks c496df0d9beea9deaeabcea8492605f9a0a2313b.
-/

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource CochainComplex.HomComplex
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources

universe u v

private theorem pullbackChart_scalar {X Y : SourceSpace.{u}} {f : X ⟶ Y} {A : CommRingCat.{u}}
    {πY : Y.sheaf ⟶ represented.obj (Spec A)} {πX : X.sheaf ⟶ represented.obj (Spec A)}
    (h : sheafMap f ≫ πY = πX) (U : PullbackChart f) (r : A) :
    U.ringMap.hom (chartScalarMap A πY U.target r) = chartScalarMap A πX U.source r := by
  have e : chartStructuralMap πX U.source = U.schemeMap ≫ chartStructuralMap πY U.target := by
    apply represented.map_injective
    rw [Functor.map_comp, chartStructuralMap_normalized, chartStructuralMap_normalized,
      ← Category.assoc, ← U.commutes, Category.assoc, ← h]
    rfl
  unfold chartScalarMap
  rw [e, op_comp, Functor.map_comp]
  rfl

private theorem modulePullback_linear {X Y : SourceSpace.{u}} [SiteSource X] [SiteSource Y]
    {f : X ⟶ Y} (F : ModulePullbackSource f) {A : CommRingCat.{u}}
    {πY : Y.sheaf ⟶ represented.obj (Spec A)} {πX : X.sheaf ⟶ represented.obj (Spec A)}
    (SY : ScalarLinearitySource A πY) (SX : ScalarLinearitySource A πX)
    (h : sheafMap f ≫ πY = πX) :
    letI := SY.linear
    letI := SX.linear
    Functor.Linear (LargeScalar A) F.functor := by
  let := SY.linear
  let := SX.linear
  apply (Functor.linear_iff _ _).mpr
  intro M r
  apply (F.homEquiv M (F.functor.obj M)).injective
  have inj : Function.Injective (CompatibleLocalMaps.map (f := f) (M := M)
      (N := F.functor.obj M)) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ (e : a = b)
    subst b
    rfl
  apply inj
  funext U
  rw [F.hom_formula, F.hom_formula, ← F.unit_naturality]
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  change ((F.unit M).map U).hom (((r • 𝟙 M).val.app (op U.target)).hom s) =
    ((r • 𝟙 (F.functor.obj M)).val.app (op U.source)).hom (((F.unit M).map U).hom s)
  rw [SY.normalized]
  let t : (F.functor.obj M).val.obj (op U.source) := ((F.unit M).map U).hom s
  refine Eq.trans ?_ (SX.normalized _ _ (𝟙 (F.functor.obj M)) r U.source t).symm
  let N : ModuleCat.{u} ((structureRing Y).obj.obj (op U.target)) :=
    (ModuleCat.restrictScalars U.ringMap.hom).obj ((F.functor.obj M).val.obj (op U.source))
  let g : M.val.obj (op U.target) ⟶ N := (F.unit M).map U
  refine (g.hom.map_smul (chartScalarMap A πY U.target r.down) s).trans ?_
  exact congrArg (fun c : (structureRing X).obj.obj (op U.source) => c • t)
    (pullbackChart_scalar h U r.down)

private noncomputable def cochainDGFunctor (R : Type v) [CommRing R] {C D : Type u}
    [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D] [Linear R C] [Linear R D]
    (F : C ⥤ D) [F.Additive] [Functor.Linear R F] :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
      (CochainComplex C ℤ) (CochainComplex D ℤ) := by
  let G := F.mapHomologicalComplex (.up ℤ)
  let φ {K L : CochainComplex C ℤ} (n : ℤ) : DGHom R n K L →ₗ[R] DGHom R n (G.obj K) (G.obj L) :=
    { toFun := fun z => (z : Cochain K L n).map F
      map_add' := fun a b => Cochain.map_add a b F
      map_smul' := fun r z => Cochain.ext _ _ fun i j hij =>
        F.map_smul r ((z : Cochain K L n).v i j hij) }
  refine EnrichedFunctor.ofDGMap G.obj (fun n => φ n) ?_ ?_ ?_
  · intro K L n z
    rw [dgDifferential_linearHomComplex, dgDifferential_linearHomComplex]
    exact (δ_map n (n + 1) z F).symm
  · intro K
    rw [dgId_linearHomComplex, dgId_linearHomComplex]
    change (Cochain.ofHom (𝟙 K)).map F = Cochain.ofHom (𝟙 (G.obj K))
    rw [Cochain.map_ofHom, CategoryTheory.Functor.map_id]
  · intro K L M p q n a b h
    rw [dgComp_linearHomComplex, dgComp_linearHomComplex, Units.smul_def, map_zsmul,
      Units.smul_def]
    exact congrArg (fun z => ((p * q).negOnePow : ℤ) • z) (Cochain.map_comp _ a b h F)

/--
The raw DG functor preserves every native homogeneous cochain of the actual module inverse image.
-/
public noncomputable def native_space_raw_dg_pullback [SourceTheory.{u}] (P : PullbackSystem.{u})
    (X Y : SourceSpace.{u}) (f : X ⟶ Y) (A : CommRingCat.{u})
    (πY : Y.sheaf ⟶ represented.obj (Spec A)) (πX : X.sheaf ⟶ represented.obj (Spec A))
    (SY : ScalarLinearitySource A πY) (SX : ScalarLinearitySource A πX)
    (h : sheafMap f ≫ πY = πX) : RawPullbackDGSource P f A πY πX SY SX := by
  letI := SY.linear
  letI := SX.linear
  letI := modulePullback_linear (P.module f) SY SX h
  let G := cochainDGFunctor (LargeScalar A) (P.module f).functor
  exact ⟨h, G, fun _ => rfl, fun K L n a => heq_of_eq (G.dgMap_apply (X := K) (Y := L) a)⟩
