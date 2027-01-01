/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
import MathlibExt.AlgebraicGeometry.GeometricPerfectSmallness
import MathlibExt.CategoryTheory.Enriched.OfObjectFunction
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.ObjectProperty.Small

/-!
# Small models of native perfect tests

The realization is a quasi-equivalence to the full DG category of K-injective complexes
that are perfect on every affine étale chart of the given family.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace WantedExt.AlgebraicGeometry.GeometricPerfectTestsWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels

universe u

attribute [local instance] HasDerivedCategory.standard

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O)
  (D : ProperSpaceSituation.{u}) (T : AffineProperFamily D)
  (S : ScalarLinearitySource T.ring (affineProperProjection D T))

local notation "𝕜" => LargeScalar T.ring
local notation "Perf" => perfectDGCategory O L J R S
local notation "ModX" => Modules (familySpace D T.test)

include R in
private theorem smallHom : LocallySmall.{u} ModX := by
  obtain ⟨B, _⟩ := exists_epi_affineSourceChart R D T
  exact (grothendieckOfEpiChart R B.chart).2.locallySmall

open CochainComplex.HomComplex

section Homotopy

omit [SourceTheory]

variable {k : Type u} [CommRing k] {A : Type*} [Category.{u} A]
  [Abelian A] [Linear k A] {P : CochainComplex A ℤ → Prop}

private theorem homOfCochain_closed {X Y : CochainComplex A ℤ} (f : X ⟶ Y) :
    Cochain.ofHom f ∈ dgCycles k X Y := by
  rw [mem_dgCycles, dgDifferential_linearHomComplex]
  exact δ_ofHom f

private def homClass {X Y : DGFullSubcategory P} (f : X.obj ⟶ Y.obj) :
    DGHomotopyCategory.of k X ⟶ DGHomotopyCategory.of k Y :=
  DGHomotopyCategory.homOf k (Cochain.ofHom f)
    ((DGFullSubcategory.mem_dgCycles_iff (R := k)).2 (homOfCochain_closed (k := k) f))

private theorem homClass_comp {X Y : DGFullSubcategory P} (f : X.obj ⟶ Y.obj)
    (g : Y.obj ⟶ X.obj) (h : Homotopy (f ≫ g) (𝟙 _)) :
    homClass (k := k) (X := X) (Y := Y) f ≫ homClass g = 𝟙 _ := by
  unfold homClass
  rw [DGHomotopyCategory.homOf_comp, ← DGHomotopyCategory.homOf_dgId,
    DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries]
  refine ⟨Cochain.ofHomotopy h, ?_⟩
  rw [dgCompZero_def, DGFullSubcategory.dgDifferential_eq, DGFullSubcategory.dgComp_eq,
    DGFullSubcategory.dgId_eq, dgDifferential_linearHomComplex, dgComp_linearHomComplex,
    dgId_linearHomComplex]
  simpa only [zero_mul, Int.negOnePow_zero, one_smul, Cochain.ofHom_comp] using! δ_ofHomotopy h

private theorem homotopyOfDerived (X Y : CochainComplex A ℤ) [X.IsKInjective]
    [Y.IsKInjective] (e : DerivedCategory.Q.obj X ≅ DerivedCategory.Q.obj Y) :
    Nonempty (HomotopyEquiv X Y) := by
  let a := DerivedCategory.quotientCompQhIso A
  let b := a.app X ≪≫ e ≪≫ (a.app Y).symm
  let Q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  obtain ⟨f, hf⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj X) Y).2 b.hom
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj Y) X).2 b.inv
  refine ⟨HomotopyCategory.homotopyEquivOfIso ⟨f, g, ?_, ?_⟩⟩
  · apply (CochainComplex.IsKInjective.Qh_map_bijective _ X).1
    rw [Functor.map_comp, hf, hg, b.hom_inv_id, DerivedCategory.Qh.map_id]
    rfl
  · apply (CochainComplex.IsKInjective.Qh_map_bijective _ Y).1
    rw [Functor.map_comp, hf, hg, b.inv_hom_id, DerivedCategory.Qh.map_id]
    rfl

end Homotopy

private theorem isoOfDerived (E F : Perf)
    (h : Nonempty (DerivedCategory.Q.obj E.obj ≅ DerivedCategory.Q.obj F.obj)) :
    Nonempty (DGHomotopyCategory.of 𝕜 E ≅ DGHomotopyCategory.of 𝕜 F) := by
  let := S.linear
  let : E.obj.IsKInjective := E.property.1
  let : F.obj.IsKInjective := F.property.1
  obtain ⟨e⟩ := homotopyOfDerived (A := ModX) E.obj F.obj h.some
  exact ⟨⟨homClass e.hom, homClass e.inv, homClass_comp _ _ e.homotopyHomInvId,
    homClass_comp _ _ e.homotopyInvHomId⟩⟩

private theorem representatives : ∃ (ι : Type u) (rep : ι → Perf), ∀ E : Perf,
    ∃ i : ι, Nonempty (DGHomotopyCategory.of 𝕜 (rep i) ≅ DGHomotopyCategory.of 𝕜 E) := by
  let Q : Perf → Derived (familySpace D T.test) := fun E => DerivedCategory.Q.obj E.obj
  have := essentiallySmall_sourcePerfect O L J R D T
  have : ObjectProperty.EssentiallySmall.{u} (.ofObj Q) :=
    ObjectProperty.EssentiallySmall.of_le (Q := fun E => IsSourcePerfect O L J R E)
      (by rintro _ ⟨E⟩; exact E.property.2)
  obtain ⟨P, hP, hsub, hcov⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{u} (.ofObj Q)
  have pick (p : Subtype P) : ∃ E, Q E = p.val := by
    rcases p with ⟨Y, hY⟩
    change ∃ E, Q E = Y
    obtain ⟨E⟩ := hsub _ hY
    exact ⟨E, rfl⟩
  choose rep hr using pick
  let e := equivShrink.{u} (Subtype P)
  refine ⟨_, rep ∘ e.symm, fun E => ?_⟩
  obtain ⟨Y, hY, ⟨i⟩⟩ := hcov _ ⟨E⟩
  refine ⟨e ⟨Y, hY⟩, isoOfDerived O L J R D T S _ _ ?_⟩
  change Nonempty (Q (rep (e.symm (e ⟨Y, hY⟩))) ≅ Q E)
  rw [e.symm_apply_apply, hr]
  exact ⟨i.symm⟩

section Descent

omit [SourceTheory]

variable {k : Type u} [CommRing k] {A : Type*} [Category.{u + 1} A]
  [Preadditive A] [Linear (LargeScalar k) A] [LocallySmall.{u} A]

local notation "down" => ShrinkHoms.functor A
local notation "back" => ShrinkHoms.inverse A

private def homEquiv (X Y : ShrinkHoms A) : (X ⟶ Y) ≃+ ((back).obj X ⟶ (back).obj Y) where
  toEquiv := (ShrinkHoms.equivalence.{u} A).fullyFaithfulInverse.homEquiv
  map_add' _ _ := (back).map_add

@[instance_reducible]
private def homModule (X Y : ShrinkHoms A) : Module k (X ⟶ Y) := by
  letI := Module.compHom ((back).obj X ⟶ (back).obj Y)
    (ULift.ringEquiv : LargeScalar k ≃+* k).symm.toRingHom
  exact (homEquiv X Y).module k

private theorem back_smul {X Y : ShrinkHoms A} (a : k) (f : X ⟶ Y) :
    letI := homModule (k := k) X Y
    (back).map (a • f) = (ULift.up a : LargeScalar k) • (back).map f := by
  exact (homEquiv X Y).apply_symm_apply _

@[instance_reducible]
private def shrunkLinear (k : Type u) [CommRing k] (A : Type*) [Category.{u + 1} A]
    [Preadditive A] [Linear (LargeScalar k) A] [LocallySmall.{u} A] :
    Linear k (ShrinkHoms A) where
  homModule := homModule
  smul_comp X Y Z a f g := by
    apply (homEquiv X Z).injective
    change (ShrinkHoms.inverse.{u} A).map _ = (ShrinkHoms.inverse.{u} A).map _
    rw [Functor.map_comp, back_smul, back_smul, Functor.map_comp, Linear.smul_comp]
  comp_smul X Y Z f a g := by
    apply (homEquiv X Z).injective
    change (ShrinkHoms.inverse.{u} A).map _ = (ShrinkHoms.inverse.{u} A).map _
    rw [Functor.map_comp, back_smul, back_smul, Functor.map_comp, Linear.comp_smul]

attribute [local instance] shrunkLinear

private abbrev low (X : CochainComplex A ℤ) :=
  ((ShrinkHoms.functor.{u} A).mapHomologicalComplex (.up ℤ)).obj X

private def shrinkMap (X Y : CochainComplex A ℤ) (n : ℤ) :
    DGHom (LargeScalar k) n X Y ≃ₗ[LargeScalar k]
      ((largeCochainLift k).obj (dgHomComplex k (low X) (low Y))).X n where
  toFun f := ULift.up ((f : Cochain X Y n).map down)
  invFun f := Cochain.mk fun i j h => (back).map ((f.down : Cochain (low X) (low Y) n).v i j h)
  left_inv f := by
    apply Cochain.ext
    intro i j h
    exact (equivShrink.{u} _).symm_apply_apply _
  right_inv f := by
    apply ULift.ext
    apply Cochain.ext
    intro i j h
    exact (equivShrink.{u} _).apply_symm_apply _
  map_add' f g := congrArg ULift.up (Cochain.map_add (f : Cochain X Y n) g down)
  map_smul' a f := by
    apply ULift.ext
    change ((a • (f : Cochain X Y n)).map down) =
      a.down • (f : Cochain X Y n).map down
    ext i j h
    rw [Cochain.map_v, Cochain.smul_v, Cochain.smul_v, Cochain.map_v]
    apply (homEquiv _ _).injective
    change (back).map _ = (back).map _
    rw [back_smul]
    exact ((equivShrink.{u} _).symm_apply_apply _).trans
      (congrArg (fun x => a • x) ((equivShrink.{u} _).symm_apply_apply _)).symm

variable (C : CochainLiftModel k)

private theorem liftedId {B : Type u} [DGCategory k B] (x : B) :
    dgId (LargeScalar k) (C := liftedDGCategory C B) (ULift.up x) = ULift.up (dgId k x) := by
  let := C.monoidal
  rw [dgId_def, dgId_def]
  exact congrArg (fun a => ((largeCochainLift k).map (eId (Cochains k) x)).f 0 a)
    (C.unit_normalized 1)

private theorem liftedComp {B : Type u} [DGCategory k B] {x y z : B} {p q n : ℤ}
    (f : DGHom k p x y) (g : DGHom k q y z) (h : p + q = n) :
    dgComp (LargeScalar k) (C := liftedDGCategory C B) (X := ULift.up x)
      (Y := ULift.up y) (Z := ULift.up z) (p := p) (q := q) (ULift.up f) (ULift.up g) h =
      ULift.up (dgComp k f g h) := by
  let := C.monoidal
  rw [← dgCompMap_tmul, ← dgCompMap_tmul, dgCompMap_def, dgCompMap_def]
  exact congrArg (fun a => ((largeCochainLift k).map (eComp (Cochains k) x y z)).f n a)
    (C.tensor_normalized _ _ p q n h f g)

variable {P : CochainComplex A ℤ → Prop} {ι : Type u} (r : ι → DGFullSubcategory P)

private abbrev modelCat (k : Type u) [CommRing k] [Linear (LargeScalar k) A]
    (r : ι → DGFullSubcategory P) : DGCat k := by
  letI : DGCategory k ι :=
    EnrichedCategory.ofObjectFunction (V := Cochains k) fun i => low (r i).obj
  exact DGCat.of k ι

local notation "Lift" => liftedDGCategory C (modelCat k r)

private def compare (i j : Lift) (n : ℤ) :
    DGHom (LargeScalar k) n (r i.down) (r j.down) ≃ₗ[LargeScalar k]
      DGHom (LargeScalar k) n i j :=
  shrinkMap (k := k) (r i.down).obj (r j.down).obj n

private theorem compare_d (i j : Lift) (n : ℤ) (f : DGHom (LargeScalar k) n (r i.down) (r j.down)) :
    compare C r i j _ (dgDifferential (LargeScalar k) n f) =
      dgDifferential (LargeScalar k) n (compare C r i j n f) := by
  rw [DGFullSubcategory.dgDifferential_eq, dgDifferential_linearHomComplex]
  rw [show dgDifferential (LargeScalar k) n (compare C r i j n f) =
      ULift.up (dgDifferential k n (X := low (r i.down).obj) (Y := low (r j.down).obj)
        ((f : Cochain _ _ n).map down)) by rfl, dgDifferential_linearHomComplex]
  exact congrArg ULift.up (δ_map n (n + 1) (f : Cochain _ _ n) down).symm

private theorem compare_id (i : Lift) :
    compare C r i i 0 (dgId (LargeScalar k) (r i.down)) = dgId (LargeScalar k) i := by
  rw [DGFullSubcategory.dgId_eq, dgId_linearHomComplex]
  refine Eq.trans ?_ (liftedId C (B := modelCat k r) i.down).symm
  rw [show dgId k (C := modelCat k r) i.down = dgId k (low (r i.down).obj) by
        rw [dgId_def, dgId_def]; rfl, dgId_linearHomComplex]
  apply ULift.ext
  change (Cochain.ofHom (𝟙 (r i.down).obj)).map down = _
  rw [Cochain.map_ofHom, CategoryTheory.Functor.map_id]

private theorem compare_comp (i j l : Lift) {p q n : ℤ}
    (f : DGHom (LargeScalar k) p (r i.down) (r j.down))
    (g : DGHom (LargeScalar k) q (r j.down) (r l.down)) (h : p + q = n) :
    compare C r i l n (dgComp (LargeScalar k) f g h) =
      dgComp (LargeScalar k) (compare C r i j p f) (compare C r j l q g) h := by
  rw [DGFullSubcategory.dgComp_eq, dgComp_linearHomComplex]
  let a := (f : Cochain _ _ p).map down
  let b := (g : Cochain _ _ q).map down
  refine Eq.trans ?_ (liftedComp C (B := modelCat k r) (x := i.down) (y := j.down) (z := l.down)
    (p := p) (q := q) a b h).symm
  have hcomp : dgComp k (C := modelCat k r) (X := i.down) (Y := j.down) (Z := l.down)
      (p := p) (q := q) a b h = dgComp k (X := low (r i.down).obj) (Y := low (r j.down).obj)
        (Z := low (r l.down).obj) (p := p) (q := q) a b h := by
    rw [← dgCompMap_tmul, ← dgCompMap_tmul, dgCompMap_def, dgCompMap_def]
    rfl
  rw [hcomp, dgComp_linearHomComplex]
  apply ULift.ext
  change ((p * q).negOnePow • Cochain.comp (f : Cochain _ _ p) g h).map down =
    (p * q).negOnePow • Cochain.comp a b h
  apply Cochain.ext
  intro s t hst
  rw [Cochain.map_v, Cochain.units_smul_v, Cochain.units_smul_v]
  change (down).map (((p * q).negOnePow : ℤ) • _) = ((p * q).negOnePow : ℤ) • _
  rw [Functor.map_zsmul, ← Cochain.map_v, Cochain.map_comp]

private def realization (r : ι → DGFullSubcategory P) :
    EnrichedFunctor (Cochains (LargeScalar k)) (liftedDGCategory C (modelCat k r))
      (DGFullSubcategory P) :=
  EnrichedFunctor.ofDGMap (fun i => r i.down) (fun {i j} n => (compare C r i j n).symm.toLinearMap)
    (by
      intro i j n f
      apply (compare C r i j (n + 1)).injective
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, compare_d])
    (by
      intro i
      apply (compare C r i i 0).injective
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, compare_id])
    (by
      intro i j l p q n f g h
      apply (compare C r i l n).injective
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, compare_comp])

private theorem mapIso (i j : Lift) : IsIso ((realization C r).map i j) := by
  have : ∀ n, IsIso (((realization C r).map i j).f n) := by
    intro n
    rw [ConcreteCategory.isIso_iff_bijective]
    exact (compare C r i j n).symm.bijective
  exact HomologicalComplex.Hom.isIso_of_components _

end Descent

private def realize (C : CochainLiftModel T.ring) [LocallySmall.{u} ModX]
    {ι : Type u} (rep : ι → Perf)
    (h : ∀ E : Perf, ∃ i, Nonempty (DGHomotopyCategory.of 𝕜 (rep i) ≅
      DGHomotopyCategory.of 𝕜 E)) : SmallPerfectTestModel O L J R S C := by
  letI := S.linear
  refine ⟨modelCat T.ring (P := perfectProperty O L J R S) rep, realization C rep, ?_⟩
  rw [EnrichedFunctor.isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj]
  refine ⟨EnrichedFunctor.isQuasiFullyFaithful_of_isIso_map (mapIso C rep), ⟨fun Y => ?_⟩⟩
  obtain ⟨i, hi⟩ := h (DGHomotopyCategory.underlying 𝕜 Y)
  exact ⟨DGHomotopyCategory.of 𝕜 (ULift.up i : liftedDGCategory C (modelCat T.ring rep)), hi⟩

/-- Construct a small model of all actual native perfect tests, with the complete lifted Hom comparison. -/
public def native_small_perfect_test_model (C : CochainLiftModel T.ring) :
  SmallPerfectTestModel O L J R S C := by
  letI := smallHom O R D T
  let h := representatives O L J R D T S
  exact realize O L J R D T S C h.choose_spec.choose h.choose_spec.choose_spec

/-- For the native étale data and scalar action on an affine base change of a proper, flat,
locally finitely presented family of algebraic spaces, and any normalized cochain lift, the
realization of the small perfect-test model induces an isomorphism of the lifted Hom complex
with the geometric Hom complex for every pair of objects. -/
public theorem native_small_perfect_test_model_isIso (C : CochainLiftModel T.ring)
    (i j : liftedDGCategory C (native_small_perfect_test_model O L J R D T S C).category) :
    IsIso ((native_small_perfect_test_model O L J R D T S C).realization.map i j) := by
  let := S.linear
  have := smallHom O R D T
  exact mapIso C (representatives O L J R D T S).choose_spec.choose i j

end WantedExt.AlgebraicGeometry.GeometricPerfectTestsWanted
