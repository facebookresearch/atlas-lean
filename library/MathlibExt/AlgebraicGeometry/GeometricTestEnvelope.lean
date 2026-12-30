/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricChartActions
public import MathlibExt.AlgebraicGeometry.GeometricEnvelopeCoefficients

/-!
# Extension of geometric tests to the tensor category

For a diagram of geometric complexes indexed by a lifted DG category, let the
additional ordinary algebra act by the structural maps of étale charts. Projection
to the summand of bidegree (n,0) and the universal property of the tensor product
give a linear map over the large scalar ring in each degree n. Concentration of
the coefficient complex reduces all functor laws to calculations on this summand.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory MonoidalCategory AlgebraicGeometry HomologicalComplex
open AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.GeometricEnvelopeCoefficients
open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.GeometricTestEnvelope

universe u

local notation "liftRing(" k ")" =>
  RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv : LargeScalar k ≃+* k))

section Projection

variable {k : Type u} [CommRing k]

variable (U V : Cochains k) (n : ℤ)

private def part (p q : ℤ) (h : p + q = n) : U.X p ⊗ V.X q ⟶ U.X n ⊗ V.X 0 :=
  if e : q = 0 then eqToHom (by subst q; rw [add_zero] at h; rw [h]) else 0

private def project : (U ⊗ V).X n ⟶ U.X n ⊗ V.X 0 :=
  mapBifunctorDesc (fun p q h ↦ part U V n p q h)

/-- The projection splits the (n,0) summand by `ι_mapBifunctorDesc`. -/
private lemma project_ι :
    ιTensorObj U V n 0 n (add_zero _) ≫ project U V n = 𝟙 _ := by
  refine (ι_mapBifunctorDesc (K₁ := U) (K₂ := V) (F := curriedTensor (ModuleCat k))
    (c := .up ℤ) (j := n) (fun p q h ↦ part U V n p q h) n 0 (add_zero n)).trans ?_
  simp [part]

variable {W : Type (u + 1)} [AddCommGroup W] [Module (LargeScalar k) W]

private def descend (g : U.X n →ₛₗ[liftRing(k)] V.X 0 →ₛₗ[liftRing(k)] W) :
    ((largeCochainLift k).obj (U ⊗ V)).X n →ₗ[(LargeScalar k)] W where
  toFun x := TensorProduct.lift g ((project U V n).hom x.down)
  map_add' x y := by
    change TensorProduct.lift g ((project U V n).hom (x.down + y.down)) = _
    rw [map_add, map_add]
  map_smul' r x := by
    change TensorProduct.lift g ((project U V n).hom (r.down • x.down)) = _
    rw [map_smul, map_smulₛₗ]
    rfl

/-- Apply `TensorProduct.lift.tmul` after projecting to the (n,0) summand. -/
private lemma descend_tmul (g : U.X n →ₛₗ[liftRing(k)] V.X 0 →ₛₗ[liftRing(k)] W)
    (x : U.X n) (y : V.X 0) :
    descend U V n g (ULift.up ((ιTensorObj U V n 0 n (add_zero _)).hom (x ⊗ₜ[k] y))) =
      g x y := by
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (project_ι U V n)) (x ⊗ₜ[k] y)
  exact (congrArg (TensorProduct.lift g) e).trans (TensorProduct.lift.tmul _ _)

end Projection

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k} {X : SourceSpace.{u}} [SiteSource X]
  (π : X.sheaf ⟶ represented.obj (Spec (ordinaryRing A)))
  (S : ScalarLinearitySource k
    (π ≫ represented.map (Spec.map (CommRingCat.ofHom (algebraMap k A)))))

/-- Use `chartAction_base` on the algebra map and multiply by the chart action of a. -/
private lemma chart_smul (M : geometricDG S) (r : k) (a : A) :
    chartAction π S M (r • a) = (ULift.up r : LargeScalar k) • chartAction π S M a := by
  have h : chartAction π S M (algebraMap k A r) =
      (ULift.up r : LargeScalar k) • dgId (LargeScalar k) M :=
    chartAction_base π (CommRingCat.ofHom (algebraMap k A)) S M r
  rw [Algebra.smul_def, chartAction_mul, h, smul_dgComp, dgId_dgComp]

variable (L : CochainLiftModel k) {C : DGCat k} {N : ShuffleAlgebraFunctor k}
  (K : OrdinaryCoefficientSource N A)
  (F : EnrichedFunctor (Cochains (LargeScalar k)) (liftedDGCategory L C) (geometricDG S))

local notation "D" => coefficientCategory N (ordinaryAlgebras.obj A)
local notation "R" => LargeScalar k

private def pair (x y : C × D) (n : ℤ) :
    DGHom k n x.1 y.1 →ₛₗ[liftRing(k)] DGHom k 0 x.2 y.2 →ₛₗ[liftRing(k)]
      DGHom R n (F.obj (ULift.up x.1)) (F.obj (ULift.up y.1)) where
  toFun a :=
    { toFun b := dgComp R (F.dgMap n (X := ULift.up x.1) (Y := ULift.up y.1) (ULift.up a))
        (chartAction π S _ (K.degreeZero b)) (add_zero n)
      map_add' b c := by
        rw [map_add, chartAction_add, dgComp_add]
      map_smul' r b := by
        rw [map_smul, chart_smul, dgComp_smul]
        rfl }
  map_add' a b := by
    apply LinearMap.ext
    intro c
    let f := F.dgMap n (X := ULift.up x.1) (Y := ULift.up y.1)
    let z := chartAction π S (F.obj (ULift.up y.1)) (K.degreeZero c)
    exact (congrArg (fun t ↦ dgComp R t z (add_zero n))
      (map_add f (ULift.up a) (ULift.up b))).trans (add_dgComp R _ _ _ _)
  map_smul' r a := by
    apply LinearMap.ext
    intro c
    let f := F.dgMap n (X := ULift.up x.1) (Y := ULift.up y.1)
    let z := chartAction π S (F.obj (ULift.up y.1)) (K.degreeZero c)
    exact (congrArg (fun t ↦ dgComp R t z (add_zero n))
      (map_smul f (ULift.up r : R) (ULift.up a))).trans (smul_dgComp R _ _ _ _)

/-- In each degree, extend a lifted geometric test functor by the chart action of a
normalized ordinary algebra over the base. The projection to bidegree (n,0) gives a
linear map over the lifted ring on the entire Hom module. -/
public def action (x y : C × D) (n : ℤ) :
    DGHom R n (C := liftedDGCategory L (tensor C D)) (ULift.up x) (ULift.up y) →ₗ[R]
      DGHom R n (F.obj (ULift.up x.1)) (F.obj (ULift.up y.1)) :=
  descend (dgHomComplex k x.1 y.1) (dgHomComplex k x.2 y.2) n (pair π S L K F x y n)

private lemma action_pure (x y : C × D) {n : ℤ}
    (a : DGHom k n x.1 y.1) (b : DGHom k 0 x.2 y.2) :
    action π S L K F x y n (ULift.up (dgTensorHom k (X := x) (Y := y) a b (add_zero n))) =
      dgComp R (F.dgMap n (X := ULift.up x.1) (Y := ULift.up y.1) (ULift.up a))
        (chartAction π S _ (K.degreeZero b)) (add_zero n) := by
  rw [dgTensorHom_def]
  exact descend_tmul _ _ _ (pair π S L K F x y n) a b

/-- The `map_add` formula for the action, written on lifts of small sums. -/
private lemma action_add (x y : C × D) {n : ℤ} (a b : DGHom k n x y) :
    action π S L K F x y n (ULift.up (a + b)) =
      action π S L K F x y n (ULift.up a) + action π S L K F x y n (ULift.up b) :=
  map_add (action π S L K F x y n) (ULift.up a) (ULift.up b)

/-- For each lifted pair of tests, the chart extension of a DG functor with ordinary
coefficients commutes with the differential in every degree. -/
public lemma action_d (x y : C × D) (n : ℤ) (a : DGHom k n x y) :
    action π S L K F x y (n + 1) (ULift.up (dgDifferential k n a)) =
      dgDifferential R n (action π S L K F x y n (ULift.up a)) := by
  induction a using tensor_induction K with
  | pure a b =>
    rw [dgDifferential_dgTensorHom, coefficient_closed K, dgTensorHom_zero, smul_zero, add_zero,
      action_pure, action_pure, dgDifferential_dgComp, chartAction_closed, dgComp_zero,
      smul_zero, add_zero, ← F.dgMap_dgDifferential]
    rfl
  | add a b ha hb =>
    rw [map_add, action_add, action_add, map_add, ha, hb]

/-- For a lifted geometric test functor and ordinary coefficients, the chart extension
sends every small tensor identity lifted as a cochain to the identity at its test. -/
public lemma action_id (x : C × D) :
    action π S L K F x x 0 (ULift.up (dgId k x)) = dgId R (F.obj (ULift.up x.1)) := by
  rw [dgId_tensor, action_pure, degreeZero_id, chartAction_one, dgComp_dgId,
    ← lift_dgId L, F.dgMap_dgId]

private lemma scaled_comp {M M' M'' : geometricDG S} {p q : ℤ}
    (a : DGHom R p M M') (b : DGHom R q M' M'') (r s : A) :
    dgComp R (dgComp R a b rfl) (chartAction π S M'' (r * s)) (add_zero (p + q)) =
      dgComp R (dgComp R a (chartAction π S M' r) (add_zero p))
        (dgComp R b (chartAction π S M'' s) (add_zero q)) rfl := by
  rw [chartAction_mul, ← dgComp_assoc R _ _ _ (add_zero (p + q)) (add_zero 0) (by omega),
    ← dgComp_assoc R _ b _ rfl (add_zero q) (by omega),
    dgComp_assoc R a _ b (add_zero p) (zero_add q) (by omega), chartAction_central,
    ← dgComp_assoc R a b _ rfl (add_zero q) (by omega)]

private lemma action_comp (x y z : C × D) {p q : ℤ} (a : DGHom k p x y)
    (b : DGHom k q y z) :
    action π S L K F x z (p + q) (ULift.up (dgComp k a b rfl)) =
      dgComp R (action π S L K F x y p (ULift.up a))
        (action π S L K F y z q (ULift.up b)) rfl := by
  induction a using tensor_induction K with
  | pure a r =>
    induction b using tensor_induction K with
    | pure b s =>
      rw [dgComp_dgTensorHom, zero_mul, Int.negOnePow_zero, one_smul,
        action_pure, action_pure, action_pure, degreeZero_comp,
        ← lift_dgComp L, F.dgMap_dgComp]
      exact scaled_comp π S _ _ _ _
    | add b b' hb hb' =>
      rw [dgComp_add, action_add, action_add, dgComp_add, hb, hb']
  | add a a' ha ha' =>
    rw [add_dgComp, action_add, action_add, add_dgComp, ha, ha']

/-- The chart extension respects composition of any two lifted tensor cochains, in
all degrees, using the supplied monoidal comparison through `lift_dgComp`. -/
public lemma action_lift_comp (x y z : C × D) {p q n : ℤ}
    (a : DGHom k p x y) (b : DGHom k q y z) (h : p + q = n) :
    action π S L K F x z n (dgComp R (C := liftedDGCategory L (tensor C D))
      (X := ULift.up x) (Y := ULift.up y) (Z := ULift.up z) (ULift.up a) (ULift.up b) h) =
      dgComp R (action π S L K F x y p (ULift.up a))
        (action π S L K F y z q (ULift.up b)) h := by
  subst n
  rw [lift_dgComp]
  exact action_comp π S L K F x y z a b

/-- Given base linearity along the composite projection and a normalization of the
ordinary coefficient algebra A, extend any geometric DG functor on the lift of a
small DG category C to the lift of its tensor product with the coefficient category.
The object at each lifted pair is the original value at its lifted first component.
The functor is assembled by `EnrichedFunctor.ofDGMap` over the large scalar ring. -/
@[expose] public def extend :
    EnrichedFunctor (Cochains R) (liftedDGCategory L (tensor C D)) (geometricDG S) :=
  EnrichedFunctor.ofDGMap (fun x ↦ F.obj (ULift.up x.down.1))
    (fun {x y} n ↦ action π S L K F x.down y.down n)
    (fun {x y} n a ↦ action_d π S L K F x.down y.down n a.down)
    (fun x ↦ by
      obtain ⟨x⟩ := x
      rw [lift_dgId]
      exact action_id π S L K F x)
    (fun {x y z p q n} a b h ↦ action_lift_comp π S L K F x.down y.down z.down a.down b.down h)

/-- In every degree n, the extension takes a lifted pure tensor of bidegree (n,0)
to the original test cochain followed by the chart action of the normalized coefficient.
Here the scalar linearity is for the composite projection to the base ring. -/
public lemma extend_pure (x y : C × D) {n : ℤ} (a : DGHom k n x.1 y.1)
    (b : DGHom k 0 x.2 y.2) :
    (extend π S L K F).dgMap n (X := ULift.up x) (Y := ULift.up y)
      (ULift.up (dgTensorHom k (X := x) (Y := y) a b (add_zero n))) =
      dgComp R (F.dgMap n (X := ULift.up x.1) (Y := ULift.up y.1) (ULift.up a))
        (chartAction π S _ (K.degreeZero b)) (add_zero n) := by
  rw [EnrichedFunctor.dgMap_apply]
  exact action_pure π S L K F x y a b

end MathlibExt.AlgebraicGeometry.GeometricTestEnvelope
