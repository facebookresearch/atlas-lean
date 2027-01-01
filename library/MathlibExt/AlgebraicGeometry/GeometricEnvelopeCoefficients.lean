/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
public import MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels

/-!
# Ordinary coefficients and tensor products in lifted DG categories

The normalization of an ordinary algebra is concentrated in degree zero. Its unique
degree-zero shuffle recovers ordinary multiplication. Consequently additive identities
on the tensor category can be checked on tensors of bidegree (n,0) in every degree n.
The lift formulas below use the specified monoidal comparison on pure tensors.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory MonoidalCategory
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.DGSource

namespace MathlibExt.AlgebraicGeometry.GeometricEnvelopeCoefficients

universe u

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {A : CommAlgCat.{u} k}
  (K : OrdinaryCoefficientSource N A)

local notation "D" => coefficientCategory N (ordinaryAlgebras.obj A)

private lemma shuffle_mul (x y : A) : rawShuffle (ordinaryAlgebras.obj A) 0 0 x y = x * y := by
  let s : Shuffle 0 0 := ⟨∅, rfl⟩
  rw [rawShuffle, Finset.sum_eq_single s]
  · have e : inversions s = 0 := by simp [inversions, s]
    rw [e, pow_zero, one_smul]
    rfl
  · intro t _ h
    exact (h (Subtype.ext (Finset.card_eq_zero.mp t.property))).elim
  · simp

/-- Under any prescribed normalization of the constant simplicial algebra, composition
of two degree-zero coefficient arrows is ordinary multiplication in A. -/
public lemma degreeZero_comp {i j l : D} (x : DGHom k 0 i j) (y : DGHom k 0 j l) :
    K.degreeZero (dgComp k x y (add_zero 0)) = K.degreeZero x * K.degreeZero y := by
  rw [K.degreeZero_eq, K.degreeZero_eq, K.degreeZero_eq]
  have e := (N.model (ordinaryAlgebras.obj A)).product 0 0 x y
  refine Eq.trans ?_ (e.trans (shuffle_mul _ _))
  rw [← dgCompMap_tmul k (add_zero 0) x y, dgCompMap_def]
  rfl

/-- The degree-zero normalization takes the coefficient identity to the algebra unit
by the unit law of the shuffle model. -/
public lemma degreeZero_id (x : D) : K.degreeZero (dgId k x) = 1 := by
  rw [K.degreeZero_eq, dgId_def]
  have e := (N.model (ordinaryAlgebras.obj A)).unit
    ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} k))).inv 1)
  rw [unitScalar, Iso.inv_hom_id_apply] at e
  exact e.trans (map_one (algebraMap k A))

include K in
/-- For any ordinary coefficient normalization, each degree-zero coefficient cochain
is closed since the term in degree one vanishes. -/
public lemma coefficient_closed {x y : D} (b : DGHom k 0 x y) :
    dgDifferential k 0 b = 0 := by
  exact (ModuleCat.subsingleton_of_isZero (K.otherDegrees 1 one_ne_zero)).elim _ _

variable {C : Type u} [DGCategory k C]

include K in
/-- For a small DG category tensored with normalized ordinary coefficients over k,
`dgTensorHom_induction` reduces an additive predicate in degree n to bidegree (n,0). -/
public lemma tensor_induction {X Y : C × D} {n : ℤ} {motive : DGHom k n X Y → Prop}
    (pure : ∀ (a : DGHom k n X.1 Y.1) (b : DGHom k 0 X.2 Y.2),
      motive (dgTensorHom k a b (add_zero n)))
    (add : ∀ a b, motive a → motive b → motive (a + b)) (x : DGHom k n X Y) :
    motive x := by
  refine dgTensorHom_induction k ?_ add x
  intro p q h a b
  by_cases hq : q = 0
  · subst q
    rw [add_zero] at h
    subst p
    exact pure a b
  · have hb : b = 0 := (ModuleCat.subsingleton_of_isZero (K.otherDegrees q hq)).elim _ _
    rw [hb, dgTensorHom_zero]
    simpa only [dgTensorHom_zero] using pure 0 0

variable (L : CochainLiftModel k)

/-- In the large DG category of a small DG category over k, the composite of any two
lifted homogeneous arrows is the lift of their composite,
by `CochainLiftModel.tensor_normalized`. -/
public lemma lift_dgComp {x y z : C} {p q n : ℤ} (f : DGHom k p x y) (g : DGHom k q y z)
    (h : p + q = n) :
    dgComp (LargeScalar k) (C := liftedDGCategory L C)
      (X := ULift.up x) (Y := ULift.up y) (Z := ULift.up z)
      (ULift.up f) (ULift.up g) h = ULift.up (dgComp k f g h) := by
  rw [← dgCompMap_tmul, ← dgCompMap_tmul k, dgCompMap_def, dgCompMap_def]
  exact congrArg (((largeCochainLift k).map (eComp (Cochains k) x y z)).f n).hom
    (L.tensor_normalized (dgHomComplex k x y) (dgHomComplex k y z) p q n h f g)

/-- The identity of each lifted object in a small DG category over k is given by the
lift of the original identity, by `CochainLiftModel.unit_normalized`. -/
public lemma lift_dgId (x : C) :
    dgId (LargeScalar k) (C := liftedDGCategory L C) (ULift.up x) = ULift.up (dgId k x) := by
  rw [dgId_def, dgId_def]
  exact congrArg (((largeCochainLift k).map (eId (Cochains k) x)).f 0).hom (L.unit_normalized 1)

end MathlibExt.AlgebraicGeometry.GeometricEnvelopeCoefficients
