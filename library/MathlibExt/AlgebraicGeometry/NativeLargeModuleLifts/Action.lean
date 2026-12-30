/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts.SmallFamily
import MathlibExt.AlgebraicGeometry.GeometricEnvelopeCoefficients

/-! # The coefficient lift of a right DG module on all homogeneous arrows -/

noncomputable section

open CategoryTheory Opposite MathlibExt.DGSource CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.GeometricEnvelopeCoefficients

namespace MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts

universe u

variable {k : Type u} [CommRing k] (C : CochainLiftModel k) {T : DGCat k} (M : RightModule k T)

/-- The original test underlying a test in the lifted category. -/
public abbrev original (x : (liftedDGCategory C T)ᵒᵖ) : Tᵒᵖ :=
  op (show ULift.{u + 1} T from x.unop).down

variable {x y z : Tᵒᵖ} {p q n : ℤ}

/-- Passing to the opposite category preserves the formula for the lifted identity. -/
public theorem index_id (x : Tᵒᵖ) :
    dgId (LargeScalar k) (index C x) = ULift.up (dgId k x) := by
  exact (dgId_op (LargeScalar k) (C := liftedDGCategory C T) (ULift.up x.unop)).trans
    ((lift_dgId C x.unop).trans (congrArg ULift.up (dgId_op k x.unop).symm))

/-- Composition of lifted arrows in the opposite DG category includes exactly the original
Koszul sign, in every pair of degrees. -/
public theorem index_comp (a : DGHom k p x y) (b : DGHom k q y z) (e : p + q = n) :
    dgComp (LargeScalar k) (X := index C x) (Y := index C y) (Z := index C z)
      (ULift.up a) (ULift.up b) e = ULift.up (dgComp k a b e) := by
  refine (dgComp_op (LargeScalar k) (C := liftedDGCategory C T) (X := ULift.up x.unop)
    (Y := ULift.up y.unop) (Z := ULift.up z.unop) (ULift.up a) (ULift.up b) e).trans ?_
  refine Eq.trans ?_ (congrArg ULift.up
    (dgComp_op k (X := x.unop) (Y := y.unop) (Z := z.unop) a b e).symm)
  exact congrArg ((p * q).negOnePow • ·)
    (lift_dgComp C (x := z.unop) (y := y.unop) (z := x.unop) b a (by omega))

/-- The lifted complex on an arbitrary test of the larger category. -/
public abbrev value (x : (liftedDGCategory C T)ᵒᵖ) :=
  (largeCochainLift k).obj (M.toEnrichedFunctor.obj (original C x))

/-- The homogeneous action on the lifted complexes, linear over the larger ring. -/
@[expose] public def arrow {X Y : (liftedDGCategory C T)ᵒᵖ} (n : ℤ) :
    DGHom (LargeScalar k) n X Y →ₗ[LargeScalar k]
      DGHom (LargeScalar k) n (value C M X) (value C M Y) where
  toFun a := homogeneousLift k (M.toEnrichedFunctor.dgMap n
    (X := original C X) (Y := original C Y)
    (show ULift.{u + 1} (DGHom k n (original C X) (original C Y)) from a).down)
  map_add' a b := by
    rw [show (a + b : ULift.{u + 1} (DGHom k n (original C X) (original C Y))).down =
      a.down + b.down from rfl, map_add]
    exact Cochain.map_add _ _ _
  map_smul' c a := by
    refine Cochain.ext _ _ fun i j e ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    obtain ⟨v⟩ := v
    exact congrArg ULift.up (act_smul (M := M) c.down
      (x := original C X) (y := original C Y) (p := n) a.down e v)

/-- The homogeneous action on an original arrow is the prescribed cochain lift. -/
public theorem arrow_apply (a : DGHom k n x y) :
    arrow C M (X := index C x) (Y := index C y) n (ULift.up a) =
      homogeneousLift k (M.toEnrichedFunctor.dgMap n a) := rfl

/-- Lift the cochains and the full action of a right module with the prescribed
coefficient lift, without making a projective replacement. -/
@[expose] public def liftModule : RightModule (LargeScalar k) (liftedDGCategory C T) := by
  refine ⟨EnrichedFunctor.ofDGMap (value C M) (fun {_ _} ↦ arrow C M) ?_ ?_ ?_⟩
  · intro X Y n a
    let b : DGHom k n (original C X) (original C Y) := a.down
    change homogeneousLift k (M.toEnrichedFunctor.dgMap (n + 1) (dgDifferential k n b)) =
      dgDifferential (LargeScalar k) (X := value C M X) (Y := value C M Y) n
        (homogeneousLift k (M.toEnrichedFunctor.dgMap n b))
    rw [EnrichedFunctor.dgMap_dgDifferential, dgDifferential_linearHomComplex,
      dgDifferential_linearHomComplex]
    exact (δ_map _ _ _ _).symm
  · intro X
    change arrow C M (X := index C (original C X)) (Y := index C (original C X)) 0
      (dgId (LargeScalar k) (index C (original C X))) = _
    rw [index_id, arrow_apply, EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex,
      dgId_linearHomComplex]
    exact Cochain.ext₀ _ _ fun i ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ rfl)
  · intro X Y Z i j l a b e
    let f : DGHom k i (original C X) (original C Y) := a.down
    let g : DGHom k j (original C Y) (original C Z) := b.down
    change arrow C M (X := index C (original C X)) (Y := index C (original C Z)) l
      (dgComp (LargeScalar k) (X := index C (original C X)) (Y := index C (original C Y))
        (Z := index C (original C Z)) (ULift.up f) (ULift.up g) e) = _
    rw [index_comp, arrow_apply, EnrichedFunctor.dgMap_dgComp]
    refine Cochain.ext _ _ fun s t h ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    obtain ⟨v⟩ := v
    rw [homogeneousLift_component, dgComp_v k _ _ e s (s + i) t rfl (by omega),
      dgComp_v (LargeScalar k) _ _ e s (s + i) t rfl (by omega)]
    rcases Int.units_eq_one_or (i * j).negOnePow with h | h <;> rw [h] <;> simp <;> rfl

/-- On a lifted homogeneous arrow the module acts by the original lifted cochain. -/
public theorem liftModule_map (a : DGHom k n x y) :
    (liftModule C M).toEnrichedFunctor.dgMap n (X := index C x) (Y := index C y) (ULift.up a) =
      homogeneousLift k (M.toEnrichedFunctor.dgMap n a) := by
  dsimp only [liftModule]
  generalize_proofs
  erw [EnrichedFunctor.dgMap_ofDGMap (value C M) (fun {_ _} ↦ arrow C M)] <;>
    first | assumption | rfl

/-- Evaluation of the lifted module action on a lifted vector. -/
public theorem liftModule_act (a : DGHom k n x y) {i j : ℤ} (e : i + n = j) (v : Fiber M x i) :
    act (liftModule C M) (x := index C x) (y := index C y) (ULift.up a) e (ULift.up v) =
      ULift.up (act M a e v) := by
  unfold act
  rw [liftModule_map]
  rfl

end MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts
