/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts.Action

/-! # Lifting homogeneous endomorphisms of a right DG module -/

noncomputable section

open CategoryTheory Opposite MathlibExt.DGSource CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels

namespace MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts

universe u

variable {k : Type u} [CommRing k] (C : CochainLiftModel k) {T : DGCat k}
    {M : RightModule k T} {n : ℤ}

private def component (η : DGHom k n M M) (X : (liftedDGCategory C T)ᵒᵖ)
    (i j : ℤ) (e : i + n = j) :
    Fiber (liftModule C M) X i →ₗ[LargeScalar k] Fiber (liftModule C M) X j :=
  ((homogeneousLift k (DGFunctor.dgApp k n (original C X) η)).v i j e).hom

private theorem natural (η : DGHom k n M M) {X Y : (liftedDGCategory C T)ᵒᵖ}
    {p : ℤ} (a : DGHom (LargeScalar k) p X Y) {i j i' j' : ℤ}
    (h : i + p = i') (e : i' + n = j') (f : i + n = j) (g : j + p = j')
    (v : Fiber (liftModule C M) X i) :
    component C η Y i' j' e (act (liftModule C M) a h v) =
      (p * n).negOnePow • act (liftModule C M) a g (component C η X i j f v) := by
  let b : DGHom k p (original C X) (original C Y) := a.down
  let w : Fiber M (original C X) i := v.down
  refine (congrArg (component C η Y i' j' e) (liftModule_act C M b h w)).trans ?_
  refine (congrArg ULift.up (mapAt_act η b h e f g w)).trans ?_
  exact congrArg ((p * n).negOnePow • ·)
    (liftModule_act C M b g (mapAt η (original C X) f w)).symm

private def liftEndo (η : DGHom k n M M) :
    DGHom (LargeScalar k) n (liftModule C M) (liftModule C M) :=
  ofMapAt (component C η) (natural C η)

private theorem eval_endo (η : DGHom k n M M) (x : Tᵒᵖ) {i j : ℤ}
    (h : i + n = j) (v : Fiber M x i) :
    mapAt (liftEndo C η) (index C x) h (ULift.up v) = ULift.up (mapAt η x h v) :=
  mapAt_ofMapAt (M := liftModule C M) (N := liftModule C M)
    (component C η) (natural C η) (index C x) h (ULift.up v)

private def endoAt (M : RightModule k T) (n : ℤ) :
    ((largeCochainLift k).obj (dgHomComplex k M M)).X n →ₗ[LargeScalar k]
      DGHom (LargeScalar k) n (liftModule C M) (liftModule C M) where
  toFun η := liftEndo C (M := M) (n := n) η.down
  map_add' η θ := by
    refine ext_mapAt fun X i j h v ↦ ?_
    let x := original C X
    let w : Fiber M x i := v.down
    let a : DGHom k n M M := η.down
    let b : DGHom k n M M := θ.down
    change mapAt (liftEndo C (a + b)) (index C x) h (ULift.up w) =
      mapAt (liftEndo C a + liftEndo C b) (index C x) h (ULift.up w)
    rw [eval_endo]
    unfold mapAt
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) (eval_endo C a x h w).symm (eval_endo C b x h w).symm
  map_smul' c η := by
    refine ext_mapAt fun X i j h v ↦ ?_
    let x := original C X
    let w : Fiber M x i := v.down
    let a : DGHom k n M M := η.down
    change mapAt (liftEndo C (c.down • a)) (index C x) h (ULift.up w) =
      mapAt (c • liftEndo C a) (index C x) h (ULift.up w)
    rw [eval_endo]
    unfold mapAt
    rw [map_smul, map_smul]
    exact congrArg (c • ·) (eval_endo C a x h w).symm

private theorem endo_d (η : DGHom k n M M) :
    dgDifferential (LargeScalar k) n (liftEndo C η) = liftEndo C (dgDifferential k n η) := by
  refine ext_mapAt fun X i j h v ↦ ?_
  let x := original C X
  let w : Fiber M x i := v.down
  change mapAt (dgDifferential (LargeScalar k) n (liftEndo C η)) (index C x) h (ULift.up w) =
    mapAt (liftEndo C (dgDifferential k n η)) (index C x) h (ULift.up w)
  refine (mapAt_dgDifferential (liftEndo C η) (index C x) h (j := i + n) (i' := i + 1)
    rfl (by omega) (ULift.up w)).trans ?_
  refine Eq.trans ?_ ((eval_endo C (dgDifferential k n η) x h w).trans
    (congrArg ULift.up (mapAt_dgDifferential η x h (j := i + n) (i' := i + 1)
      rfl (by omega) w))).symm
  exact congrArg₂ (· + ·)
    (congrArg (((liftModule C M).toEnrichedFunctor.obj (index C x)).d (i + n) j)
      (eval_endo C η x rfl w))
    (congrArg ((n + 1).negOnePow • ·) (eval_endo C η x (i := i + 1) (j := j)
      (by omega) ((M.toEnrichedFunctor.obj x).d i (i + 1) w)))

/-- The chain map on endomorphism complexes obtained by lifting every component. -/
public def endomorphisms (M : RightModule k T) :
    (largeCochainLift k).obj (dgHomComplex k M M) ⟶
      dgHomComplex (LargeScalar k) (liftModule C M) (liftModule C M) :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (endoAt C M n)) (by
    intro n
    exact ModuleCat.hom_ext (LinearMap.ext fun η ↦ endo_d C (M := M) (n := n) η.down))

/-- Evaluation of a lifted endomorphism at a lifted test is the lift of its original cochain,
in every degree. -/
public theorem endomorphisms_eval (η : DGHom k n M M) (x : Tᵒᵖ) :
    DGFunctor.dgApp (LargeScalar k) n (index C x)
      (((endomorphisms C M).f n).hom (ULift.up η)) =
      homogeneousLift k (DGFunctor.dgApp k n x η) := by
  refine Cochain.ext _ _ fun i j h ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
  exact eval_endo C η x h v.down

end MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts
