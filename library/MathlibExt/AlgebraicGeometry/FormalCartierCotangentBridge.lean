/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import MathlibExt.AlgebraicGeometry.PDivisibleFormalCartierCotangentModels
import all MathlibExt.AlgebraicGeometry.AffineGroupScheme.CartierDuality.FiniteLocallyFree
import all MathlibExt.AlgebraicGeometry.AffineGroupScheme.Equivalence
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# The formal cotangent and the finite Cartier cotangents

For an augmented algebra, a map to a square-zero extension reducing to the
identity point is determined by its linear coefficient on the augmentation
ideal modulo its square. For the group law this correspondence sends convolution to
addition: the two infinitesimal parts have zero product.

The finite cotangent at level `n` is killed by `p^n`, as one sees by applying the
finite-level torsion equation to its universal square-zero point. It can therefore
serve as a test module over each sufficiently large quotient `R/(p^k)`. Applying the
represented tangent inclusion to its identity map gives the formal projection;
passing to a common quotient compares it to every nilpotent test.

Sources: Messing, *The crystals associated to Barsotti–Tate groups*, Chapter II;
Scholze–Weinstein, *Moduli of p-divisible groups*, §§1–3.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.AlgebraicGeometry.PDivisibleHodgeTateRealization

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open GroupZeroCotangentModels PDivisibleTangentTests PDivisibleLieModels
open PDivisibleGroupSchemes PDivisibleCartierTowerModels PDivisibleFormalCartierCotangentModels

variable {R : Type} [CommRing R] (A : AugmentedAlgebra R)

private def augmentPart : A.ring →ₗ[R] A.ideal R :=
  (LinearMap.id - (Algebra.linearMap R A.ring).comp A.augmentation.toLinearMap).codRestrict
    ((A.ideal R).restrictScalars R) fun x ↦ by
      change A.augmentation (x - algebraMap R A.ring (A.augmentation x)) = 0
      simp

private def cotangentPart : A.ring →ₗ[R] A.cotangent R :=
  ((A.ideal R).toCotangent.restrictScalars R).comp (augmentPart A)

private theorem cotangentPart_of_mem (x : A.ideal R) :
    cotangentPart A x.val = (A.ideal R).toCotangent x := by
  have hx : A.augmentation x.val = 0 := x.property
  apply congrArg (A.ideal R).toCotangent
  apply Subtype.ext
  change x.val - algebraMap R A.ring (A.augmentation x.val) = x.val
  rw [hx, map_zero, sub_zero]

private theorem cotangentPart_scalar (r : R) :
    cotangentPart A (algebraMap R A.ring r) = 0 := by
  have h : augmentPart A (algebraMap R A.ring r) = 0 := by
    apply Subtype.ext
    change algebraMap R A.ring r - algebraMap R A.ring (A.augmentation (algebraMap R A.ring r)) = 0
    simp
  change (A.ideal R).toCotangent (augmentPart A _) = 0
  rw [h, map_zero]

private theorem cotangentPart_mul (x y : A.ring) :
    cotangentPart A (x * y) = A.augmentation x • cotangentPart A y +
      A.augmentation y • cotangentPart A x := by
  let I := A.ideal R
  let l := I.toCotangent.restrictScalars R
  change l (augmentPart A (x * y)) = A.augmentation x • l (augmentPart A y) +
    A.augmentation y • l (augmentPart A x)
  rw [← l.map_smul, ← l.map_smul, ← l.map_add]
  apply I.toCotangent_eq.mpr
  rw [pow_two]
  convert Ideal.mul_mem_mul (augmentPart A x).property (augmentPart A y).property using 1
  change x * y - algebraMap R _ (A.augmentation (x * y)) -
    (A.augmentation x • (y - algebraMap R _ (A.augmentation y)) +
    A.augmentation y • (x - algebraMap R _ (A.augmentation x))) =
    (x - algebraMap R _ (A.augmentation x)) * (y - algebraMap R _ (A.augmentation y))
  simp only [map_mul, Algebra.smul_def]
  ring

variable {C M : Type} [CommRing C] [Algebra R C] [AddCommGroup M] [Module C M]
  [Module Cᵐᵒᵖ M] [IsCentralScalar C M] [Module R M] [IsScalarTower R C M]

private def pointOfLinear (f : A.cotangent R →ₗ[R] M) :
    A.ring →ₐ[R] TrivSqZeroExt C M where
  toFun x := (algebraMap R C (A.augmentation x), f (cotangentPart A x))
  map_zero' := by
    apply TrivSqZeroExt.ext
    · change algebraMap R C (A.augmentation 0) = 0
      simp
    · change f (cotangentPart A 0) = 0
      simp
  map_one' := by
    apply TrivSqZeroExt.ext
    · change algebraMap R C (A.augmentation 1) = 1
      simp
    · change f (cotangentPart A 1) = 0
      simpa using congrArg f (cotangentPart_scalar A 1)
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · change algebraMap R C (A.augmentation (x + y)) =
        algebraMap R C (A.augmentation x) + algebraMap R C (A.augmentation y)
      simp
    · change f (cotangentPart A (x + y)) = f (cotangentPart A x) + f (cotangentPart A y)
      simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · change algebraMap R C (A.augmentation (x * y)) =
        algebraMap R C (A.augmentation x) * algebraMap R C (A.augmentation y)
      simp
    · change f (cotangentPart A (x * y)) = algebraMap R C (A.augmentation x) •
        f (cotangentPart A y) + MulOpposite.op (algebraMap R C (A.augmentation y)) •
        f (cotangentPart A x)
      simp only [cotangentPart_mul, map_add, map_smul, op_smul_eq_smul, algebraMap_smul]
  commutes' r := by
    apply TrivSqZeroExt.ext
    · change algebraMap R C (A.augmentation (algebraMap R A.ring r)) = algebraMap R C r
      simp
    · change f (cotangentPart A (algebraMap R A.ring r)) = 0
      rw [cotangentPart_scalar, map_zero]

private def linearOfPoint (g : A.ring →ₐ[R] TrivSqZeroExt C M)
    (hg : ∀ x, (g x).fst = algebraMap R C (A.augmentation x)) : A.cotangent R →ₗ[R] M :=
  Ideal.Cotangent.lift
    (((TrivSqZeroExt.sndHom C M).restrictScalars R).comp
      (g.toLinearMap.comp ((A.ideal R).subtype.restrictScalars R))) (by
        intro x y
        have hx : A.augmentation x.val = 0 := x.property
        have hy : A.augmentation y.val = 0 := y.property
        change (g (x.val * y.val)).snd = 0
        simp only [map_mul, TrivSqZeroExt.snd_mul, hg, hx, hy, map_zero, op_smul_eq_smul,
          zero_smul, add_zero])

private def pointsOverAugmentation :
    (A.cotangent R →ₗ[R] M) ≃
      {g : A.ring →ₐ[R] TrivSqZeroExt C M //
        ∀ x, (g x).fst = algebraMap R C (A.augmentation x)} where
  toFun f := ⟨pointOfLinear A f, fun _ ↦ rfl⟩
  invFun g := linearOfPoint A g.val g.property
  left_inv f := by
    apply LinearMap.ext
    intro w
    obtain ⟨x, rfl⟩ := (A.ideal R).toCotangent_surjective w
    change f (cotangentPart A x.val) = f ((A.ideal R).toCotangent x)
    rw [cotangentPart_of_mem]
  right_inv g := by
    apply Subtype.ext
    apply AlgHom.ext
    intro x
    apply TrivSqZeroExt.ext
    · exact (g.property x).symm
    change (g.val (x - algebraMap R A.ring (A.augmentation x))).snd = (g.val x).snd
    rw [map_sub, g.val.commutes, TrivSqZeroExt.snd_sub]
    change (g.val x).snd - 0 = (g.val x).snd
    exact sub_zero _

open WithConv

variable (H : Type) [CommRing H] [HopfAlgebra R H]

private abbrev counitAlgebra : AugmentedAlgebra R :=
  ⟨CommAlgCat.of R H, Bialgebra.counitAlgHom R H⟩

private def infinitesimalPart (f : (counitAlgebra (R := R) H).cotangent R →ₗ[R] M) :
    WithConv (H →ₗ[R] TrivSqZeroExt C M) :=
  toConv (((TrivSqZeroExt.inrHom C M).restrictScalars R).comp
    (f.comp (cotangentPart (counitAlgebra H))))

private theorem infinitesimalPart_mul_zero
    (f g : (counitAlgebra (R := R) H).cotangent R →ₗ[R] M) :
    infinitesimalPart (C := C) H f * infinitesimalPart H g = 0 := by
  let I := TrivSqZeroExt.kerIdeal C M
  have h (u : (counitAlgebra (R := R) H).cotangent R →ₗ[R] M) (x : H) :
      infinitesimalPart H u x ∈ I := rfl
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  have hx := LinearMap.convMul_apply_mem_mul (h f) (h g) x
  rwa [← pow_two, TrivSqZeroExt.kerIdeal_sq, Ideal.mem_bot] at hx

private theorem pointOfLinear_toConv (f : (counitAlgebra (R := R) H).cotangent R →ₗ[R] M) :
    toConv (pointOfLinear (C := C) (counitAlgebra H) f).toLinearMap =
      1 + infinitesimalPart H f := by
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  apply TrivSqZeroExt.ext
  · change algebraMap R C _ = algebraMap R C _ + 0
    rw [add_zero]
    rfl
  · change f _ = 0 + f _
    rw [zero_add]

private theorem pointOfLinear_add (f g : (counitAlgebra (R := R) H).cotangent R →ₗ[R] M) :
    toConv (pointOfLinear (C := C) (counitAlgebra H) (f + g)) =
      toConv (pointOfLinear (counitAlgebra H) f) * toConv (pointOfLinear (counitAlgebra H) g) := by
  apply WithConv.ext
  apply AlgHom.toLinearMap_injective
  apply WithConv.toConv_injective
  rw [AlgHom.toLinearMap_convMul, pointOfLinear_toConv, pointOfLinear_toConv, pointOfLinear_toConv]
  have hadd : infinitesimalPart (C := C) H (f + g) =
      infinitesimalPart H f + infinitesimalPart H g := by
    apply WithConv.ext
    apply LinearMap.ext
    intro x
    exact TrivSqZeroExt.inr_add (R := C) (f _) (g _)
  simp only [hadd, add_mul, mul_add, infinitesimalPart_mul_zero, mul_one, one_mul, add_zero]
  abel

open Opposite FiniteCartierCharacterModels
open MathlibExt MathlibExt.FiniteLocallyFreeBicommutativeHopfAlgCat
open scoped CategoryTheory.MonObj

private def reindexPoints {B E : MathlibExt.FiniteLocallyFreeBicommutativeHopfAlgCat R}
    (e : B ≅ E) (S : Type) [CommRing S] [Algebra R S] :
    WithConv (B →ₐ[R] S) ≃* WithConv (E →ₐ[R] S) where
  toFun u := toConv (u.ofConv.comp (toBialgHom e.inv).toAlgHom)
  invFun u := toConv (u.ofConv.comp (toBialgHom e.hom).toAlgHom)
  left_inv u := by
    apply WithConv.ext
    change (u.ofConv.comp (toBialgHom e.inv).toAlgHom).comp (toBialgHom e.hom).toAlgHom = _
    change u.ofConv.comp (toBialgHom (e.hom ≫ e.inv)).toAlgHom = _
    rw [e.hom_inv_id]
    rfl
  right_inv u := by
    apply WithConv.ext
    change (u.ofConv.comp (toBialgHom e.hom).toAlgHom).comp (toBialgHom e.inv).toAlgHom = _
    change u.ofConv.comp (toBialgHom (e.inv ≫ e.hom)).toAlgHom = _
    rw [e.inv_hom_id]
    rfl
  map_mul' u v := WithConv.ext (AlgHom.convMul_comp_bialgHom_distrib u v (toBialgHom e.inv))

variable {p : ℕ} [Fact p.Prime] {G : PDivisibleGroup (Spec (.of R)) p}
  (D : CartierDualTower p R G) (n : ℕ)

private abbrev dualRing := MathlibExt.ConvolutionDual R (Coordinate R (finiteLevel p R G n))

private def coordinateEquiv (S : Type) [CommRing S] [Algebra R S] :
    (AlgebraTest R S ⟶ D.group.levels.obj n) ≃* WithConv (dualRing (G := G) n →ₐ[R] S) :=
  let forgetGrp := (finiteLocallyFreeCommAffineGroupSchemeProperty (.of R)).ι ⋙
    (affineGroupSchemeProperty (.of R)).ι
  let e := forgetGrp.mapIso (D.finiteIso n) ≪≫ (coordinateSchemeIso R (dualLevel p R G n)).symm
  (((yonedaGrp.mapIso e).app (op (AlgebraTest R S))).groupIsoToMulEquiv.trans
    (Spec.mapMulEquiv (R := R) (S := Coordinate R (dualLevel p R G n)) (T := S)).symm).trans
    (reindexPoints (dualCoordinateIso R (finiteLevel p R G n)) S)

private theorem coordinateEquiv_finite (T : Test p R)
    (z : (PDivisibleFiniteTangentModels.tangent p R D.group n).obj T) :
    (coordinateEquiv D n (Extension p R T) (finiteTangentPoint p R G D n T z)).ofConv =
      tangentCoordinates p R G D n T z := by
  let e := Spec.mapMulEquiv (R := R) (S := Coordinate R (dualLevel p R G n)) (T := Extension p R T)
  let f := (finiteForget R).map (D.finiteIso n).hom
  let g := (coordinateSchemeIso R (dualLevel p R G n)).inv.hom.hom
  let x := finiteTangentPoint p R G D n T z
  exact congrArg (fun y => (e.symm y).ofConv.comp
    (toBialgHom (dualCoordinateIso R (finiteLevel p R G n)).inv).toAlgHom)
    (Category.assoc x f g).symm

private theorem coordinateEquiv_natural {S U : Type} [CommRing S] [CommRing U]
    [Algebra R S] [Algebra R U] (a : S →ₐ[R] U) (x : AlgebraTest R S ⟶ D.group.levels.obj n) :
    (coordinateEquiv D n U (((specOverFunctor R).map (CommAlgCat.ofHom a).op) ≫ x)).ofConv =
      a.comp (coordinateEquiv D n S x).ofConv := by
  let e := (finiteForget R).map (D.finiteIso n).hom ≫
    (coordinateSchemeIso R (dualLevel p R G n)).inv.hom.hom
  let s := Spec.mapMulEquiv (R := R) (S := Coordinate R (dualLevel p R G n)) (T := S)
  let u := Spec.mapMulEquiv (R := R) (S := Coordinate R (dualLevel p R G n)) (T := U)
  have h : u.symm ((((specOverFunctor R).map (CommAlgCat.ofHom a).op) ≫ x) ≫ e) =
      toConv (a.comp (s.symm (x ≫ e)).ofConv) := by
    apply u.injective
    rw [u.apply_symm_apply]
    let b : AlgebraTest R U ⟶ AlgebraTest R S := (specOverFunctor R).map (CommAlgCat.ofHom a).op
    refine (Category.assoc b x e).trans ?_
    refine (congrArg (b ≫ ·) (s.apply_symm_apply (x ≫ e)).symm).trans ?_
    apply Over.OverMorphism.ext
    exact (Spec.map_comp (CommRingCat.ofHom (s.symm (x ≫ e)).ofConv.toRingHom)
      (CommRingCat.ofHom a.toRingHom)).symm
  exact congrArg (fun w => w.ofConv.comp
    (toBialgHom (dualCoordinateIso R (finiteLevel p R G n)).inv).toAlgHom) h

private abbrev dualAug := dualAugmentedAlgebra R (Coordinate R (finiteLevel p R G n))

private def infinitesimalPoint :
    (DualFiniteCotangent p R G n →ₗ[R] M) →+
      Additive (AlgebraTest R (TrivSqZeroExt C M) ⟶ D.group.levels.obj n) :=
  AddMonoidHom.mk' (fun f ↦ Additive.ofMul ((coordinateEquiv D n _).symm
    (toConv (pointOfLinear (C := C) (dualAug (G := G) n) f)))) fun f g ↦ by
      apply Additive.ext
      exact (congrArg (coordinateEquiv D n _).symm (pointOfLinear_add (C := C)
        (dualRing (G := G) n) f g)).trans ((coordinateEquiv D n _).symm.map_mul _ _)

private theorem infinitesimalPoint_coords (f : DualFiniteCotangent p R G n →ₗ[R] M) :
    (coordinateEquiv D n _ (Additive.toMul (infinitesimalPoint (C := C) D n f))).ofConv =
      pointOfLinear (dualAug (G := G) n) f :=
  congrArg ofConv ((coordinateEquiv D n _).apply_symm_apply _)

private theorem infinitesimal_natural {T U : Test p R} (a : T ⟶ U)
    (f : DualFiniteCotangent p R G n →ₗ[R] T.module) :
    let g : DualFiniteCotangent p R G n →ₗ[R] U.module := ((testModuleFunctor p R).map a).hom.comp f
    Additive.toMul (infinitesimalPoint (C := U.algebra) (M := U.module) D n g) =
      (specOverFunctor R).map (CommAlgCat.ofHom (extensionMap p R a)).op ≫
        Additive.toMul (infinitesimalPoint (C := T.algebra) D n f) := by
  intro g
  apply (coordinateEquiv D n (Extension p R U)).injective
  apply WithConv.ext
  refine (infinitesimalPoint_coords (C := U.algebra) D n g).trans ?_
  refine Eq.trans ?_ (coordinateEquiv_natural D n (extensionMap p R a) _).symm
  refine Eq.trans ?_ (congrArg (extensionMap p R a).comp
    (infinitesimalPoint_coords (C := T.algebra) D n f).symm)
  apply AlgHom.ext
  intro x
  apply TrivSqZeroExt.ext
  · exact (a.base.commutes _).symm
  · rfl

private def finitePointMap : cotangentFunctor p R (ModuleCat.of R (DualFiniteCotangent p R G n)) ⟶
    PDivisibleFiniteTangentModels.extensionPoints p R D.group n where
  app T := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun f ↦ infinitesimalPoint (C := T.algebra) (M := T.module) D n f.hom) fun f g ↦
      (infinitesimalPoint (C := T.algebra) (M := T.module) D n).map_add f.hom g.hom
  naturality {T U} a := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro f
    exact Additive.ext (infinitesimal_natural D n a f.hom)

private theorem infinitesimal_reduces (T : Test p R)
    (f : DualFiniteCotangent p R G n →ₗ[R] T.module) :
    zeroSection p R T ≫ Additive.toMul (infinitesimalPoint (C := T.algebra) D n f) = 1 := by
  apply (coordinateEquiv D n T.algebra).injective
  rw [map_one]
  apply WithConv.ext
  let π := TrivSqZeroExt.fstHom R T.algebra T.module
  refine (coordinateEquiv_natural D n π _).trans ?_
  exact (congrArg π.comp (infinitesimalPoint_coords (C := T.algebra) D n f)).trans rfl

private theorem finitePointMap_zero :
    finitePointMap D n ≫ PDivisibleFiniteTangentModels.evaluation p R D.group n = 0 := by
  apply NatTrans.ext
  funext T
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro f
  exact Additive.ext (infinitesimal_reduces D n T f.hom)

private def finiteHom : cotangentFunctor p R (ModuleCat.of R (DualFiniteCotangent p R G n)) ⟶
    PDivisibleFiniteTangentModels.tangent p R D.group n :=
  kernel.lift _ (finitePointMap D n) (finitePointMap_zero D n)

private theorem finiteHom_point (T : Test p R) (f : DualFiniteCotangent p R G n →ₗ[R] T.module) :
    finiteTangentPoint p R G D n T ((finiteHom D n).app T (ModuleCat.ofHom f)) =
      Additive.toMul (infinitesimalPoint (C := T.algebra) (M := T.module) D n f) := by
  exact congrArg Additive.toMul (ConcreteCategory.congr_hom (NatTrans.congr_app
    (kernel.lift_ι _ (finitePointMap D n) (finitePointMap_zero D n)) T) (ModuleCat.ofHom f))

private theorem finitePoint_zeroSection (T : Test p R)
    (z : (PDivisibleFiniteTangentModels.tangent p R D.group n).obj T) :
    zeroSection p R T ≫ finiteTangentPoint p R G D n T z = 1 := by
  exact congrArg Additive.toMul (ConcreteCategory.congr_hom (NatTrans.congr_app
    (kernel.condition (PDivisibleFiniteTangentModels.evaluation p R D.group n)) T) z)

private theorem finiteHom_bijective (T : Test p R) :
    Function.Bijective ((finiteHom D n).app T) := by
  let A := dualAug (G := G) n
  let e := coordinateEquiv D n (Extension p R T)
  let c := pointsOverAugmentation (C := T.algebra) (M := T.module) A
  constructor
  · intro f g h
    have q := congrArg (finiteTangentPoint p R G D n T) h
    change finiteTangentPoint p R G D n T ((finiteHom D n).app T (ModuleCat.ofHom f.hom)) =
      finiteTangentPoint p R G D n T ((finiteHom D n).app T (ModuleCat.ofHom g.hom)) at q
    rw [finiteHom_point, finiteHom_point] at q
    have h' := congrArg (fun x ↦ (e x).ofConv) q
    rw [show e = coordinateEquiv D n _ from rfl, infinitesimalPoint_coords,
      infinitesimalPoint_coords] at h'
    exact ModuleCat.hom_ext (c.injective (Subtype.ext h'))
  · intro z
    let y := finiteTangentPoint p R G D n T z
    have h0 := congrArg (fun u ↦ (coordinateEquiv D n T.algebra u).ofConv)
      (finitePoint_zeroSection D n T z)
    change (coordinateEquiv D n _ ((specOverFunctor R).map
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom R T.algebra T.module)).op ≫ y)).ofConv = _ at h0
    rw [coordinateEquiv_natural, map_one] at h0
    let z' : {g : A.ring →ₐ[R] Extension p R T //
        ∀ x, (g x).fst = algebraMap R T.algebra (A.augmentation x)} :=
      ⟨(e y).ofConv, fun x ↦ DFunLike.congr_fun h0 x⟩
    refine ⟨ModuleCat.ofHom (c.symm z'), ?_⟩
    apply (AddCommGrpCat.mono_iff_injective
      ((kernel.ι (PDivisibleFiniteTangentModels.evaluation p R D.group n)).app T)).mp inferInstance
    apply Additive.ext
    change finiteTangentPoint p R G D n T _ = y
    rw [finiteHom_point]
    apply e.injective
    exact WithConv.ext ((infinitesimalPoint_coords D n (c.symm z')).trans
      (congrArg Subtype.val (c.apply_symm_apply z')))

private def finiteIso : cotangentFunctor p R (ModuleCat.of R (DualFiniteCotangent p R G n)) ≅
    PDivisibleFiniteTangentModels.tangent p R D.group n :=
  NatIso.ofComponents (fun T ↦ (AddEquiv.ofBijective ((finiteHom D n).app T).hom
    (finiteHom_bijective D n T)).toAddCommGrpIso) (fun f ↦ (finiteHom D n).naturality f)

include D in
private theorem finiteAnnihilated :
    Module.IsTorsionBy R (DualFiniteCotangent p R G n) ((p : R) ^ n) := by
  let W := DualFiniteCotangent p R G n
  let opHom : Rᵐᵒᵖ →+* R :=
    { toFun := MulOpposite.unop, map_zero' := rfl, map_one' := rfl,
      map_add' := fun _ _ ↦ rfl, map_mul' := fun x y ↦ mul_comm _ _ }
  let : Module Rᵐᵒᵖ W := Module.compHom W opHom
  let : IsCentralScalar R W := ⟨fun _ _ ↦ rfl⟩
  let P := infinitesimalPoint (C := R) (M := W) D n
  have hinj : Function.Injective P := by
    intro f g h
    have h' := congrArg
      (fun x ↦ (coordinateEquiv D n (TrivSqZeroExt R W) (Additive.toMul x)).ofConv) h
    change (coordinateEquiv D n _ (Additive.toMul (infinitesimalPoint D n f))).ofConv =
      (coordinateEquiv D n _ (Additive.toMul (infinitesimalPoint D n g))).ofConv at h'
    rw [infinitesimalPoint_coords, infinitesimalPoint_coords] at h'
    exact (pointsOverAugmentation (C := R) (M := W) (dualAug (G := G) n)).injective
      (Subtype.ext h')
  have h : (p ^ n) • (LinearMap.id : W →ₗ[R] W) = 0 := by
    apply hinj
    rw [map_nsmul, map_zero]
    exact PDivisibleGeometricTateModels.finite_point_torsion p _ D.group
      (AlgebraTest R (TrivSqZeroExt R W)) n _
  intro x
  let ev : (W →ₗ[R] W) →+ W :=
    { toFun := fun u ↦ u x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have eh := congrArg ev h
  rw [map_nsmul, map_zero] at eh
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact eh

private abbrev residueIdeal (p k : ℕ) (R : Type) [CommRing R] : Ideal R :=
  Ideal.span {((p : R) ^ k)}

private def universalTest (W : ModuleCat.{0} R) (k : ℕ)
    (hW : Module.IsTorsionBy R W ((p : R) ^ k)) : Test p R where
  algebra := CommAlgCat.of R (R ⧸ residueIdeal p k R)
  module := letI := hW.module; ModuleCat.of (R ⧸ residueIdeal p k R) W
  nilpotent := ⟨k, by
    change ((p : R ⧸ residueIdeal p k R) ^ k) = 0
    rw [← map_natCast (Ideal.Quotient.mk (residueIdeal p k R)) p, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))⟩

private def universalArrow (W : ModuleCat.{0} R) (k : ℕ)
    (hW : Module.IsTorsionBy R W ((p : R) ^ k)) (T : Test p R) (hT : (p : T.algebra) ^ k = 0)
    (f : W →ₗ[R] T.module) : universalTest W k hW ⟶ T := by
  let I := residueIdeal p k R
  have hi : I ≤ RingHom.ker (algebraMap R T.algebra) := (Ideal.span_singleton_le_iff_mem _).mpr (by
    change algebraMap R T.algebra ((p : R) ^ k) = 0
    simpa only [map_pow, map_natCast] using hT)
  let b := Ideal.Quotient.liftₐ I (Algebra.ofId R T.algebra) hi
  refine ⟨b, { toFun := f, map_add' := f.map_add, map_smul' := ?_ }⟩
  intro q x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact f.map_smul r x

private def representingMap {W V : ModuleCat.{0} R}
    (a : cotangentFunctor p R W ⟶ cotangentFunctor p R V) (k : ℕ)
    (hW : Module.IsTorsionBy R W ((p : R) ^ k)) : V →ₗ[R] W :=
  ((a.app (universalTest W k hW)) (ModuleCat.ofHom (LinearMap.id : W →ₗ[R] W))).hom

omit [Fact p.Prime] in
private theorem representingMap_spec {W V : ModuleCat.{0} R}
    (a : cotangentFunctor p R W ⟶ cotangentFunctor p R V) (k : ℕ)
    (hW : Module.IsTorsionBy R W ((p : R) ^ k)) (T : Test p R) (hT : (p : T.algebra) ^ k = 0)
    (f : W →ₗ[R] T.module) :
    a.app T (ModuleCat.ofHom f) = ModuleCat.ofHom (f.comp (representingMap a k hW)) := by
  let b := universalArrow W k hW T hT f
  exact ConcreteCategory.congr_hom (a.naturality b) (ModuleCat.ofHom (LinearMap.id : W →ₗ[R] W))

omit [Fact p.Prime] in
private theorem representingMap_all {W V : ModuleCat.{0} R}
    (a : cotangentFunctor p R W ⟶ cotangentFunctor p R V) (k : ℕ)
    (hW : Module.IsTorsionBy R W ((p : R) ^ k)) (T : Test p R) (f : W →ₗ[R] T.module) :
    a.app T (ModuleCat.ofHom f) = ModuleCat.ofHom (f.comp (representingMap a k hW)) := by
  obtain ⟨j, hj⟩ := T.nilpotent
  have hW' : Module.IsTorsionBy R W ((p : R) ^ (j + k)) := fun x ↦ by
    rw [pow_add, mul_smul, @hW x, smul_zero]
  have ht : (p : T.algebra) ^ (j + k) = 0 := by rw [pow_add, hj, zero_mul]
  let U := universalTest W k hW
  have hu : (p : U.algebra) ^ (j + k) = 0 := by
    change (p : R ⧸ residueIdeal p k R) ^ (j + k) = 0
    rw [pow_add, ← map_natCast (Ideal.Quotient.mk (residueIdeal p k R)) p, ← map_pow, ← map_pow]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton ((p : R) ^ k))),
      mul_zero]
  have h := representingMap_spec a (j + k) hW' U hu (LinearMap.id : W →ₗ[R] W)
  have h' : representingMap a k hW = representingMap a (j + k) hW' := congrArg ModuleCat.Hom.hom h
  rw [h']
  exact representingMap_spec a (j + k) hW' T ht f

private def affineCounit (R : Type) [CommRing R] :=
  let E := commHopfAlgCatOpEquivAffineGroupSchemeCat (.of R)
  let i := (affineGroupSchemeProperty (.of R)).ι
  (Functor.isoWhiskerLeft E.inverse (commHopfAlgCatOpEquivAffineGroupSchemeCat.functorCompιIso
    (.of R)).symm) ≪≫ (Functor.associator E.inverse E.functor i).symm ≪≫
    Functor.isoWhiskerRight E.counitIso i ≪≫ Functor.leftUnitor i

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
  in
private theorem coordinateScheme_inv (X : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)) :
    (coordinateSchemeIso R X).inv = (affineCounit R).inv.app X.obj := by
  let i := (affineGroupSchemeProperty (.of R)).ι
  have hp {B E : AffineGroupSchemeCat (.of R)} (f : B.obj ⟶ E.obj) :
      (i.preimage f).hom = f := i.map_preimage f
  simp only [Equivalence.rightOp_inverse_obj, Functor.comp_obj, Functor.leftOp_obj,
    coordinateSchemeIso, ObjectProperty.ι_obj,
    FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraIso, inverseCompιIso,
    AffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraIso, Iso.trans_inv, Functor.mapIso_inv,
    Functor.preimageIso_inv, Iso.app_inv, ObjectProperty.ι_map, Iso.symm_inv, Iso.app_hom,
    Iso.refl_inv, NatTrans.id_app, Functor.op_obj, Functor.comp_map, Functor.leftOp_map,
    unop_id_op, Category.assoc, hp, Iso.inv_hom_id_app, Category.comp_id, affineCounit,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv, NatTrans.comp_app, Functor.id_obj,
    Functor.leftUnitor_inv_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp, i]
  let E := commHopfAlgCatOpEquivAffineGroupSchemeCat (.of R)
  let g := (E.counitIso.inv.app X.obj).hom
  let j := (commHopfAlgCatOpEquivAffineGroupSchemeCat.functorCompιIso (.of R)).hom.app
    (E.inverse.obj X.obj)
  exact congrArg (g ≫ ·) ((congrArg (j ≫ ·) ((hopfSpec (.of R)).map_id (E.inverse.obj X.obj))).trans
    (Category.comp_id j))

private theorem coordinatePointAt_post {X Y : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)}
    (f : X ⟶ Y) (S : Type) [CommRing S] [Algebra R S] (x : AlgebraTest R S ⟶ X.obj.obj.X) :
    (coordinatePointAt R Y S (x ≫ (finiteForget R).map f)).ofConv =
      (coordinatePointAt R X S x).ofConv.comp (toBialgHom (coordinateMap R X f)).toAlgHom := by
  let b := (toBialgHom (coordinateMap R X f)).toAlgHom
  let d := (specOverFunctor R).map (CommAlgCat.ofHom b).op
  have hn : (finiteForget R).map f ≫ (coordinateSchemeIso R Y).inv.hom.hom =
      (coordinateSchemeIso R X).inv.hom.hom ≫ d := by
    rw [coordinateScheme_inv (R := R) Y, coordinateScheme_inv (R := R) X]
    exact congrArg (fun u => u.hom.hom) ((affineCounit R).inv.naturality f.hom)
  let s := Spec.mapMulEquiv (R := R) (S := Coordinate R Y) (T := S)
  apply WithConv.toConv_injective
  apply s.injective
  calc
    _ = (x ≫ (finiteForget R).map f) ≫ (coordinateSchemeIso R Y).inv.hom.hom :=
      coordinate_point_recovers R Y S _
    _ = (x ≫ (coordinateSchemeIso R X).inv.hom.hom) ≫ d := by
      rw [Category.assoc, hn, Category.assoc]
    _ = _ := by
      rw [← coordinate_point_recovers R X S x]
      apply Over.OverMorphism.ext
      exact (Spec.map_comp (CommRingCat.ofHom b.toRingHom)
        (CommRingCat.ofHom (coordinatePointAt R X S x).ofConv.toRingHom)).symm

private theorem coordinateEquiv_spec (S : Type) [CommRing S] [Algebra R S]
    (x : AlgebraTest R S ⟶ D.group.levels.obj n) :
    (coordinateEquiv D n S x).ofConv =
      (coordinatePointAt R (dualLevel p R G n) S
        (x ≫ (finiteForget R).map (D.finiteIso n).hom)).ofConv.comp
        (toBialgHom (dualCoordinateIso R (finiteLevel p R G n)).inv).toAlgHom := by
  let s := Spec.mapMulEquiv (R := R) (S := Coordinate R (dualLevel p R G n)) (T := S)
  exact congrArg (fun y => (s.symm y).ofConv.comp
    (toBialgHom (dualCoordinateIso R (finiteLevel p R G n)).inv).toAlgHom)
    (Category.assoc x ((finiteForget R).map (D.finiteIso n).hom)
      (coordinateSchemeIso R (dualLevel p R G n)).inv.hom.hom).symm

private abbrev dualArrow (m : ℕ) (h : n ≤ m) :=
  dualAugmentedMap R (Coordinate R (finiteLevel p R G n)) (Coordinate R (finiteLevel p R G m))
    (toBialgHom (coordinateMap R (finiteLevel p R G m) (finiteDivisionBetween (G := G) n m h)))

private theorem coordinates_transition (m : ℕ) (h : n ≤ m) (S : Type) [CommRing S] [Algebra R S]
    (x : AlgebraTest R S ⟶ D.group.levels.obj n) :
    (coordinateEquiv D m S (x ≫ D.group.levels.map (homOfLE h))).ofConv =
      (coordinateEquiv D n S x).ofConv.comp (dualArrow (G := G) n m h).map := by
  let t := finiteDivisionBetween (G := G) n m h
  let v := dualTransition p R G n m h
  have hd := (finiteForget R).congr_map (D.inclusions n m h)
  simp only [Functor.map_comp] at hd
  change D.group.levels.map (homOfLE h) ≫ (finiteForget R).map (D.finiteIso m).hom =
    (finiteForget R).map (D.finiteIso n).hom ≫ (finiteForget R).map v at hd
  rw [coordinateEquiv_spec, coordinateEquiv_spec, Category.assoc, hd, ← Category.assoc]
  refine (congrArg (fun z => AlgHom.comp z (toBialgHom
    (dualCoordinateIso R (finiteLevel p R G m)).inv).toAlgHom)
    (coordinatePointAt_post v S (x ≫ (finiteForget R).map (D.finiteIso n).hom))).trans ?_
  let e := FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebraCartierDualNatIso R
  have hc := e.inv.naturality t
  let u := (coordinatePointAt R (dualLevel p R G n) S
    (x ≫ (finiteForget R).map (D.finiteIso n).hom)).ofConv
  exact congrArg (fun a ↦ u.comp (toBialgHom a).toAlgHom) hc.symm

private theorem pointOfLinear_comp {B : AugmentedAlgebra R} (u : AugmentedMap R B A)
    (f : A.cotangent R →ₗ[R] M) :
    (pointOfLinear (C := C) A f).comp u.map = pointOfLinear B (f.comp (u.cotangent R)) := by
  apply AlgHom.ext
  intro x
  have h := DFunLike.congr_fun u.augmentation x
  change A.augmentation (u.map x) = B.augmentation x at h
  apply TrivSqZeroExt.ext
  · exact congrArg (algebraMap R C) h
  · apply congrArg f
    apply congrArg (A.ideal R).toCotangent
    apply Subtype.ext
    change u.map x - algebraMap R _ (A.augmentation (u.map x)) =
      u.map (x - algebraMap R _ (B.augmentation x))
    rw [map_sub, u.map.commutes, h]

private theorem finitePoint_transition (m : ℕ) (h : n ≤ m) (T : Test p R)
    (f : DualFiniteCotangent p R G n →ₗ[R] T.module) :
    Additive.toMul (infinitesimalPoint (C := T.algebra) D n f) ≫ D.group.levels.map (homOfLE h) =
      Additive.toMul (infinitesimalPoint (C := T.algebra) D m
        (f.comp (finiteCotangentTransition p R G n m h))) := by
  apply (coordinateEquiv D m (Extension p R T)).injective
  apply WithConv.ext
  erw [coordinates_transition D n m h, infinitesimalPoint_coords (C := T.algebra),
    infinitesimalPoint_coords (C := T.algebra)]
  exact pointOfLinear_comp (C := T.algebra) _ _ f

open PDivisibleFiniteTangentModels PDivisiblePointFunctors

private abbrev formalEval := Functor.whiskerRight (PDivisibleLieModels.evaluation p R D.group)
  CommGrpCat.toAddCommGrp

private theorem inclusion_point (T : Test p R) (f : DualFiniteCotangent p R G n →ₗ[R] T.module) :
    (kernel.ι (formalEval D)).app T ((tangentInclusion p R D.group n).app T
      ((finiteHom D n).app T (ModuleCat.ofHom f))) =
        (extensionInclusion p R D.group n).app T (infinitesimalPoint (C := T.algebra) D n f) := by
  have h : finiteHom D n ≫ tangentInclusion p R D.group n ≫ kernel.ι (formalEval D) =
      finitePointMap D n ≫ extensionInclusion p R D.group n := by
    simp only [tangentInclusion, kernel.map, kernel.lift_ι, ← Category.assoc, finiteHom]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h T) (ModuleCat.ofHom f)

private theorem inclusion_transition (m : ℕ) (h : n ≤ m) (T : Test p R)
    (f : DualFiniteCotangent p R G n →ₗ[R] T.module) :
    (tangentInclusion p R D.group m).app T ((finiteHom D m).app T
      (ModuleCat.ofHom (f.comp (finiteCotangentTransition p R G n m h)))) =
      (tangentInclusion p R D.group n).app T ((finiteHom D n).app T (ModuleCat.ofHom f)) := by
  apply (AddCommGrpCat.mono_iff_injective ((kernel.ι (formalEval D)).app T)).mp inferInstance
  rw [inclusion_point, inclusion_point]
  apply Additive.ext
  let x := Additive.toMul (infinitesimalPoint (C := T.algebra) D n f)
  have w := colimit.w (pointTower (p := p) (S := Spec (.of R)) D.group) (homOfLE h)
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app w (op (extensionScheme p R T))) x
  change (levelInclusion (p := p) (S := Spec (.of R)) D.group m).app _
    (Additive.toMul (infinitesimalPoint (C := T.algebra) D m _)) = _
  exact (congrArg ((levelInclusion (p := p) (S := Spec (.of R)) D.group m).app
    (op (extensionScheme p R T))) (finitePoint_transition D n m h T f).symm).trans e

variable (L : LieModel p R D.group)

private def finiteToLie : cotangentFunctor p R (ModuleCat.of R (DualFiniteCotangent p R G n)) ⟶
    cotangentFunctor p R L.cotangent :=
  finiteHom D n ≫ tangentInclusion p R D.group n ≫ L.representation.inv

private def cotangentProjection : L.cotangent →ₗ[R] DualFiniteCotangent p R G n :=
  representingMap (finiteToLie D n L) n (finiteAnnihilated D n)

private theorem projection_transition (m : ℕ) (h : n ≤ m) :
    (finiteCotangentTransition p R G n m h).comp (cotangentProjection D m L) =
      cotangentProjection D n L := by
  let W := ModuleCat.of R (DualFiniteCotangent p R G n)
  let T := universalTest W n (finiteAnnihilated D n)
  let q := finiteCotangentTransition p R G n m h
  have eq := inclusion_transition D n m h T (LinearMap.id : W →ₗ[R] W)
  have he : (finiteToLie D m L).app T (ModuleCat.ofHom q) =
      (finiteToLie D n L).app T (ModuleCat.ofHom (LinearMap.id : W →ₗ[R] W)) :=
    congrArg (L.representation.inv.app T) eq
  have hs := representingMap_all (finiteToLie D m L) m (finiteAnnihilated D m) T q
  exact congrArg ModuleCat.Hom.hom (hs.symm.trans he)

-- The finite cotangents are killed by powers of p, so the comparison uses only nilpotent tests,
-- not completeness of the base. Keep the completeness hypothesis of the original statement.
/-- The formal cotangent module of a $p$-divisible group and its finite Cartier cotangents: let $p$
be a prime, $R$ a $p$-adically complete ring, $G$ a $p$-divisible group over $R$ with a Cartier dual
tower $D$, and $L$ a Lie model of $D$: a finite projective module $\omega$ representing the tangent
functor of $D$ on square-zero $p$-nilpotent tests (`LieModel`). Then for every $n$ there are an
identification, normalized on coordinates, of the tangent functor of the $n$-th level of $D$ with
the functor represented by $\omega_n$, the augmentation ideal modulo its square of the Cartier dual
of the $n$-th level of $G$, and maps $\omega \to \omega_n$ compatible with the tangent inclusions
and with the transition maps (`CotangentBridge`). -/
public def formalCartierCotangentBridge
    (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    [IsAdicComplete (Ideal.span {(p : R)}) R]
    (G : PDivisibleGroup (Spec (.of R)) p) (D : CartierDualTower p R G)
    (L : LieModel p R D.group) : CotangentBridge p R G D L where
  finite := fun n ↦ finiteIso D n
  finite_origin n T f x := by
    rw [← coordinateEquiv_finite]
    change ((coordinateEquiv D n _ (finiteTangentPoint p R G D n T
      ((finiteHom D n).app T (ModuleCat.ofHom f)))).ofConv x.val).snd = _
    rw [finiteHom_point, infinitesimalPoint_coords (C := T.algebra)]
    exact congrArg f (cotangentPart_of_mem _ x)
  projection := fun n ↦ cotangentProjection D n L
  tangent_normalization n T f := by
    have h := representingMap_all (finiteToLie D n L) n (finiteAnnihilated D n) T f
    change L.representation.hom.app T (ModuleCat.ofHom (f.comp (cotangentProjection D n L))) = _
    refine (congrArg (L.representation.hom.app T) h.symm).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app L.representation.inv_hom_id T)
      ((tangentInclusion p R D.group n).app T ((finiteHom D n).app T (ModuleCat.ofHom f)))
  transitions := fun n m h ↦ projection_transition D n L m h

-- The wanted signature retains the adic completeness assumption.
attribute [nolint unusedArguments]
  WantedExt.AlgebraicGeometry.PDivisibleHodgeTateRealization.formalCartierCotangentBridge

end WantedExt.AlgebraicGeometry.PDivisibleHodgeTateRealization
