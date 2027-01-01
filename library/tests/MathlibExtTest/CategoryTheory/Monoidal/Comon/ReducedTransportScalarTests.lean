/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Monoidal.Comon.ReconstructionTransport
public import MathlibExt.CategoryTheory.Monoidal.Comon.ReducedPrimitiveTransport
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Split reduction and primitive kernels under scalar extension

The raw noncounital module is ℤ with coproduct δ(1)=2(1⊗1).
Extension to ZMod6 transports its reconstructed coaugmentation and split reduction.
The original coproduct kernel is zero, while the target has the independently formed
primitive3. Thus split-counit comparison remains invertible even when the selected
primitive-kernel comparison is not.

A separate zero-coproduct fixture earns preservation of the selected zero kernel and
uses the native primitive comparison isomorphism. Its actual coefficient2 and3 maps
provide nonzero and annihilation controls. No desired comparison result is an input.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct ComonObj

namespace MathlibExtTest.ReducedTransportScalar

private abbrev C := ModuleCat.{0} ℤ
private abbrev R := ZMod 6
private abbrev D := ModuleCat.{0} R
private abbrev scalar : ℤ →+* R := Int.castRingHom R
local instance scalarAlgebra : Algebra ℤ R := scalar.toAlgebra
local instance (priority := 2000) scalarSMul : SMul ℤ R := scalarAlgebra.toSMul
local instance (priority := 2000) scalarModule : Module ℤ R := Algebra.toModule
local instance scalarTower : IsScalarTower ℤ R R := IsScalarTower.right

private abbrev F : C ⥤ D := ModuleCat.extendScalars scalar

local instance scalarExtensionAdditive : F.Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    change (f.hom + g.hom).baseChange R = f.hom.baseChange R + g.hom.baseChange R
    exact LinearMap.baseChange_add f.hom g.hom

private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev eZ := TensorProduct.rid ℤ ℤ

private def delta (n : ℤ) : Z ⟶ Z ⊗ Z := ModuleCat.ofHom (n • eZ.symm.toLinearMap)
private lemma delta_apply (n x : ℤ) : (delta n).hom x = n • (x ⊗ₜ[ℤ] (1 : ℤ)) := rfl

private def raw (n : ℤ) : ComonObj.Noncounital C :=
  ⟨{ V := Z, str := delta n }, by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let d : ℤ →ₗ[ℤ] (ℤ ⊗[ℤ] ℤ) := n • eZ.symm.toLinearMap
    have hd (a : ℤ) : d a = n • (a ⊗ₜ[ℤ] (1 : ℤ)) := rfl
    change TensorProduct.map (LinearMap.id : ℤ →ₗ[ℤ] ℤ) d (d (show ℤ from x)) =
      (TensorProduct.assoc ℤ ℤ ℤ ℤ)
        (TensorProduct.map d (LinearMap.id : ℤ →ₗ[ℤ] ℤ) (d (show ℤ from x)))
    simp only [hd, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.smul_tmul', smul_smul]
    let a : ℤ := x
    let t : ℤ ⊗[ℤ] ℤ := (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)
    have ht : ((n • (1 : ℤ)) ⊗ₜ[ℤ] (1 : ℤ)) = n • t :=
      (TensorProduct.smul_tmul' n (1 : ℤ) (1 : ℤ)).symm
    have hAssoc : (TensorProduct.assoc ℤ ℤ ℤ ℤ)
        ((((n * n) • a) ⊗ₜ[ℤ] (1 : ℤ)) ⊗ₜ[ℤ] (1 : ℤ)) =
      ((n * n) • a) ⊗ₜ[ℤ] t :=
      TensorProduct.assoc_tmul (R := ℤ) ((n * n) • a) (1 : ℤ) (1 : ℤ)
    change (n • a) ⊗ₜ[ℤ] ((n • (1 : ℤ)) ⊗ₜ[ℤ] (1 : ℤ)) =
      (TensorProduct.assoc ℤ ℤ ℤ ℤ)
        ((((n * n) • a) ⊗ₜ[ℤ] (1 : ℤ)) ⊗ₜ[ℤ] (1 : ℤ))
    exact (congrArg (fun w : ℤ ⊗[ℤ] ℤ => (n • a) ⊗ₜ[ℤ] w) ht).trans
      ((TensorProduct.smul_tmul_smul n n a t).trans hAssoc.symm)⟩

private abbrev B := raw 2
private abbrev A := ComonObj.Reconstruction.carrier B
private instance : ComonObj A := ComonObj.Reconstruction.comonObj B
attribute [local instance] ComonObj.instTensorUnit
private abbrev η := ComonObj.Reconstruction.coaug B
private instance : IsComonHom η := ComonObj.Reconstruction.coaugIsComonHom B
private abbrev inclusion := ComonObj.Reconstruction.inclusion B
private abbrev projection := ComonObj.Reconstruction.projection B
private abbrev imageB := ComonObj.Noncounital.transportObj F B
private abbrev imageA := F.obj A
private instance : ComonObj imageA := Functor.obj.instComonObj A F
private abbrev imageη := ComonObj.primitivePoint F η
private instance : IsComonHom imageη := by infer_instance
private abbrev targetA := ComonObj.Reconstruction.carrier imageB
private instance : ComonObj targetA := ComonObj.Reconstruction.comonObj imageB
private abbrev targetη := ComonObj.Reconstruction.coaug imageB
private instance : IsComonHom targetη := ComonObj.Reconstruction.coaugIsComonHom imageB

private def ringCoordinate : F.obj Z ≃ₗ[R] R := TensorProduct.AlgebraTensorModule.rid ℤ R R
private def generator : F.obj Z := (1 : R) ⊗ₜ[ℤ] (1 : ℤ)
private def targetThree : F.obj Z := (3 : R) ⊗ₜ[ℤ] (1 : ℤ)

private lemma ringCoordinate_tmul (r : R) :
    ringCoordinate (r ⊗ₜ[ℤ] (1 : ℤ)) = r := by
  change TensorProduct.AlgebraTensorModule.rid ℤ R R (r ⊗ₜ[ℤ] (1 : ℤ)) = r
  refine (TensorProduct.AlgebraTensorModule.rid_tmul (A := R) (1 : ℤ) r).trans ?_
  change algebraMap ℤ R 1 * r = r
  rw [map_one, one_mul]

private lemma generator_value : ringCoordinate generator = (1 : R) := ringCoordinate_tmul 1

private lemma three_value : ringCoordinate targetThree = (3 : R) := ringCoordinate_tmul 3

private lemma delta_injective : Mono (delta 2) := by
  apply (ModuleCat.mono_iff_injective (delta 2)).2
  intro x y h
  change (delta 2).hom (show ℤ from x) = (delta 2).hom (show ℤ from y) at h
  have eval (a : ℤ) : eZ ((delta 2).hom a) = 2 * a := by
    have hRead : eZ (a ⊗ₜ[ℤ] (1 : ℤ)) = a :=
      (TensorProduct.rid_tmul (R := ℤ) a (1 : ℤ)).trans (one_smul ℤ a)
    calc
      eZ ((delta 2).hom a) = eZ ((2 : ℤ) • (a ⊗ₜ[ℤ] (1 : ℤ))) :=
        congrArg (fun t : ℤ ⊗[ℤ] ℤ => eZ t) (delta_apply 2 a)
      _ = (2 : ℤ) • eZ (a ⊗ₜ[ℤ] (1 : ℤ)) := eZ.map_smul (2 : ℤ) _
      _ = (2 : ℤ) • a := congrArg (fun k : ℤ => (2 : ℤ) • k) hRead
      _ = 2 * a := smul_eq_mul _ _
  have hv : (2 : ℤ) * x = 2 * y :=
    (eval x).symm.trans
      ((congrArg (fun a : ℤ ⊗[ℤ] ℤ => eZ a) h).trans (eval y))
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hv

private lemma source_delta_kernel_zero : IsZero (kernel (delta 2)) := by
  let _ : Mono (delta 2) := delta_injective
  exact isZero_kernel_of_mono _

private lemma image_delta_value (r : R) :
    (ComonObj.Noncounital.comul imageB).hom (r ⊗ₜ[ℤ] (1 : ℤ)) =
      (2 * r) • (generator ⊗ₜ[R] generator) := by
  change (Functor.OplaxMonoidal.δ F Z Z).hom
    ((F.map (delta 2)).hom (r ⊗ₜ[ℤ] (1 : ℤ))) = _
  change (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ R ℤ ℤ)
    (r ⊗ₜ[ℤ] ((delta 2).hom (1 : ℤ))) = _
  let t : ℤ ⊗[ℤ] ℤ := (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)
  have hd : (delta 2).hom (1 : ℤ) = t + t := (delta_apply 2 1).trans (two_smul ℤ t)
  have hTensor : r ⊗ₜ[ℤ] ((delta 2).hom (1 : ℤ)) = (r * 2) ⊗ₜ[ℤ] t := by
    calc
      _ = r ⊗ₜ[ℤ] (t + t) :=
        congrArg (fun k : ℤ ⊗[ℤ] ℤ => r ⊗ₜ[ℤ] k) hd
      _ = (r ⊗ₜ[ℤ] t) + (r ⊗ₜ[ℤ] t) := TensorProduct.tmul_add _ _ _
      _ = (r * 2) ⊗ₜ[ℤ] t := by rw [mul_two, TensorProduct.add_tmul]
  rw [hTensor]
  change (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ R ℤ ℤ)
    ((r * 2) ⊗ₜ[ℤ] ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) = _
  rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
  let z : F.obj Z := (r * 2) ⊗ₜ[ℤ] (1 : ℤ)
  let g : F.obj Z := generator
  have h : z = (r * 2) • g := by
    change (r * 2) ⊗ₜ[ℤ] (1 : ℤ) = ((r * 2) * 1) ⊗ₜ[ℤ] (1 : ℤ)
    rw [mul_one]
  change z ⊗ₜ[R] g = (2 * r) • (g ⊗ₜ[R] g)
  calc
    z ⊗ₜ[R] g = ((r * 2) • g) ⊗ₜ[R] g :=
      congrArg (fun k : F.obj Z => k ⊗ₜ[R] g) h
    _ = (r * 2) • (g ⊗ₜ[R] g) :=
      (TensorProduct.smul_tmul' (R := R) (r * 2) g g).symm
    _ = (2 * r) • (g ⊗ₜ[R] g) :=
      congrArg (fun k : R => k • (g ⊗ₜ[R] g)) (mul_comm r 2)

private lemma target_three_delta_zero :
    (ComonObj.Noncounital.comul imageB).hom targetThree = 0 := by
  have h : (2 : R) * 3 = 0 := by decide
  exact (image_delta_value (3 : R)).trans
    ((congrArg (fun n : R => n • (generator ⊗ₜ[R] generator)) h).trans (zero_smul _ _))

private abbrev transport := ComonObj.Reconstruction.carrierTransportIso F B
private instance : IsComonHom transport.hom where
  hom_counit := ComonObj.Reconstruction.carrierTransportIso_counit F B
  hom_comul := ComonObj.Reconstruction.carrierTransportIso_comul F B

private lemma transport_point : imageη ≫ transport.hom = targetη :=
  ComonObj.Reconstruction.coaug_transport F B

private lemma target_inclusion_equation :
    ComonObj.Reconstruction.inclusion imageB ≫
        ComonObj.primitiveEquation targetA targetη =
      ComonObj.Noncounital.comul imageB ≫
        (ComonObj.Reconstruction.inclusion imageB ⊗ₘ
          ComonObj.Reconstruction.inclusion imageB) := by
  let e := ComonObj.Reconstruction.reducedCarrierIso imageB
  let i := ComonObj.Reduction.inclusion targetA
  calc
    _ = (e.inv ≫ i) ≫ ComonObj.primitiveEquation targetA targetη := by
      rw [ComonObj.Reconstruction.reducedCarrierIso_inv_inclusion]
    _ = e.inv ≫ (ComonObj.Reduction.comul targetA targetη ≫ (i ⊗ₘ i)) := by
      rw [Category.assoc, ComonObj.Reduction.inclusion_primitive]
    _ = (e.inv ≫ ComonObj.Reduction.comul targetA targetη) ≫ (i ⊗ₘ i) :=
      (Category.assoc _ _ _).symm
    _ = (ComonObj.Noncounital.comul imageB ≫ (e.inv ⊗ₘ e.inv)) ≫ (i ⊗ₘ i) := by
      rw [ComonObj.Reconstruction.reducedCarrierIso_inv_comul]
    _ = _ := by
      simp only [Category.assoc, tensorHom_comp_tensorHom]
      have hi : e.inv ≫ i = ComonObj.Reconstruction.inclusion imageB :=
        ComonObj.Reconstruction.reducedCarrierIso_inv_inclusion imageB
      exact congrArg (fun k : ComonObj.Noncounital.carrier imageB ⟶ targetA =>
        ComonObj.Noncounital.comul imageB ≫ (k ⊗ₘ k)) hi

private def threeSpan : (𝟙_ D) ⟶ F.obj Z := by
  letI : Module R (F.obj Z) := (F.obj Z).isModule
  exact ModuleCat.ofHom (X := 𝟙_ D) (Y := F.obj Z)
    (LinearMap.toSpanSingleton R (F.obj Z) targetThree)

private lemma threeSpan_apply (r : R) : threeSpan.hom r = r • targetThree := rfl

private lemma threeSpan_comul : threeSpan ≫ ComonObj.Noncounital.comul imageB = 0 := by
  let d : F.obj Z ⟶ F.obj Z ⊗ F.obj Z := ComonObj.Noncounital.comul imageB
  have hd : d.hom targetThree = 0 := target_three_delta_zero
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  let a : R := r
  change d.hom (threeSpan.hom a) = 0
  calc
    _ = d.hom (a • targetThree) :=
      congrArg (fun k : F.obj Z => d.hom k) (threeSpan_apply a)
    _ = a • d.hom targetThree := d.hom.map_smul a targetThree
    _ = a • 0 := congrArg (fun k : F.obj Z ⊗ F.obj Z => a • k) hd
    _ = 0 := smul_zero _

private def imageInclusion : F.obj Z ⟶ imageA := F.map inclusion
private def targetInclusion : F.obj Z ⟶ targetA := ComonObj.Reconstruction.inclusion imageB
private def targetProjection : targetA ⟶ F.obj Z := ComonObj.Reconstruction.projection imageB

private lemma imageInclusion_transport : imageInclusion ≫ transport.hom = targetInclusion :=
  ComonObj.Reconstruction.image_inclusion_transport F B

private lemma targetInclusion_projection : targetInclusion ≫ targetProjection = 𝟙 (F.obj Z) :=
  ComonObj.Reconstruction.inclusion_projection imageB

/-- This source map is formed from the raw scalar tensor and image inclusion. -/
private abbrev rawImageThree := threeSpan ≫ F.map inclusion

private lemma rawImageThree_primitive :
    rawImageThree ≫ ComonObj.primitiveEquation imageA imageη = 0 := by
  apply (cancel_mono (transport.hom ⊗ₘ transport.hom)).mp
  rw [Category.assoc,
    ComonObj.primitiveEquation_naturality imageη targetη transport.hom transport_point]
  let d : F.obj Z ⟶ F.obj Z ⊗ F.obj Z := ComonObj.Noncounital.comul imageB
  let q := ComonObj.primitiveEquation targetA targetη
  have hEq : targetInclusion ≫ q = d ≫ (targetInclusion ⊗ₘ targetInclusion) :=
    target_inclusion_equation
  have h : imageInclusion ≫ transport.hom ≫ q =
      d ≫ (targetInclusion ⊗ₘ targetInclusion) :=
    (Category.assoc imageInclusion transport.hom q).symm.trans
      ((congrArg (fun k : F.obj Z ⟶ targetA => k ≫ q) imageInclusion_transport).trans hEq)
  change (threeSpan ≫ imageInclusion) ≫ transport.hom ≫ q =
    0 ≫ (transport.hom ⊗ₘ transport.hom)
  rw [Category.assoc, h, ← Category.assoc, (show threeSpan ≫ d = 0 from threeSpan_comul)] <;>
    simp only [zero_comp]

private abbrev imageEquation := ComonObj.primitiveEquation imageA imageη
private abbrev imagePrimitive := ComonObj.primitives imageA imageη
private def primitiveThreeMap : (𝟙_ D) ⟶ imagePrimitive :=
  kernel.lift imageEquation rawImageThree rawImageThree_primitive
private def primitiveThree : imagePrimitive := primitiveThreeMap.hom (1 : R)
private def imagePrimitiveInclusion : imagePrimitive ⟶ imageA := kernel.ι imageEquation
private abbrev primitiveCoordinate : imagePrimitive ⟶ F.obj Z :=
  imagePrimitiveInclusion ≫ transport.hom ≫ targetProjection

private lemma primitiveThreeMap_coordinate : primitiveThreeMap ≫ primitiveCoordinate =
    threeSpan := by
  have hi : primitiveThreeMap ≫ imagePrimitiveInclusion = threeSpan ≫ imageInclusion :=
    kernel.lift_ι _ _ _
  change primitiveThreeMap ≫ imagePrimitiveInclusion ≫ transport.hom ≫ targetProjection = threeSpan
  calc
    _ = (primitiveThreeMap ≫ imagePrimitiveInclusion) ≫ transport.hom ≫ targetProjection :=
      (Category.assoc _ _ _).symm
    _ = (threeSpan ≫ imageInclusion) ≫ transport.hom ≫ targetProjection :=
      congrArg (fun k : 𝟙_ D ⟶ imageA => k ≫ transport.hom ≫ targetProjection) hi
    _ = threeSpan ≫ imageInclusion ≫ transport.hom ≫ targetProjection := Category.assoc _ _ _
    _ = threeSpan ≫ 𝟙 (F.obj Z) := by
      rw [← Category.assoc imageInclusion transport.hom targetProjection,
        imageInclusion_transport, targetInclusion_projection]
    _ = threeSpan := Category.comp_id threeSpan

private lemma primitiveThree_value : ringCoordinate (primitiveCoordinate.hom primitiveThree) =
    (3 : R) := by
  have h := ConcreteCategory.congr_hom primitiveThreeMap_coordinate (1 : R)
  change primitiveCoordinate.hom primitiveThree = threeSpan.hom (1 : R) at h
  rw [h]
  rw [threeSpan_apply, one_smul, three_value]

private lemma source_reduced_comul_mono : Mono (ComonObj.Reduction.comul A η) := by
  let e : ComonObj.Reduction.reduced A ≅ Z := ComonObj.Reconstruction.reducedCarrierIso B
  let t := tensorIso e.symm e.symm
  have h : ComonObj.Reduction.comul A η = e.hom ≫ delta 2 ≫ t.hom := by
    apply (cancel_epi e.inv).mp
    rw [Iso.inv_hom_id_assoc]
    exact ComonObj.Reconstruction.reducedCarrierIso_inv_comul B
  let _ : Mono (delta 2) := delta_injective
  have hMono : Mono (e.hom ≫ delta 2 ≫ t.hom) := inferInstance
  exact h.symm ▸ hMono

private lemma source_primitives_zero : IsZero (ComonObj.primitives A η) := by
  let _ : Mono (ComonObj.Reduction.comul A η) := source_reduced_comul_mono
  exact (isZero_kernel_of_mono (ComonObj.Reduction.comul A η)).of_iso
    (ComonObj.Reduction.primitiveIso A η)

private lemma image_source_primitives_zero : IsZero (F.obj (ComonObj.primitives A η)) := by
  let P := ComonObj.primitives A η
  have h : (𝟙 P) = (0 : P ⟶ P) := source_primitives_zero.eq_zero_of_src (𝟙 P)
  apply (IsZero.iff_id_eq_zero _).2
  exact (F.map_id P).symm.trans
    ((congrArg (fun k : P ⟶ P => F.map k) h).trans (F.map_zero P P))

private lemma comparison_zero : ComonObj.primitiveComparison F A η = 0 :=
  image_source_primitives_zero.eq_zero_of_src _

private def reductionThree : F.obj (ComonObj.Reduction.reduced A) :=
  (F.map (ComonObj.Reconstruction.reducedCarrierIso B).inv).hom targetThree
private abbrev reductionCoordinate : ComonObj.Reduction.reduced imageA ⟶ F.obj Z :=
  ComonObj.Reduction.inclusion imageA ≫ transport.hom ≫
    ComonObj.Reconstruction.projection imageB

private lemma reduction_three_value :
    ringCoordinate (reductionCoordinate.hom
      ((ComonObj.Reduction.comparisonIso F A η).hom.hom reductionThree)) = 3 := by
  have h : F.map (ComonObj.Reconstruction.reducedCarrierIso B).inv ≫
      (ComonObj.Reduction.comparisonIso F A η).hom ≫ reductionCoordinate =
        𝟙 (F.obj Z) := by
    let e : ComonObj.Reduction.reduced A ≅ Z := ComonObj.Reconstruction.reducedCarrierIso B
    let a : F.obj Z ⟶ F.obj (ComonObj.Reduction.reduced A) := F.map e.inv
    let c := ComonObj.Reduction.comparison F A
    let i := ComonObj.Reduction.inclusion imageA
    let j := F.map (ComonObj.Reduction.inclusion A)
    let p := targetProjection
    have hc : c ≫ i = j := ComonObj.Reduction.comparison_inclusion F A
    have hSource : e.inv ≫ ComonObj.Reduction.inclusion A = inclusion :=
      ComonObj.Reconstruction.reducedCarrierIso_inv_inclusion B
    have ha : a ≫ j = imageInclusion :=
      (F.map_comp e.inv (ComonObj.Reduction.inclusion A)).symm.trans
        (congrArg (fun k : Z ⟶ A => F.map k) hSource)
    have hRead : c ≫ reductionCoordinate = j ≫ transport.hom ≫ p := by
      change c ≫ i ≫ transport.hom ≫ p = j ≫ transport.hom ≫ p
      exact (Category.assoc c i (transport.hom ≫ p)).symm.trans
        (congrArg (fun k : F.obj (ComonObj.Reduction.reduced A) ⟶ imageA =>
          k ≫ transport.hom ≫ p) hc)
    change a ≫ c ≫ reductionCoordinate = 𝟙 (F.obj Z)
    calc
      _ = a ≫ (j ≫ transport.hom ≫ p) :=
        congrArg (fun k : F.obj (ComonObj.Reduction.reduced A) ⟶ F.obj Z => a ≫ k) hRead
      _ = (a ≫ j) ≫ transport.hom ≫ p := (Category.assoc a j (transport.hom ≫ p)).symm
      _ = imageInclusion ≫ transport.hom ≫ p :=
        congrArg (fun k : F.obj Z ⟶ imageA => k ≫ transport.hom ≫ p) ha
      _ = (imageInclusion ≫ transport.hom) ≫ p :=
        (Category.assoc imageInclusion transport.hom p).symm
      _ = targetInclusion ≫ p :=
        congrArg (fun k : F.obj Z ⟶ targetA => k ≫ p) imageInclusion_transport
      _ = 𝟙 (F.obj Z) := targetInclusion_projection
  have hv := congrArg (fun k : F.obj Z ⟶ F.obj Z => k.hom targetThree) h
  change reductionCoordinate.hom
    ((ComonObj.Reduction.comparisonIso F A η).hom.hom reductionThree) = targetThree at hv
  rw [hv, three_value]

/-- The independent scalar tensor survives the split-counit comparison. -/
example : IsIso (ComonObj.Reduction.comparison F A) ∧
    ringCoordinate (reductionCoordinate.hom
      ((ComonObj.Reduction.comparisonIso F A η).hom.hom reductionThree)) = 3 := by
  exact ⟨by change IsIso (ComonObj.Reduction.comparisonIso F A η).hom; infer_instance,
    reduction_three_value⟩

/-- The source primitive kernel is zero; the target primitive has coordinate3. -/
example : IsZero (kernel (delta 2)) ∧ IsZero (ComonObj.primitives A η) ∧
    ringCoordinate (primitiveCoordinate.hom primitiveThree) = 3 ∧ primitiveThree ≠ 0 := by
  refine ⟨source_delta_kernel_zero, source_primitives_zero, primitiveThree_value, ?_⟩
  intro h
  have hv := primitiveThree_value
  rw [h, map_zero, map_zero] at hv
  exact (show (0 : R) ≠ 3 by decide) hv

/-- Native primitive comparison cannot hit the independently lifted target point. -/
example : ¬ ∃ p : F.obj (ComonObj.primitives A η),
    (ComonObj.primitiveComparison F A η).hom p = primitiveThree := by
  rintro ⟨p, hp⟩
  have h : primitiveThree = 0 := by
    rw [comparison_zero] at hp
    exact hp.symm
  have hv := primitiveThree_value
  rw [h, map_zero, map_zero] at hv
  exact (show (0 : R) ≠ 3 by decide) hv

/-- Failure of primitive comparison is a genuine failure of selected-kernel preservation. -/
example : ¬ IsIso (ComonObj.primitiveComparison F A η) ∧
    ¬ PreservesLimit (parallelPair (ComonObj.primitiveEquation A η) 0) F := by
  have hni : ¬ IsIso (ComonObj.primitiveComparison F A η) := by
    intro h
    let _ : IsIso (ComonObj.primitiveComparison F A η) := h
    have ht := image_source_primitives_zero.of_iso
      (asIso (ComonObj.primitiveComparison F A η)).symm
    have hz : primitiveThree = 0 := by
      have hi := ConcreteCategory.congr_hom (ht.eq_zero_of_src (𝟙 imagePrimitive)) primitiveThree
      exact hi
    have hv := primitiveThree_value
    rw [hz, map_zero, map_zero] at hv
    exact (show (0 : R) ≠ 3 by decide) hv
  refine ⟨hni, ?_⟩
  intro hp
  let _ : PreservesLimit (parallelPair (ComonObj.primitiveEquation A η) 0) F := hp
  exact hni (ComonObj.primitiveComparison_isIso F A η)

/-- Reconstruction preserves the actual unit and raw second-summand coordinates. -/
example : (transport.hom ≫ ComonObj.Reconstruction.counit imageB).hom
      (imageη.hom (1 : R)) = 1 ∧
    ringCoordinate ((transport.hom ≫ ComonObj.Reconstruction.projection imageB).hom
      ((F.map inclusion).hom generator)) = 1 := by
  constructor
  · have h := congrArg (fun k : 𝟙_ D ⟶ targetA => k.hom (1 : R)) transport_point
    change transport.hom.hom (imageη.hom 1) = targetη.hom 1 at h
    change (ComonObj.Reconstruction.counit imageB).hom
      (transport.hom.hom (imageη.hom 1)) = 1
    rw [h]
    exact ConcreteCategory.congr_hom (ComonObj.Reconstruction.coaug_counit imageB) (1 : R)
  · have h := congrArg (fun k : F.obj Z ⟶ targetA => k.hom generator) imageInclusion_transport
    change transport.hom.hom ((F.map inclusion).hom generator) =
      (ComonObj.Reconstruction.inclusion imageB).hom generator at h
    change ringCoordinate ((ComonObj.Reconstruction.projection imageB).hom
      (transport.hom.hom ((F.map inclusion).hom generator))) = 1
    rw [h]
    have hp := ConcreteCategory.congr_hom
      (ComonObj.Reconstruction.inclusion_projection imageB) generator
    change (ComonObj.Reconstruction.projection imageB).hom
      ((ComonObj.Reconstruction.inclusion imageB).hom generator) = generator at hp
    rw [hp, generator_value]

namespace ZeroCoproduct

private abbrev B₀ := raw 0
private abbrev A₀ := ComonObj.Reconstruction.carrier B₀
local instance : ComonObj A₀ := ComonObj.Reconstruction.comonObj B₀
private abbrev η₀ := ComonObj.Reconstruction.coaug B₀
local instance : IsComonHom η₀ := ComonObj.Reconstruction.coaugIsComonHom B₀
private abbrev ι₀ : Z ⟶ A₀ := ComonObj.Reconstruction.inclusion B₀
private abbrev imageA₀ := F.obj A₀
local instance : ComonObj imageA₀ := Functor.obj.instComonObj A₀ F
private abbrev imageη₀ := ComonObj.primitivePoint F η₀
local instance : IsComonHom imageη₀ := by infer_instance
private abbrev equation₀ := ComonObj.primitiveEquation A₀ η₀
private abbrev imageEquation₀ := ComonObj.primitiveEquation imageA₀ imageη₀
private abbrev P₀ := ComonObj.primitives A₀ η₀
private abbrev imageP₀ := ComonObj.primitives imageA₀ imageη₀
private abbrev e₀ := ComonObj.Reconstruction.reducedCarrierIso B₀
private abbrev transport₀ := ComonObj.Reconstruction.carrierTransportIso F B₀
private abbrev imageB₀ := ComonObj.Noncounital.transportObj F B₀

private lemma delta_zero : delta 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (0 : ℤ) • (x ⊗ₜ[ℤ] (1 : ℤ)) = 0
  exact zero_smul _ _

private lemma reduced_comul_zero : ComonObj.Reduction.comul A₀ η₀ = 0 := by
  apply (cancel_epi e₀.inv).mp
  rw [ComonObj.Reconstruction.reducedCarrierIso_inv_comul]
  change delta 0 ≫ (e₀.inv ⊗ₘ e₀.inv) = e₀.inv ≫ 0
  simp only [delta_zero, zero_comp, comp_zero]
  rfl

local instance reducedKernelPreserved :
    PreservesLimit (parallelPair (ComonObj.Reduction.comul A₀ η₀) 0) F :=
  preservesKernel_zero' F _ reduced_comul_zero

local instance primitiveKernelPreserved : PreservesLimit (parallelPair equation₀ 0) F :=
  ComonObj.Reduction.preservesPrimitiveKernel_of_preservesReduced F A₀ η₀

private lemma inclusion_primitive_zero : ι₀ ≫ equation₀ = 0 := by
  let a : Z ⟶ ComonObj.Reduction.reduced A₀ := e₀.inv
  let i := ComonObj.Reduction.inclusion A₀
  have ha : a ≫ i = ι₀ := ComonObj.Reconstruction.reducedCarrierIso_inv_inclusion B₀
  have hEq : i ≫ equation₀ = 0 :=
    (ComonObj.Reduction.inclusion_primitive A₀ η₀).trans
      ((congrArg (fun k : ComonObj.Reduction.reduced A₀ ⟶
          ComonObj.Reduction.reduced A₀ ⊗ ComonObj.Reduction.reduced A₀ => k ≫ (i ⊗ₘ i))
          reduced_comul_zero).trans (by simp only [zero_comp]))
  calc
    ι₀ ≫ equation₀ = (a ≫ i) ≫ equation₀ :=
      congrArg (fun k : Z ⟶ A₀ => k ≫ equation₀) ha.symm
    _ = a ≫ (i ≫ equation₀) := Category.assoc a i equation₀
    _ = a ≫ 0 := congrArg (fun k : ComonObj.Reduction.reduced A₀ ⟶ A₀ ⊗ A₀ => a ≫ k) hEq
    _ = 0 := by simp only [comp_zero]

private def rawPrimitiveLift : Z ⟶ P₀ := kernel.lift equation₀ ι₀ inclusion_primitive_zero
private def sourcePoint : F.obj P₀ := (F.map rawPrimitiveLift).hom generator
private def imageRawLift : F.obj Z ⟶ imageP₀ :=
  kernel.lift imageEquation₀ (F.map ι₀) (by
    let a : F.obj Z ⟶ imageA₀ := F.map ι₀
    let q := F.map equation₀
    let δ := Functor.OplaxMonoidal.δ F A₀ A₀
    have hEq : q ≫ δ = imageEquation₀ := ComonObj.primitiveEquation_transport F A₀ η₀
    have ha : a ≫ q = 0 :=
      (F.map_comp ι₀ equation₀).symm.trans
        ((congrArg (fun k : Z ⟶ A₀ ⊗ A₀ => F.map k) inclusion_primitive_zero).trans
          (F.map_zero Z (A₀ ⊗ A₀)))
    change a ≫ imageEquation₀ = 0
    calc
      _ = a ≫ (q ≫ δ) := congrArg (fun k : imageA₀ ⟶ imageA₀ ⊗ imageA₀ => a ≫ k) hEq.symm
      _ = (a ≫ q) ≫ δ := (Category.assoc a q δ).symm
      _ = 0 ≫ δ := congrArg (fun k : F.obj Z ⟶ F.obj (A₀ ⊗ A₀) => k ≫ δ) ha
      _ = 0 := by simp only [zero_comp])
private def imagePoint : imageP₀ := imageRawLift.hom generator
private def primitiveInclusion₀ : P₀ ⟶ A₀ := kernel.ι equation₀
private def imagePrimitiveInclusion₀ : imageP₀ ⟶ imageA₀ := kernel.ι imageEquation₀
private def imageInclusion₀ : F.obj Z ⟶ imageA₀ := F.map ι₀
private def imageProjection₀ : imageA₀ ⟶ F.obj Z :=
  F.map (ComonObj.Reconstruction.projection B₀)

private instance : Mono primitiveInclusion₀ := by
  change Mono (kernel.ι equation₀)
  infer_instance

private instance : Mono imagePrimitiveInclusion₀ := by
  change Mono (kernel.ι imageEquation₀)
  infer_instance

private lemma rawPrimitiveLift_inclusion : rawPrimitiveLift ≫ primitiveInclusion₀ = ι₀ :=
  kernel.lift_ι _ _ _

private lemma imageRawLift_inclusion : imageRawLift ≫ imagePrimitiveInclusion₀ = imageInclusion₀ :=
  kernel.lift_ι _ _ _

private abbrev imageCoordinate : imageP₀ ⟶ F.obj Z :=
  imagePrimitiveInclusion₀ ≫ imageProjection₀

private lemma imageRawLift_coordinate : imageRawLift ≫ imageCoordinate = 𝟙 (F.obj Z) := by
  have hp : imageInclusion₀ ≫ imageProjection₀ = 𝟙 (F.obj Z) :=
    (F.map_comp ι₀ (ComonObj.Reconstruction.projection B₀)).symm.trans
      ((congrArg (fun k : Z ⟶ Z => F.map k)
        (ComonObj.Reconstruction.inclusion_projection B₀)).trans (F.map_id Z))
  change imageRawLift ≫ imagePrimitiveInclusion₀ ≫ imageProjection₀ = 𝟙 (F.obj Z)
  calc
    _ = (imageRawLift ≫ imagePrimitiveInclusion₀) ≫ imageProjection₀ :=
      (Category.assoc _ _ _).symm
    _ = imageInclusion₀ ≫ imageProjection₀ :=
      congrArg (fun k : F.obj Z ⟶ imageA₀ => k ≫ imageProjection₀) imageRawLift_inclusion
    _ = 𝟙 (F.obj Z) := hp

private lemma comparison_rawLift :
    F.map rawPrimitiveLift ≫ ComonObj.primitiveComparison F A₀ η₀ = imageRawLift := by
  let c := ComonObj.primitiveComparison F A₀ η₀
  have hc : c ≫ imagePrimitiveInclusion₀ = F.map primitiveInclusion₀ :=
    ComonObj.primitiveComparison_ι F A₀ η₀
  apply (cancel_mono imagePrimitiveInclusion₀).mp
  change (F.map rawPrimitiveLift ≫ c) ≫ imagePrimitiveInclusion₀ =
    imageRawLift ≫ imagePrimitiveInclusion₀
  calc
    _ = F.map rawPrimitiveLift ≫ (c ≫ imagePrimitiveInclusion₀) := Category.assoc _ _ _
    _ = F.map rawPrimitiveLift ≫ F.map primitiveInclusion₀ :=
      congrArg (fun k : F.obj P₀ ⟶ imageA₀ => F.map rawPrimitiveLift ≫ k) hc
    _ = F.map (rawPrimitiveLift ≫ primitiveInclusion₀) := (F.map_comp _ _).symm
    _ = imageInclusion₀ := congrArg (fun k : Z ⟶ A₀ => F.map k) rawPrimitiveLift_inclusion
    _ = imageRawLift ≫ imagePrimitiveInclusion₀ := imageRawLift_inclusion.symm

private lemma comparison_sourcePoint :
    (ComonObj.primitiveComparison F A₀ η₀).hom sourcePoint = imagePoint := by
  exact ConcreteCategory.congr_hom comparison_rawLift generator

private lemma imagePoint_value : ringCoordinate (imageCoordinate.hom imagePoint) = 1 := by
  have h := ConcreteCategory.congr_hom imageRawLift_coordinate generator
  change imageCoordinate.hom imagePoint = generator at h
  rw [h, generator_value]

private def coefficient (n : ℤ) : Z ⟶ Z :=
  ModuleCat.ofHom (n • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

private def coefficientNoncounital (n : ℤ) : B₀ ⟶ B₀ :=
  ObjectProperty.homMk
    { f := coefficient n
      h := by
        change delta 0 ≫ (coefficient n ⊗ₘ coefficient n) = coefficient n ≫ delta 0
        rw [delta_zero, zero_comp, comp_zero] }

private abbrev reconstructedMap (n : ℤ) :=
  ComonObj.Reconstruction.map (coefficientNoncounital n)
local instance (n : ℤ) : IsComonHom (reconstructedMap n) := by infer_instance
private abbrev primitiveMap (n : ℤ) :=
  ComonObj.primitivesMap η₀ η₀ (reconstructedMap n)
    (ComonObj.Reconstruction.coaug_map (coefficientNoncounital n))
local instance (n : ℤ) : IsComonHom (F.map (reconstructedMap n)) := by infer_instance
private abbrev imagePrimitiveMap (n : ℤ) :=
  ComonObj.primitivesMap imageη₀ imageη₀ (F.map (reconstructedMap n))
    (ComonObj.primitivePoint_naturality F η₀ η₀ (reconstructedMap n)
      (ComonObj.Reconstruction.coaug_map (coefficientNoncounital n)))

private lemma inclusion_coefficient (n : ℤ) :
    ι₀ ≫ reconstructedMap n = coefficient n ≫ ι₀ :=
  ComonObj.Reconstruction.inclusion_map (coefficientNoncounital n)

private lemma imageInclusion_coefficient (n : ℤ) :
    imageInclusion₀ ≫ F.map (reconstructedMap n) = F.map (coefficient n) ≫ imageInclusion₀ :=
  (F.map_comp ι₀ (reconstructedMap n)).symm.trans
    ((congrArg (fun k : Z ⟶ A₀ => F.map k) (inclusion_coefficient n)).trans
      (F.map_comp (coefficient n) ι₀))

private lemma rawLift_coefficient (n : ℤ) :
    rawPrimitiveLift ≫ primitiveMap n = coefficient n ≫ rawPrimitiveLift := by
  let i := primitiveInclusion₀
  let m := primitiveMap n
  let g := reconstructedMap n
  have hm : m ≫ i = i ≫ g :=
    ComonObj.primitivesMap_ι η₀ η₀ g (ComonObj.Reconstruction.coaug_map (coefficientNoncounital n))
  apply (cancel_mono primitiveInclusion₀).mp
  change (rawPrimitiveLift ≫ m) ≫ i = (coefficient n ≫ rawPrimitiveLift) ≫ i
  calc
    _ = rawPrimitiveLift ≫ (m ≫ i) := Category.assoc _ _ _
    _ = rawPrimitiveLift ≫ (i ≫ g) := congrArg (fun k : P₀ ⟶ A₀ => rawPrimitiveLift ≫ k) hm
    _ = (rawPrimitiveLift ≫ i) ≫ g := (Category.assoc _ _ _).symm
    _ = ι₀ ≫ g := congrArg (fun k : Z ⟶ A₀ => k ≫ g) rawPrimitiveLift_inclusion
    _ = coefficient n ≫ ι₀ := inclusion_coefficient n
    _ = coefficient n ≫ (rawPrimitiveLift ≫ i) :=
      congrArg (fun k : Z ⟶ A₀ => coefficient n ≫ k) rawPrimitiveLift_inclusion.symm
    _ = (coefficient n ≫ rawPrimitiveLift) ≫ i := (Category.assoc _ _ _).symm

private lemma imageRawLift_coefficient (n : ℤ) :
    imageRawLift ≫ imagePrimitiveMap n = F.map (coefficient n) ≫ imageRawLift := by
  let i := imagePrimitiveInclusion₀
  let m := imagePrimitiveMap n
  let g := F.map (reconstructedMap n)
  let f := F.map (coefficient n)
  have hm : m ≫ i = i ≫ g :=
    ComonObj.primitivesMap_ι imageη₀ imageη₀ g
      (ComonObj.primitivePoint_naturality F η₀ η₀ (reconstructedMap n)
        (ComonObj.Reconstruction.coaug_map (coefficientNoncounital n)))
  apply (cancel_mono imagePrimitiveInclusion₀).mp
  change (imageRawLift ≫ m) ≫ i = (f ≫ imageRawLift) ≫ i
  calc
    _ = imageRawLift ≫ (m ≫ i) := Category.assoc _ _ _
    _ = imageRawLift ≫ (i ≫ g) :=
      congrArg (fun k : imageP₀ ⟶ imageA₀ => imageRawLift ≫ k) hm
    _ = (imageRawLift ≫ i) ≫ g := (Category.assoc _ _ _).symm
    _ = imageInclusion₀ ≫ g :=
      congrArg (fun k : F.obj Z ⟶ imageA₀ => k ≫ g) imageRawLift_inclusion
    _ = f ≫ imageInclusion₀ := imageInclusion_coefficient n
    _ = f ≫ (imageRawLift ≫ i) :=
      congrArg (fun k : F.obj Z ⟶ imageA₀ => f ≫ k) imageRawLift_inclusion.symm
    _ = (f ≫ imageRawLift) ≫ i := (Category.assoc _ _ _).symm

private lemma coefficient_map (n : ℤ) :
    F.map (coefficient n) = n • (𝟙 (F.obj Z)) := by
  change F.map (n • (𝟙 Z)) = _
  rw [Functor.map_zsmul, F.map_id]

private lemma coefficient_coordinate (n : ℤ) (z : F.obj Z) :
    ringCoordinate ((F.map (coefficient n)).hom z) = (n : R) * ringCoordinate z := by
  have h := ConcreteCategory.congr_hom (coefficient_map n) z
  change (F.map (coefficient n)).hom z = n • z at h
  rw [h, map_zsmul, zsmul_eq_mul]

private lemma coefficient_value (n : ℤ) (r : R) :
    ringCoordinate ((F.map (coefficient n)).hom (r ⊗ₜ[ℤ] (1 : ℤ))) = (n : R) * r := by
  let z : F.obj Z := r ⊗ₜ[ℤ] (1 : ℤ)
  change ringCoordinate ((F.map (coefficient n)).hom z) = (n : R) * r
  exact (coefficient_coordinate n z).trans
    (congrArg (fun a : R => (n : R) * a) (ringCoordinate_tmul r))

private lemma image_map_value (n : ℤ) :
    ringCoordinate (imageCoordinate.hom ((imagePrimitiveMap n).hom imagePoint)) = (n : R) := by
  have h : imageRawLift ≫ imagePrimitiveMap n ≫ imageCoordinate = F.map (coefficient n) := by
    rw [← Category.assoc, imageRawLift_coefficient, Category.assoc,
      imageRawLift_coordinate, Category.comp_id]
  have hv := ConcreteCategory.congr_hom h generator
  change imageCoordinate.hom ((imagePrimitiveMap n).hom imagePoint) =
    (F.map (coefficient n)).hom generator at hv
  rw [hv]
  exact (coefficient_value n 1).trans (mul_one _)

private lemma raw_complement :
    ComonObj.Reconstruction.projection B₀ ≫ ι₀ =
      𝟙 A₀ - ComonObj.Reconstruction.counit B₀ ≫ η₀ := by
  change (biprod.snd : A₀ ⟶ Z) ≫ biprod.inr = 𝟙 A₀ - biprod.fst ≫ biprod.inl
  apply biprod.hom_ext'
  · simp only [Preadditive.comp_sub, Category.comp_id, Category.assoc,
      biprod.inl_snd_assoc, biprod.inl_fst_assoc, Category.id_comp, zero_comp, sub_self]
  · simp only [Preadditive.comp_sub, Category.comp_id, Category.assoc,
      biprod.inr_snd_assoc, biprod.inr_fst_assoc, Category.id_comp, zero_comp, sub_zero]

private def rawPrimitiveIso : Z ≅ P₀ where
  hom := rawPrimitiveLift
  inv := primitiveInclusion₀ ≫ ComonObj.Reconstruction.projection B₀
  hom_inv_id := by
    let p : A₀ ⟶ Z := ComonObj.Reconstruction.projection B₀
    change rawPrimitiveLift ≫ primitiveInclusion₀ ≫ p = 𝟙 Z
    exact (Category.assoc rawPrimitiveLift primitiveInclusion₀ p).symm.trans
      ((congrArg (fun k : Z ⟶ A₀ => k ≫ p) rawPrimitiveLift_inclusion).trans
        (ComonObj.Reconstruction.inclusion_projection B₀))
  inv_hom_id := by
    let i := primitiveInclusion₀
    let p : A₀ ⟶ Z := ComonObj.Reconstruction.projection B₀
    let q := ComonObj.Reconstruction.counit B₀
    have hCounit : i ≫ q = 0 := ComonObj.Reduction.primitiveKernel_counit A₀ η₀
    have hComplement : i ≫ (p ≫ ι₀) = i := by
      change i ≫ (ComonObj.Reconstruction.projection B₀ ≫ ι₀) = i
      rw [raw_complement, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hCounit,
        zero_comp, sub_zero]
    apply (cancel_mono primitiveInclusion₀).mp
    change ((i ≫ p) ≫ rawPrimitiveLift) ≫ i = 𝟙 P₀ ≫ i
    calc
      _ = (i ≫ p) ≫ (rawPrimitiveLift ≫ i) := Category.assoc _ _ _
      _ = (i ≫ p) ≫ ι₀ :=
        congrArg (fun k : Z ⟶ A₀ => (i ≫ p) ≫ k) rawPrimitiveLift_inclusion
      _ = i ≫ (p ≫ ι₀) := Category.assoc i p ι₀
      _ = i := hComplement
      _ = 𝟙 P₀ ≫ i := (Category.id_comp i).symm

private lemma coordinate_injective : Function.Injective imageCoordinate.hom := by
  let _ : IsIso rawPrimitiveLift := by
    change IsIso rawPrimitiveIso.hom
    infer_instance
  have he : IsIso imageRawLift := by
    rw [← comparison_rawLift]
    have hc : IsIso (ComonObj.primitiveComparison F A₀ η₀) :=
      ComonObj.primitiveComparison_isIso F A₀ η₀
    let _ := hc
    infer_instance
  let _ := he
  have hinv : imageCoordinate = (asIso imageRawLift).inv := by
    apply (cancel_epi imageRawLift).mp
    change imageRawLift ≫ imageCoordinate = imageRawLift ≫ (asIso imageRawLift).inv
    exact imageRawLift_coordinate.trans (asIso imageRawLift).hom_inv_id.symm
  rw [hinv]
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

/-- Zero reduced coproduct earns both selected preservation descriptions and the native Iso. -/
example : PreservesLimit (parallelPair equation₀ 0) F ∧
    (ComonObj.Reduction.primitiveIsoViaReduced F A₀ η₀).hom =
      (ComonObj.primitiveIso F A₀ η₀).hom ∧
    ringCoordinate (imageCoordinate.hom ((ComonObj.primitiveIso F A₀ η₀).hom.hom
      sourcePoint)) = 1 := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [ComonObj.Reduction.primitiveIsoViaReduced_eq]
  · have hNat := ComonObj.primitiveIso_hom F A₀ η₀
    have hEval : (ComonObj.primitiveIso F A₀ η₀).hom.hom sourcePoint = imagePoint :=
      (congrArg (fun k : F.obj P₀ ⟶ imageP₀ => k.hom sourcePoint) hNat).trans
        comparison_sourcePoint
    rw [hEval, imagePoint_value]

/-- The raw unit coefficient becomes a nonzero2 under the actual primitive coefficient map. -/
example : ringCoordinate (imageCoordinate.hom ((imagePrimitiveMap 2).hom imagePoint)) = 2 ∧
    (imagePrimitiveMap 2).hom imagePoint ≠ 0 := by
  refine ⟨image_map_value 2, ?_⟩
  intro h
  have hv := image_map_value 2
  rw [h, map_zero, map_zero] at hv
  exact (show (0 : R) ≠ 2 by decide) hv

/-- Multiplication by3 annihilates that2, as an equality of primitive elements. -/
example : (imagePrimitiveMap 3).hom ((imagePrimitiveMap 2).hom imagePoint) = 0 := by
  apply coordinate_injective
  apply ringCoordinate.injective
  rw [map_zero, map_zero]
  have h := ConcreteCategory.congr_hom (imageRawLift_coefficient 2) generator
  change (imagePrimitiveMap 2).hom imagePoint =
    imageRawLift.hom ((F.map (coefficient 2)).hom generator) at h
  rw [h]
  let z : F.obj Z := (F.map (coefficient 2)).hom generator
  have h₃ : (imagePrimitiveMap 3).hom (imageRawLift.hom z) =
      imageRawLift.hom ((F.map (coefficient 3)).hom z) :=
    congrArg (fun k : F.obj Z ⟶ imageP₀ => k.hom z) (imageRawLift_coefficient 3)
  change ringCoordinate
    (imageCoordinate.hom ((imagePrimitiveMap 3).hom (imageRawLift.hom z))) = 0
  rw [h₃]
  let w : F.obj Z := (F.map (coefficient 3)).hom z
  have hp : imageCoordinate.hom (imageRawLift.hom w) = w :=
    congrArg (fun k : F.obj Z ⟶ F.obj Z => k.hom w) imageRawLift_coordinate
  change ringCoordinate (imageCoordinate.hom (imageRawLift.hom w)) = 0
  rw [hp]
  change ringCoordinate ((F.map (coefficient 3)).hom ((F.map (coefficient 2)).hom generator)) = 0
  rw [coefficient_coordinate, coefficient_coordinate, generator_value] <;> decide

/-- Coefficient transport fixes the actual coaugmentation and preserves the comparison square. -/
example : imageη₀ ≫ F.map (reconstructedMap 2) = imageη₀ ∧
    F.map (primitiveMap 2) ≫ (ComonObj.primitiveIso F A₀ η₀).hom =
      (ComonObj.primitiveIso F A₀ η₀).hom ≫ imagePrimitiveMap 2 := by
  constructor
  · exact ComonObj.primitivePoint_naturality F η₀ η₀ (reconstructedMap 2)
      (ComonObj.Reconstruction.coaug_map (coefficientNoncounital 2))
  · let e : F.obj P₀ ⟶ imageP₀ := (ComonObj.primitiveIso F A₀ η₀).hom
    let c := ComonObj.primitiveComparison F A₀ η₀
    let f := F.map (primitiveMap 2)
    let g := imagePrimitiveMap 2
    have he : e = c := ComonObj.primitiveIso_hom F A₀ η₀
    have hc : f ≫ c = c ≫ g :=
      ComonObj.primitiveComparison_naturality F η₀ η₀ (reconstructedMap 2)
        (ComonObj.Reconstruction.coaug_map (coefficientNoncounital 2))
    change f ≫ e = e ≫ g
    exact (congrArg (fun k : F.obj P₀ ⟶ imageP₀ => f ≫ k) he).trans
      (hc.trans (congrArg (fun k : F.obj P₀ ⟶ imageP₀ => k ≫ g) he.symm))

/-- Both raw reconstruction routes have scalar coordinate2, with a retained unit coordinate1. -/
example : ringCoordinate
      ((ComonObj.Reconstruction.projection imageB₀).hom
        (transport₀.hom.hom ((F.map (reconstructedMap 2)).hom ((F.map ι₀).hom generator)))) = 2 ∧
    imageη₀ ≫ F.map (reconstructedMap 3) = imageη₀ ∧
    F.map (reconstructedMap 2) ≫ transport₀.hom = transport₀.hom ≫
      ComonObj.Reconstruction.map (ComonObj.Noncounital.transportMap F
        (coefficientNoncounital 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · let t : F.obj Z ⟶ ComonObj.Reconstruction.carrier imageB₀ :=
      ComonObj.Reconstruction.inclusion imageB₀
    let p : ComonObj.Reconstruction.carrier imageB₀ ⟶ F.obj Z :=
      ComonObj.Reconstruction.projection imageB₀
    let c := F.map (coefficient 2)
    let m := F.map (reconstructedMap 2)
    let e := transport₀.hom
    have hTransport : imageInclusion₀ ≫ e = t :=
      ComonObj.Reconstruction.image_inclusion_transport F B₀
    have hProjection : t ≫ p = 𝟙 (F.obj Z) :=
      ComonObj.Reconstruction.inclusion_projection imageB₀
    have h : imageInclusion₀ ≫ m ≫ e ≫ p = c := by
      calc
        _ = (imageInclusion₀ ≫ m) ≫ (e ≫ p) := (Category.assoc _ _ _).symm
        _ = (c ≫ imageInclusion₀) ≫ (e ≫ p) :=
          congrArg (fun k : F.obj Z ⟶ imageA₀ => k ≫ (e ≫ p)) (imageInclusion_coefficient 2)
        _ = c ≫ (imageInclusion₀ ≫ (e ≫ p)) := Category.assoc _ _ _
        _ = c ≫ ((imageInclusion₀ ≫ e) ≫ p) :=
          congrArg (fun k : F.obj Z ⟶ F.obj Z => c ≫ k) (Category.assoc _ _ _).symm
        _ = c ≫ (t ≫ p) :=
          congrArg (fun k : F.obj Z ⟶ ComonObj.Reconstruction.carrier imageB₀ =>
            c ≫ (k ≫ p)) hTransport
        _ = c ≫ 𝟙 _ := congrArg (fun k : F.obj Z ⟶ F.obj Z => c ≫ k) hProjection
        _ = c := Category.comp_id c
    have hv : p.hom (e.hom (m.hom (imageInclusion₀.hom generator))) = c.hom generator :=
      congrArg (fun k : F.obj Z ⟶ F.obj Z => k.hom generator) h
    change ringCoordinate (p.hom (e.hom (m.hom (imageInclusion₀.hom generator)))) = (2 : R)
    exact (congrArg ringCoordinate hv).trans ((coefficient_value 2 1).trans (mul_one _))
  · exact ComonObj.primitivePoint_naturality F η₀ η₀ (reconstructedMap 3)
      (ComonObj.Reconstruction.coaug_map (coefficientNoncounital 3))
  · exact ComonObj.Reconstruction.carrierTransportIso_naturality F
      (coefficientNoncounital 2)

end ZeroCoproduct

end MathlibExtTest.ReducedTransportScalar
