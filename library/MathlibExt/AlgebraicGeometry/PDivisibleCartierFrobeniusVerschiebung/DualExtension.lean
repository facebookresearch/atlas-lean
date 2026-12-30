/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.HopfAlgebra.FiniteDual.Basic
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Scalar extension of the finite convolution dual

For a homomorphism of commutative rings `R → S` and a commutative `R`-bialgebra `H` that is
finite projective as an `R`-module, `S ⊗[R] H^∨` is isomorphic as an `S`-bialgebra to the
convolution dual of `S ⊗[R] H`. Under this comparison `s ⊗ φ` evaluated at `t ⊗ h` is
`s * t` times the image in `S` of `φ h`. No basis of `H` or flatness of `S` is required.
-/

public section

open TensorProduct WithConv
open scoped TensorProduct Coalgebra

namespace MathlibExt.CartierFV

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
    (A : Type*) [AddCommGroup A] [Module R A]

private noncomputable def dualExtension : S ⊗[R] ConvolutionDual R A →ₗ[S]
    ConvolutionDual S (S ⊗[R] A) :=
  (WithConv.linearEquiv S _).symm.toLinearMap ∘ₗ
    (Module.Dual.baseChange S ∘ₗ (WithConv.linearEquiv R _).toLinearMap).liftBaseChange S

private theorem dualExtension_pair (s t : S) (φ : ConvolutionDual R A) (a : A) :
    (dualExtension (R := R) S A (s ⊗ₜ[R] φ)).ofConv (t ⊗ₜ[R] a) =
      s * (algebraMap R S (φ a) * t) := by
  change s * (φ.ofConv a • t) = _
  rw [Algebra.smul_def]

private theorem dualExtension_bijective [Module.Finite R A] [Module.Projective R A] :
    Function.Bijective (dualExtension (R := R) S A) := by
  let e₁ := (TensorProduct.comm R S (ConvolutionDual R A)).trans
    (TensorProduct.congr (WithConv.linearEquiv R _) (LinearEquiv.refl R S))
  let e₂ := e₁.trans (dualTensorHomEquiv R A S)
  let e₃ := (LinearMap.liftBaseChangeEquiv S (R := R) (M := A) (N := S)).trans
    (WithConv.linearEquiv S _).symm
  let e := e₂.toAddEquiv.trans e₃.toAddEquiv
  have h (z) : dualExtension (R := R) S A z = e z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul s φ =>
      apply WithConv.ext
      ext a
      change s * (φ.ofConv a • (1 : S)) = 1 * (φ.ofConv a • s)
      simp [Algebra.smul_def, mul_comm]
  exact (funext h) ▸ e.bijective

section Coalgebra

variable {C : Type*} [AddCommGroup C] [Module R C] [Coalgebra R C]

private noncomputable def extendRepr {a : C} {ι : Type*} (r : Coalgebra.Repr R a ι) :
    Coalgebra.Repr S ((1 : S) ⊗ₜ[R] a) ι where
  index := r.index
  left i := (1 : S) ⊗ₜ[R] r.left i
  right i := (1 : S) ⊗ₜ[R] r.right i
  eq := by simp [← r.eq, tmul_sum]

private theorem extension_one : dualExtension S C (1 : S ⊗[R] ConvolutionDual R C) = 1 := by
  apply WithConv.ext
  ext a
  change (dualExtension S C ((1 : S) ⊗ₜ[R] 1)).ofConv (1 ⊗ₜ[R] a) = _
  rw [dualExtension_pair]
  change 1 * (algebraMap R S (Coalgebra.counit a) * 1) =
    algebraMap S S (Coalgebra.counit (R := S) ((1 : S) ⊗ₜ[R] a))
  simp [Algebra.smul_def]

private theorem extension_mul (x y : S ⊗[R] ConvolutionDual R C) :
    dualExtension S C (x * y) = dualExtension S C x * dualExtension S C y := by
  apply LinearMap.map_mul_of_map_mul_tmul
  intro s t φ ψ
  apply WithConv.ext
  ext a
  let r := ℛ R a
  change (dualExtension S C ((s * t) ⊗ₜ[R] (φ * ψ))).ofConv (1 ⊗ₜ[R] a) =
    (dualExtension S C (s ⊗ₜ[R] φ) * dualExtension S C (t ⊗ₜ[R] ψ)) (1 ⊗ₜ[R] a)
  rw [dualExtension_pair, r.convMul_apply, (extendRepr S r).convMul_apply, map_sum, mul_one,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = (dualExtension S C (s ⊗ₜ[R] φ)).ofConv ((1 : S) ⊗ₜ[R] r.left i) *
    (dualExtension S C (t ⊗ₜ[R] ψ)).ofConv ((1 : S) ⊗ₜ[R] r.right i)
  rw [dualExtension_pair, dualExtension_pair, map_mul]
  simp only [mul_one]
  ac_rfl

private noncomputable def extensionAlg : S ⊗[R] ConvolutionDual R C →ₐ[S]
    ConvolutionDual S (S ⊗[R] C) :=
  AlgHom.ofLinearMap (dualExtension S C) (extension_one S) (extension_mul S)

private theorem extensionAlg_apply (z : S ⊗[R] ConvolutionDual R C) :
    extensionAlg S z = dualExtension S C z := rfl

end Coalgebra

section Bialgebra

variable (H : Type*) [CommRing H] [Bialgebra R H]
    [Module.Finite R H] [Module.Projective R H]

private theorem extension_counit :
    (Bialgebra.counitAlgHom S (ConvolutionDual S (S ⊗[R] H))).comp
      (extensionAlg (R := R) S (C := H)) =
      Bialgebra.counitAlgHom S (S ⊗[R] ConvolutionDual R H) := by
  ext φ
  change (dualExtension S H ((1 : S) ⊗ₜ[R] φ)).ofConv ((1 : S) ⊗ₜ[R] 1) = _
  rw [dualExtension_pair]
  change _ = Coalgebra.counit (R := S) ((1 : S) ⊗ₜ[R] φ)
  simp [Algebra.smul_def]

private theorem extension_comul :
    (Bialgebra.comulAlgHom S (ConvolutionDual S (S ⊗[R] H))).comp
      (extensionAlg (R := R) S (C := H)) =
      (Algebra.TensorProduct.map (extensionAlg (R := R) S (C := H))
        (extensionAlg (R := R) S (C := H))).comp
        (Bialgebra.comulAlgHom S (S ⊗[R] ConvolutionDual R H)) := by
  apply AlgHom.toLinearMap_injective
  refine (TensorProduct.isBaseChange R (ConvolutionDual R H) S).algHom_ext _ _ (fun φ => ?_)
  simp only [TensorProduct.mk_apply]
  apply (ConvolutionDual.dualDistribEquiv S (S ⊗[R] H)).injective
  apply TensorProduct.ext'
  intro x y
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
  | tmul s a =>
    induction y using TensorProduct.inductionOn with
    | add u v hu hv => simp only [tmul_add, map_add, hu, hv]
    | tmul t b =>
      let r := ℛ R φ
      have hr := (extendRepr S r).eq
      simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
        extensionAlg_apply]
      rw [ConvolutionDual.dualDistribEquiv_comul_apply, Algebra.TensorProduct.tmul_mul_tmul,
        dualExtension_pair, ← hr]
      have h := ConvolutionDual.dualDistribEquiv_comul_apply R H φ a b
      rw [← r.eq, map_sum, LinearMap.sum_apply] at h
      simp only [ConvolutionDual.dualDistribEquiv_tmul_apply] at h
      rw [← h, map_sum (algebraMap R S), Finset.sum_mul, one_mul]
      simp only [map_sum, LinearMap.sum_apply, Algebra.TensorProduct.map_tmul,
        ConvolutionDual.dualDistribEquiv_tmul_apply]
      apply Finset.sum_congr rfl
      intro i _
      change _ = (dualExtension S H ((1 : S) ⊗ₜ[R] r.left i)).ofConv (s ⊗ₜ[R] a) *
        (dualExtension S H ((1 : S) ⊗ₜ[R] r.right i)).ofConv (t ⊗ₜ[R] b)
      rw [dualExtension_pair, dualExtension_pair, map_mul]
      simp only [one_mul]
      ac_rfl

private noncomputable def bialgEquivOfLaws {B D : Type*} [Semiring B] [Semiring D]
    [Bialgebra S B] [Bialgebra S D] (u : B →ₐ[S] D) (hu : Function.Bijective u)
    (he : (Bialgebra.counitAlgHom S D).comp u = Bialgebra.counitAlgHom S B)
    (hd : (Bialgebra.comulAlgHom S D).comp u =
      (Algebra.TensorProduct.map u u).comp (Bialgebra.comulAlgHom S B)) : B ≃ₐc[S] D :=
  BialgEquiv.ofBijective (BialgHom.ofAlgHom u he hd.symm) hu

/-- For a finite projective bialgebra, the convolution dual commutes with base change. -/
noncomputable def dualBaseChange : S ⊗[R] ConvolutionDual R H ≃ₐc[S]
    ConvolutionDual S (S ⊗[R] H) :=
  bialgEquivOfLaws S (B := S ⊗[R] ConvolutionDual R H) (D := ConvolutionDual S (S ⊗[R] H))
    (extensionAlg (R := R) S (C := H)) (dualExtension_bijective (R := R) S H)
    (extension_counit (R := R) S H) (extension_comul (R := R) S H)

/-- Evaluation of the base-change comparison on pure tensors. -/
theorem dualBaseChange_tmul (s t : S) (φ : ConvolutionDual R H) (a : H) :
    (dualBaseChange (R := R) S H (s ⊗ₜ[R] φ)).ofConv (t ⊗ₜ[R] a) =
      s * (algebraMap R S (φ a) * t) := dualExtension_pair S H s t φ a

end Bialgebra

end MathlibExt.CartierFV
