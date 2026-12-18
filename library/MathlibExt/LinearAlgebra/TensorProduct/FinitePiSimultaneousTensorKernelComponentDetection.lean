/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.PiTensorSimultaneousKernelQuotientLayers

/-!
# Component detection of actual simultaneous original tensor kernels

For finite factor index I and any operator index J, the existing finite tensor
quotient chart simultaneously detects every actual tensor relation action.
Membership in the common kernel is exactly membership of every original factor
class in every original factor-action kernel. This proves a genuine coordinate
criterion; it does not infer flatness or tensor an earlier simultaneous kernel.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient

universe uR uI uJ vM vP vN

variable {R : Type uR} [CommRing R] {I : Type uI} [Finite I] {J : Type uJ}
  {M : Type vM} [AddCommGroup M] [Module R M]
  {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Finite original component charts detect every simultaneous tensor kernel equation.**
For Aᵢ,xⱼᵢ,M and an original tensor quotient q, membership in
⋂ⱼker(T_{Φ(xⱼ)}) is equivalent to: for every i,j, the actual component
finitePiTensorQuotientChart(q)ᵢ belongs to ker(T_{xⱼᵢ}). Only I is finite;
J may be arbitrary or empty, and no coefficient flatness is assumed.

Source: derived here.
-/
theorem finitePiTensorSimultaneousKernel_component_iff
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i))
    (q : (M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) :
    q ∈ (⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker) ↔
      ∀ i j, finitePiTensorQuotientChart M A q i ∈ (tensorRelationEnd M (x j i)).ker := by
  rw [Submodule.mem_iInf]
  constructor
  · intro h i j
    have hs := LinearMap.congr_fun
      (finitePiTensorQuotientChart_action (M := M) A (x j)) q
    have hi := congrFun hs i
    have hz : tensorRelationEnd M (piRelationPair A (x j)) q = 0 := h j
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hz,
      map_zero, Pi.zero_apply, LinearMap.piMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply] using hi.symm
  · intro h j
    change tensorRelationEnd M (piRelationPair A (x j)) q = 0
    apply (finitePiTensorQuotientChart M A).injective
    funext i
    have hs := LinearMap.congr_fun
      (finitePiTensorQuotientChart_action (M := M) A (x j)) q
    have hi := congrFun hs i
    have hz : tensorRelationEnd M (x j i) (finitePiTensorQuotientChart M A q i) = 0 := h i j
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.piMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, hz, map_zero, Pi.zero_apply] using hi

/-- **Actual simultaneous tensor-kernel zero reflects precisely zero of every original component.**
For q in the original simultaneous kernel, q=0 iff every component of its
actual finite tensor quotient chart is zero. The chart is an earned native
isomorphism, so the coordinate detector retains original quotient classes and
uses no support proxy or expected simultaneous-kernel decomposition.

Source: derived here.
-/
theorem finitePiTensorSimultaneousKernel_eq_zero_iff_components
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i))
    (q : ⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker) :
    q = 0 ↔ ∀ i, finitePiTensorQuotientChart M A q i = 0 := by
  constructor
  · intro h i
    rw [h, Submodule.coe_zero, map_zero]
    rfl
  · intro h
    apply Subtype.ext
    apply (finitePiTensorQuotientChart M A).injective
    funext i
    simpa only [Submodule.coe_zero, map_zero, Pi.zero_apply] using h i

end MathlibExt.PiRelationReindex
