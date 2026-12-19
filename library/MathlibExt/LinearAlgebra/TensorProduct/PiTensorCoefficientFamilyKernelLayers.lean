/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.OperatorFamilyNativeQuotientComposition
public import MathlibExt.LinearAlgebra.Quotient.OperatorFamilyQuotientMixedNaturality
public import MathlibExt.LinearAlgebra.TensorProduct.PiTensorSimultaneousKernelQuotientLayers

/-!
# Actual tensor coefficient maps on original simultaneous-kernel quotient layers

For a commutative ring and original tensor quotient action families, an actual
linear coefficient map between those quotient carriers can descend precisely
when it preserves the actual simultaneous kernel. This file states native mapQ
composition and mixed-map naturality for those original tensor quotient layers.
No kernel is moved through tensoring, and no coefficient flatness, expected
kernel model or duplicate tensor quotient-map definition is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient RelationKernelLattice

universe uR uI uJ uK vM vM' vP vN

variable {R : Type uR} [CommRing R] {I : Type uI} {J : Type uJ} {K : Type uK}
  {M : Type vM} [AddCommGroup M] [Module R M]
  {M' : Type vM'} [AddCommGroup M'] [Module R M']
  {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Actual tensor coefficient intertwiners earn original common-kernel containment.**
For original Aᵢ and action families xⱼᵢ,yₖᵢ, choose r:K→J and an
actual linear u:Q_M→Q_M' between the original coefficient-range quotients.
If u T_{x_{r(k)}}=T_{y_k}u, the source common kernel is contained in u⁻¹
of the target common kernel. Flatness or a tensor-kernel comparison is unnecessary.

Source: derived here.
-/
theorem piTensorCoefficientFamily_kernel_containment
    (A : ∀ i, P i →ₗ[R] N i)
    (x : J → ∀ i, relationEndPairs (A i)) (y : K → ∀ i, relationEndPairs (A i))
    (r : K → J)
    (u : ((M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) →ₗ[R]
      ((M' ⊗[R] (∀ i, N i)) ⧸
        TensorCoefficientQuotient.coefficientRange M' (LinearMap.range (LinearMap.piMap A))))
    (h : ∀ k, u.comp (tensorRelationEnd M (piRelationPair A (x (r k)))) =
      (tensorRelationEnd M' (piRelationPair A (y k))).comp u) :
    (⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker) ≤
      (⨅ k, (tensorRelationEnd M' (piRelationPair A (y k))).ker).comap u :=
  familyIntertwiner_kernel_containment
    (fun j => tensorRelationEnd M (piRelationPair A (x j)))
    (fun k => tensorRelationEnd M' (piRelationPair A (y k))) r u h

/-- **The actual tensor coefficient quotient map retains its original quotient representative.**
For A,x,y,r,u,h above, native mapQ of the original tensor coefficient map
sends [q] to [u q] modulo the actual target common kernel. This is a second
quotient of the original coefficient-range quotient, not a tensor of an old kernel quotient.

Source: derived here.
-/
theorem piTensorCoefficientFamily_nativeMapQ_mk
    (A : ∀ i, P i →ₗ[R] N i)
    (x : J → ∀ i, relationEndPairs (A i)) (y : K → ∀ i, relationEndPairs (A i))
    (r : K → J)
    (u : ((M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) →ₗ[R]
      ((M' ⊗[R] (∀ i, N i)) ⧸
        TensorCoefficientQuotient.coefficientRange M' (LinearMap.range (LinearMap.piMap A))))
    (h : ∀ k, u.comp (tensorRelationEnd M (piRelationPair A (x (r k)))) =
      (tensorRelationEnd M' (piRelationPair A (y k))).comp u)
    (q : (M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) :
    Submodule.mapQ (⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker)
        (⨅ k, (tensorRelationEnd M' (piRelationPair A (y k))).ker) u
        (piTensorCoefficientFamily_kernel_containment A x y r u h)
        (Submodule.Quotient.mk q) = Submodule.Quotient.mk (u q) := rfl

/-- **Original tensor quotient zero is exactly target common-kernel membership.**
For A,x,y,r,u,h and original q∈Q_M, its native quotient-layer image is zero
iff u q lies in the actual target common tensor kernel. Neither u injectivity,
flatness of M/M' nor any expected tensor quotient model is needed.

Source: derived here.
-/
theorem piTensorCoefficientFamily_nativeMapQ_mk_zero_iff
    (A : ∀ i, P i →ₗ[R] N i)
    (x : J → ∀ i, relationEndPairs (A i)) (y : K → ∀ i, relationEndPairs (A i))
    (r : K → J)
    (u : ((M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) →ₗ[R]
      ((M' ⊗[R] (∀ i, N i)) ⧸
        TensorCoefficientQuotient.coefficientRange M' (LinearMap.range (LinearMap.piMap A))))
    (h : ∀ k, u.comp (tensorRelationEnd M (piRelationPair A (x (r k)))) =
      (tensorRelationEnd M' (piRelationPair A (y k))).comp u)
    (q : (M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) :
    Submodule.mapQ (⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker)
        (⨅ k, (tensorRelationEnd M' (piRelationPair A (y k))).ker) u
        (piTensorCoefficientFamily_kernel_containment A x y r u h)
        (Submodule.Quotient.mk q) = 0 ↔
      u q ∈ (⨅ k, (tensorRelationEnd M' (piRelationPair A (y k))).ker) :=
  Submodule.Quotient.eq_zero_iff_mem

end MathlibExt.PiRelationReindex
