/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.PiTensorSimultaneousKernelQuotientLayers
public import MathlibExt.LinearAlgebra.TensorProduct.PiBijectiveRelationTensorCoherence

/-!
# Coherence of original simultaneous tensor-kernel quotient layers

Actual identity and composed index bijections preserve the same simultaneous
kernel submodules and their quotient layers inside the original coefficient-range
tensor quotient. Native representative characteristics reduce all coherence to
the existing tensor reindex isomorphisms. No flatness or infinite tensor/Pi
interchange hypothesis appears.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient

universe uR uI uK uH uJ vM vP vN

variable {R : Type uR} [CommRing R] {I : Type uI} {K : Type uK} {H : Type uH}
  {J : Type uJ} {M : Type vM} [AddCommGroup M] [Module R M]
  {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Identity reindexing retains the actual simultaneous original tensor kernel.**
For Aᵢ,xⱼᵢ,M, the identity ambient tensor quotient isomorphism restricts
to the identity on ⋂ⱼker(Tⱼ). The original kernel subtype and coefficient
carrier are retained, including empty or infinite operator families.

Source: derived here.
-/
theorem piReindexTensorSimultaneousKernelIso_refl
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i)) :
    piReindexTensorSimultaneousKernelIso (M := M) (Equiv.refl I) A x =
      LinearEquiv.refl R (⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker) := by
  apply LinearEquiv.ext
  intro q
  apply Subtype.ext
  simp only [piReindexTensorSimultaneousKernelIso_value, piReindexTensorQuotientIso_refl]
  rfl

/-- **Actual tensor simultaneous-kernel transport respects original bijection composition.**
For e:K≃I,f:H≃K,A,x,M, the two native restrictions compose to the
restriction for f;e. Its ambient equality is the existing original tensor
quotient composition law, and the original simultaneous kernel subtype is unchanged.

Source: derived here.
-/
theorem piReindexTensorSimultaneousKernelIso_trans (e : K ≃ I) (f : H ≃ K)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i)) :
    (piReindexTensorSimultaneousKernelIso (M := M) e A x).trans
      (piReindexTensorSimultaneousKernelIso (M := M) f (fun k => A (e k))
        (fun j k => x j (e k))) =
      piReindexTensorSimultaneousKernelIso (M := M) (f.trans e) A x := by
  apply LinearEquiv.ext
  intro q
  apply Subtype.ext
  simp only [LinearEquiv.trans_apply, piReindexTensorSimultaneousKernelIso_value]
  simpa only [LinearEquiv.trans_apply] using congrArg
    (fun c => c (q : (M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))))
    (piReindexTensorQuotientIso_trans (M := M) e f A)

/-- **Actual identity transport retains the original quotient by the simultaneous tensor kernel.**
For A,x,M, the original layer Q_M/⋂ⱼker(Tⱼ) has identity reindex map.
Native representative extensionality and the original tensor quotient identity
law prove this equality without erasing either original quotient relation.

Source: derived here.
-/
theorem piReindexTensorSimultaneousKernelQuotientIso_refl
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i)) :
    piReindexTensorSimultaneousKernelQuotientIso (M := M) (Equiv.refl I) A x =
      LinearEquiv.refl R (((M ⊗[R] (∀ i, N i)) ⧸
        TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) ⧸
          (⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker)) := by
  apply LinearEquiv.ext
  intro q
  obtain ⟨z, rfl⟩ := (⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker).mkQ_surjective q
  simp only [piReindexTensorSimultaneousKernelQuotientIso_mk, piReindexTensorQuotientIso_refl]
  rfl

/-- **Actual quotient layers by tensor simultaneous kernels respect composed bijections.**
For e,f,A,x,M, the image of the class of q under two layer transports is
the class of the actual ambient composite reindex map applied to q. The
existing tensor quotient coherence gives the direct map for f;e on the same layers.

Source: derived here.
-/
theorem piReindexTensorSimultaneousKernelQuotientIso_trans (e : K ≃ I) (f : H ≃ K)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i)) :
    (piReindexTensorSimultaneousKernelQuotientIso (M := M) e A x).trans
      (piReindexTensorSimultaneousKernelQuotientIso (M := M) f (fun k => A (e k))
        (fun j k => x j (e k))) =
      piReindexTensorSimultaneousKernelQuotientIso (M := M) (f.trans e) A x := by
  apply LinearEquiv.ext
  intro q
  obtain ⟨z, rfl⟩ := (⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker).mkQ_surjective q
  simp only [LinearEquiv.trans_apply, piReindexTensorSimultaneousKernelQuotientIso_mk]
  exact congrArg Submodule.Quotient.mk
    (congrArg (fun c => c z) (piReindexTensorQuotientIso_trans (M := M) e f A))

/-- **Actual simultaneous tensor-kernel transport reflects original zero elements.**
For q in the original simultaneous kernel, its transport under e is zero iff
q is zero. The native restriction isomorphism and its actual inverse give
reflection without requiring kernel flatness or a zero kernel conclusion.

Source: derived here.
-/
theorem piReindexTensorSimultaneousKernelIso_eq_zero_iff (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i))
    (q : ⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker) :
    piReindexTensorSimultaneousKernelIso (M := M) e A x q = 0 ↔ q = 0 :=
  (piReindexTensorSimultaneousKernelIso (M := M) e A x).map_eq_zero_iff

end MathlibExt.PiRelationReindex
