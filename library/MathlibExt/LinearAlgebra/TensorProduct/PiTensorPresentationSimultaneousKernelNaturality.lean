/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.PiTensorSimultaneousKernelQuotientLayers
public import MathlibExt.LinearAlgebra.TensorProduct.PiBijectiveRelationTensorKernelNaturality

/-!
# Actual tensor presentation maps on simultaneous kernel obstructions

For original component presentations and every actual coefficient intertwining
square, the existing tensorPresentationMap preserves the simultaneous kernels
of tensor relation actions. Native restriction retains the same original tensor
quotient representatives. Its reindexing naturality is earned from the existing
actual tensor presentation square, with no flatness or expected target-kernel model.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient ProductRelationCoefficient

universe uR uI uK uJ vM vP vQ vN vL

variable {R : Type uR} [CommRing R] {I : Type uI} {K : Type uK} {J : Type uJ}
  {M : Type vM} [AddCommGroup M] [Module R M]
  {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  {Q : I → Type vQ} [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)]
  {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  {L : I → Type vL} [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]

/-- **The actual tensor presentation map preserves every original simultaneous action kernel.**
For original Aᵢ,Bᵢ,fᵢ,gᵢ,hᵢ and xⱼᵢ,yⱼᵢ with all actual coefficient
squares hgⱼᵢ, the existing tensor quotient map sends q in ⋂ⱼker(Tₓⱼ) to
⋂ⱼker(Tᵧⱼ). Each membership uses the existing single-action tensor kernel
restriction; this concerns actual tensor quotient kernels, not tensoring old kernels.

Source: derived here.
-/
theorem piTensorPresentationMap_mem_simultaneousKernel
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : J → ∀ i, relationEndPairs (A i)) (y : J → ∀ i, relationEndPairs (B i))
    (hg : ∀ j i, (g i).comp (coefficientEnd (x j i)) =
      (coefficientEnd (y j i)).comp (g i))
    (q : (M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A)))
    (hq : q ∈ ⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker) :
    tensorPresentationMap M (LinearMap.piMap A) (LinearMap.piMap B)
        (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h) q ∈
      ⨅ j, (tensorRelationEnd M (piRelationPair B (y j))).ker := by
  rw [Submodule.mem_iInf] at hq ⊢
  intro j
  let z : (tensorRelationEnd M (piRelationPair A (x j))).ker := ⟨q, hq j⟩
  exact (tensorPresentationCoefficientKernelMap (M := M)
    (LinearMap.piMap A) (LinearMap.piMap B) (LinearMap.piMap f) (LinearMap.piMap g)
    (piPresentation_square A B f g h) (piRelationPair A (x j)) (piRelationPair B (y j))
    (piCoefficient_square A B g (x j) (y j) (hg j)) z).property

/-- **The actual tensor presentation has its earned simultaneous-kernel restriction.**
For the same original presentations and coefficient squares, native restrict
applies the existing tensorPresentationMap to the two actual simultaneous
kernel submodules. No target isomorphism, exactness or flatness is supplied.

Source: derived here.
-/
def piTensorPresentationSimultaneousKernelMap
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : J → ∀ i, relationEndPairs (A i)) (y : J → ∀ i, relationEndPairs (B i))
    (hg : ∀ j i, (g i).comp (coefficientEnd (x j i)) =
      (coefficientEnd (y j i)).comp (g i)) :
    (⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker) →ₗ[R]
      (⨅ j, (tensorRelationEnd M (piRelationPair B (y j))).ker) :=
  (tensorPresentationMap M (LinearMap.piMap A) (LinearMap.piMap B)
    (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h)).restrict
      (piTensorPresentationMap_mem_simultaneousKernel A B f g h x y hg)

/-- **The simultaneous tensor-kernel map retains its actual original quotient value.**
For q in the actual original simultaneous source kernel, the ambient target
class is tensorPresentationMap M AΠ BΠ fΠ gΠ hΠ q. This is the literal
native restriction characteristic and keeps the coefficient carrier M unchanged.

Source: derived here.
-/
@[simp]
theorem piTensorPresentationSimultaneousKernelMap_value
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : J → ∀ i, relationEndPairs (A i)) (y : J → ∀ i, relationEndPairs (B i))
    (hg : ∀ j i, (g i).comp (coefficientEnd (x j i)) =
      (coefficientEnd (y j i)).comp (g i))
    (q : ⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker) :
    (piTensorPresentationSimultaneousKernelMap (M := M) A B f g h x y hg q :
      (M ⊗[R] (∀ i, L i)) ⧸
        TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap B))) =
      tensorPresentationMap M (LinearMap.piMap A) (LinearMap.piMap B)
        (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h) q := rfl

/-- **Actual simultaneous tensor-kernel restrictions commute with original bijective reindexing.**
For e:K≃I and the same original h,hg, the two actual kernel restrictions
commute with the earned simultaneous reindex isomorphisms. Their ambient
quotient equality is the existing tensorPresentationMap naturality square;
subtype extensionality retains every original kernel and coefficient condition.

Source: derived here.
-/
theorem piTensorPresentationSimultaneousKernelMap_reindex_naturality (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : J → ∀ i, relationEndPairs (A i)) (y : J → ∀ i, relationEndPairs (B i))
    (hg : ∀ j i, (g i).comp (coefficientEnd (x j i)) =
      (coefficientEnd (y j i)).comp (g i)) :
    (piReindexTensorSimultaneousKernelIso (M := M) e B y).toLinearMap.comp
        (piTensorPresentationSimultaneousKernelMap (M := M) A B f g h x y hg) =
      (piTensorPresentationSimultaneousKernelMap (M := M)
        (fun k => A (e k)) (fun k => B (e k)) (fun k => f (e k)) (fun k => g (e k))
        (fun k => h (e k)) (fun j k => x j (e k)) (fun j k => y j (e k))
        (fun j k => hg j (e k))).comp
          (piReindexTensorSimultaneousKernelIso (M := M) e A x).toLinearMap := by
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    piReindexTensorSimultaneousKernelIso_value, piTensorPresentationSimultaneousKernelMap_value]
    using LinearMap.congr_fun
      (piReindexTensorQuotientIso_naturality (M := M) e A B f g h) q

end MathlibExt.PiRelationReindex
