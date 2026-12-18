/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.PiReindexSimultaneousKernelQuotientLayers
public import MathlibExt.LinearAlgebra.Quotient.PiBijectiveRelationNaturality

/-!
# Original presentation naturality of simultaneous relation kernels

Actual component presentation maps gᵢAᵢ=Bᵢfᵢ that intertwine every given
coefficient action preserve the simultaneous quotient-action kernels. Native
restriction retains the original quotient maps and commutes with the existing
bijective reindexing. The actual double-quotient map is earned from this
kernel invariance; no injectivity or exactness of the presentation maps is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient ProductRelationCoefficient

universe uR uI uK uJ vP vQ vN vL

variable {R : Type uR} [CommRing R] {I : Type uI} {K : Type uK} {J : Type uJ}
  {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  {Q : I → Type vQ} [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)]
  {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  {L : I → Type vL} [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]

/-- **Actual original presentation maps preserve simultaneous quotient-action kernels.**
For Aᵢ,Bᵢ,fᵢ,gᵢ with gᵢAᵢ=Bᵢfᵢ, actions xⱼᵢ,yⱼᵢ and every actual
gᵢbₓⱼᵢ=bᵧⱼᵢgᵢ, the original Pi presentationQuotientMap sends each q in
⋂ⱼker(bₓⱼ) into ⋂ⱼker(bᵧⱼ). Each membership is witnessed by the existing
single-action kernel restriction; the family may be arbitrary, including empty.

Source: derived here.
-/
theorem piPresentationMap_mem_simultaneousKernel
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : J → ∀ i, relationEndPairs (A i)) (y : J → ∀ i, relationEndPairs (B i))
    (hg : ∀ j i, (g i).comp (coefficientEnd (x j i)) =
      (coefficientEnd (y j i)).comp (g i))
    (q : (∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A))
    (hq : q ∈ ⨅ j, (relationQuotientEnd (piRelationPair A (x j))).ker) :
    presentationQuotientMap (LinearMap.piMap A) (LinearMap.piMap B)
        (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h) q ∈
      ⨅ j, (relationQuotientEnd (piRelationPair B (y j))).ker := by
  rw [Submodule.mem_iInf] at hq ⊢
  intro j
  let z : (relationQuotientEnd (piRelationPair A (x j))).ker := ⟨q, hq j⟩
  have hz := (presentationCoefficientKernelMap (LinearMap.piMap A) (LinearMap.piMap B)
    (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h)
    (piRelationPair A (x j)) (piRelationPair B (y j))
    (piCoefficient_square A B g (x j) (y j) (hg j)) z).property
  simpa only [presentationCoefficientKernelMap_value] using hz

/-- **The original presentation map has its actual simultaneous-kernel restriction.**
For the same A,B,f,g,h,x,y,hg, restrict the existing Pi quotient map to
its earned simultaneous-kernel domain and codomain. The resulting linear map
keeps the same original quotient class and uses no supplied kernel-model comparison.

Source: derived here.
-/
def piPresentationSimultaneousKernelMap
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : J → ∀ i, relationEndPairs (A i)) (y : J → ∀ i, relationEndPairs (B i))
    (hg : ∀ j i, (g i).comp (coefficientEnd (x j i)) =
      (coefficientEnd (y j i)).comp (g i)) :
    (⨅ j, (relationQuotientEnd (piRelationPair A (x j))).ker) →ₗ[R]
      (⨅ j, (relationQuotientEnd (piRelationPair B (y j))).ker) :=
  (presentationQuotientMap (LinearMap.piMap A) (LinearMap.piMap B)
    (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h)).restrict
      (piPresentationMap_mem_simultaneousKernel A B f g h x y hg)

/-- **The simultaneous-kernel restriction has its original quotient value characteristic.**
For q in the original simultaneous source kernel, the ambient target class
is the existing presentationQuotientMap applied to q. This characteristic
makes naturality and composition reduce to the original quotient maps, not aliases.

Source: derived here.
-/
@[simp]
theorem piPresentationSimultaneousKernelMap_value
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : J → ∀ i, relationEndPairs (A i)) (y : J → ∀ i, relationEndPairs (B i))
    (hg : ∀ j i, (g i).comp (coefficientEnd (x j i)) =
      (coefficientEnd (y j i)).comp (g i))
    (q : ⨅ j, (relationQuotientEnd (piRelationPair A (x j))).ker) :
    (piPresentationSimultaneousKernelMap A B f g h x y hg q :
      (∀ i, L i) ⧸ LinearMap.range (LinearMap.piMap B)) =
        presentationQuotientMap (LinearMap.piMap A) (LinearMap.piMap B)
          (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h) q := rfl

/-- **Simultaneous original kernel restrictions commute with actual bijective reindexing.**
For e:K≃I and the same original presentation/coefficient squares, compose
piPresentationSimultaneousKernelMap with the actual simultaneous reindex chart.
Its ambient quotient square is the existing piReindexRelationQuotientIso_naturality;
subtype extensionality earns the equality on the actual simultaneous kernels.

Source: derived here.
-/
theorem piPresentationSimultaneousKernelMap_reindex_naturality (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : J → ∀ i, relationEndPairs (A i)) (y : J → ∀ i, relationEndPairs (B i))
    (hg : ∀ j i, (g i).comp (coefficientEnd (x j i)) =
      (coefficientEnd (y j i)).comp (g i)) :
    (piReindexRelationSimultaneousKernelIso e B y).toLinearMap.comp
        (piPresentationSimultaneousKernelMap A B f g h x y hg) =
      (piPresentationSimultaneousKernelMap
        (fun k => A (e k)) (fun k => B (e k)) (fun k => f (e k)) (fun k => g (e k))
        (fun k => h (e k)) (fun j k => x j (e k)) (fun j k => y j (e k))
        (fun j k => hg j (e k))).comp
          (piReindexRelationSimultaneousKernelIso e A x).toLinearMap := by
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    piReindexRelationSimultaneousKernelIso_value, piPresentationSimultaneousKernelMap_value]
    using LinearMap.congr_fun (piReindexRelationQuotientIso_naturality e A B f g h) q

end MathlibExt.PiRelationReindex
