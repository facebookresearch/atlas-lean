/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.PiPresentationSimultaneousKernelNaturality

/-!
# Actual presentation maps on quotient layers of simultaneous relation kernels

For the original presentation squares and coefficient intertwiners, the actual
quotient map carries the source simultaneous kernel to the target one. Native
Submodule.mapQ then descends the same original quotient map to the quotient
layers. Original representatives and reindexing naturality remain explicit,
without supplied image/kernel models or exactness of presentation maps.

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

/-- **The original presentation quotient map descends through actual simultaneous kernels.**
For original A,B,f,g,h and xⱼ,yⱼ with every coefficient square hg, the
existing presentationQuotientMap preserves ⋂ⱼker(bₓⱼ). Native mapQ gives
a linear map C_A/K_x→C_B/K_y. It uses the same original quotient map,
not a supplied double-quotient comparison or exactness premise.

Source: derived here.
-/
def piPresentationSimultaneousKernelQuotientMap
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : J → ∀ i, relationEndPairs (A i)) (y : J → ∀ i, relationEndPairs (B i))
    (hg : ∀ j i, (g i).comp (coefficientEnd (x j i)) =
      (coefficientEnd (y j i)).comp (g i)) :
    (((∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) ⧸
      (⨅ j, (relationQuotientEnd (piRelationPair A (x j))).ker)) →ₗ[R]
      (((∀ i, L i) ⧸ LinearMap.range (LinearMap.piMap B)) ⧸
        (⨅ j, (relationQuotientEnd (piRelationPair B (y j))).ker)) :=
  Submodule.mapQ _ _
    (presentationQuotientMap (LinearMap.piMap A) (LinearMap.piMap B)
      (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h))
    (piPresentationMap_mem_simultaneousKernel A B f g h x y hg)

/-- **The descended map retains the original double-quotient representative.**
For q in the original relation quotient C_A, its class modulo the actual
simultaneous kernel maps to the class of the original presentationQuotientMap(q).
The native mapQ formula preserves both original presentation and kernel relations.

Source: derived here.
-/
@[simp]
theorem piPresentationSimultaneousKernelQuotientMap_mk
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : J → ∀ i, relationEndPairs (A i)) (y : J → ∀ i, relationEndPairs (B i))
    (hg : ∀ j i, (g i).comp (coefficientEnd (x j i)) =
      (coefficientEnd (y j i)).comp (g i))
    (q : (∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) :
    piPresentationSimultaneousKernelQuotientMap A B f g h x y hg (Submodule.Quotient.mk q) =
      Submodule.Quotient.mk
        (presentationQuotientMap (LinearMap.piMap A) (LinearMap.piMap B)
          (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h) q) := rfl

/-- **Original presentation maps on simultaneous-kernel quotient layers commute with reindexing.**
For e:K≃I and the same actual h,hg, the two double-quotient maps commute
with the original simultaneous-kernel quotient isomorphisms. On a representative
q this is exactly the existing original presentation quotient naturality square;
native quotient extensionality earns the layer equality without new hypotheses.

Source: derived here.
-/
theorem piPresentationSimultaneousKernelQuotientMap_reindex_naturality (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : J → ∀ i, relationEndPairs (A i)) (y : J → ∀ i, relationEndPairs (B i))
    (hg : ∀ j i, (g i).comp (coefficientEnd (x j i)) =
      (coefficientEnd (y j i)).comp (g i)) :
    (piReindexRelationSimultaneousKernelQuotientIso e B y).toLinearMap.comp
        (piPresentationSimultaneousKernelQuotientMap A B f g h x y hg) =
      (piPresentationSimultaneousKernelQuotientMap
        (fun k => A (e k)) (fun k => B (e k)) (fun k => f (e k)) (fun k => g (e k))
        (fun k => h (e k)) (fun j k => x j (e k)) (fun j k => y j (e k))
        (fun j k => hg j (e k))).comp
          (piReindexRelationSimultaneousKernelQuotientIso e A x).toLinearMap := by
  apply LinearMap.ext
  intro q
  obtain ⟨z, rfl⟩ := (⨅ j, (relationQuotientEnd (piRelationPair A (x j))).ker).mkQ_surjective q
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    piReindexRelationSimultaneousKernelQuotientIso_mk,
    piPresentationSimultaneousKernelQuotientMap_mk]
  exact congrArg Submodule.Quotient.mk
    (LinearMap.congr_fun (piReindexRelationQuotientIso_naturality e A B f g h) z)

end MathlibExt.PiRelationReindex
