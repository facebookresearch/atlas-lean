/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.ConjugacySimultaneousKernelLattice
public import MathlibExt.LinearAlgebra.Quotient.PiBijectiveRelationKernelReindex

/-!
# Simultaneous relation-action kernels under original Pi reindexing

For an arbitrary ring and arbitrary index bijection, the existing original
relation quotient isomorphism intertwines each actual paired action. It
therefore preserves intersections of actual quotient-action kernels and
intersections of arbitrary power kernels, including an empty operator family.
Native quotient isomorphisms also preserve the quotient by those simultaneous
kernels, retaining the same original quotient representatives.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient RelationKernelLattice

universe uR uI uK uJ vP vN

variable {R : Type uR} [Ring R] {I : Type uI} {K : Type uK} {J : Type uJ}
  {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **The original reindexing carries every simultaneous quotient-action kernel exactly.**
For e:K≃I, original Aᵢ:Pᵢ→Nᵢ and arbitrary operator family
xⱼᵢ∈relationEndPairs(Aᵢ), let bⱼ be its original Pi quotient action.
The existing quotient chart cₑ maps ⋂ⱼker(bⱼ) to the analogous reindexed
intersection. J may be empty or infinite; no tensor/Pi interchange is used.

Source: derived here.
-/
theorem piReindexRelationSimultaneousKernel_image (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i)) :
    (⨅ j, (relationQuotientEnd (piRelationPair A (x j))).ker).map
        (piReindexRelationQuotientIso e A).toLinearMap =
      ⨅ j, (relationQuotientEnd
        (piRelationPair (fun k => A (e k)) (fun k => x j (e k)))).ker :=
  conjugacy_simultaneous_kernel_image (piReindexRelationQuotientIso e A)
    (fun j => relationQuotientEnd (piRelationPair A (x j)))
    (fun j => relationQuotientEnd
      (piRelationPair (fun k => A (e k)) (fun k => x j (e k))))
    (fun j => piReindexRelationQuotientIso_action e A (x j))

/-- **The simultaneous original quotient kernels have their earned reindex restriction.**
For e,A,x as above, native ofSubmodules restricts the original quotient
isomorphism to the two actual simultaneous-kernel submodules. The source
quotient and all operator coefficients remain those of the original presentation.

Source: derived here.
-/
def piReindexRelationSimultaneousKernelIso (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i)) :
    (⨅ j, (relationQuotientEnd (piRelationPair A (x j))).ker) ≃ₗ[R]
      (⨅ j, (relationQuotientEnd
        (piRelationPair (fun k => A (e k)) (fun k => x j (e k)))).ker) :=
  (piReindexRelationQuotientIso e A).ofSubmodules _ _
    (piReindexRelationSimultaneousKernel_image e A x)

/-- **Each original quotient representative is retained by simultaneous-kernel transport.**
For q in the original simultaneous kernel, its ambient class after transport
is piReindexRelationQuotientIso e A q. This is the same original quotient
chart used before imposing several kernel conditions, not a support approximation.

Source: derived here.
-/
@[simp]
theorem piReindexRelationSimultaneousKernelIso_value (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i))
    (q : ⨅ j, (relationQuotientEnd (piRelationPair A (x j))).ker) :
    (piReindexRelationSimultaneousKernelIso e A x q :
      ((∀ k, N (e k)) ⧸ LinearMap.range (LinearMap.piMap (fun k => A (e k))))) =
        piReindexRelationQuotientIso e A q :=
  LinearEquiv.ofSubmodules_apply _ _ _

/-- **Arbitrary original power-kernel intersections are preserved by reindexing.**
For an actual exponent family d:J→ℕ and xⱼᵢ as above, map cₑ of
⋂ⱼker(bⱼᵈʲ) equals the reindexed intersection of the same original powers.
The native relationPair and quotientEnd power maps identify the actual actions;
no nilpotence, finiteness or flatness hypothesis is added.

Source: derived here.
-/
theorem piReindexRelationSimultaneousPowerKernel_image (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i)) (d : J → ℕ) :
    (⨅ j, ((relationQuotientEnd (piRelationPair A (x j))) ^ d j).ker).map
        (piReindexRelationQuotientIso e A).toLinearMap =
      ⨅ j, ((relationQuotientEnd
        (piRelationPair (fun k => A (e k)) (fun k => x j (e k)))) ^ d j).ker := by
  simpa only [piRelationPair_pow, relationQuotientEnd_pow] using
    piReindexRelationSimultaneousKernel_image e A (fun j i => x j i ^ d j)

/-- **The quotient by the actual simultaneous kernel has the same original reindexing.**
For e,A,x, let Kᵢ=⋂ⱼker(bⱼ) inside the original relation quotient Cᵢ.
Its reindexed Kₖ is the actual image under cₑ. Native Submodule.Quotient.equiv
therefore gives Cᵢ/Kᵢ≅Cₖ/Kₖ, with the same original quotient chart and
without an expected decomposition or newly supplied target model.

Source: derived here.
-/
def piReindexRelationSimultaneousKernelQuotientIso (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i)) :
    (((∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) ⧸
      (⨅ j, (relationQuotientEnd (piRelationPair A (x j))).ker)) ≃ₗ[R]
        (((∀ k, N (e k)) ⧸ LinearMap.range (LinearMap.piMap (fun k => A (e k)))) ⧸
          (⨅ j, (relationQuotientEnd
            (piRelationPair (fun k => A (e k)) (fun k => x j (e k)))).ker)) :=
  Submodule.Quotient.equiv _ _ (piReindexRelationQuotientIso e A)
    (piReindexRelationSimultaneousKernel_image e A x)

/-- **The simultaneous-kernel quotient chart retains an original double-quotient representative.**
For q in the original relation quotient, the class of q modulo its actual
simultaneous kernel maps to the class of cₑ(q) modulo the reindexed kernel.
This is the native quotient representative formula, retaining both original layers.

Source: derived here.
-/
@[simp]
theorem piReindexRelationSimultaneousKernelQuotientIso_mk (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i))
    (q : (∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) :
    piReindexRelationSimultaneousKernelQuotientIso e A x (Submodule.Quotient.mk q) =
      Submodule.Quotient.mk (piReindexRelationQuotientIso e A q) := rfl

end MathlibExt.PiRelationReindex
