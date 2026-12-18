/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.PiReindexSimultaneousKernelQuotientLayers
public import MathlibExt.LinearAlgebra.Quotient.PiBijectiveRelationReindexCoherence

/-!
# Coherence of simultaneous original relation-kernel quotient layers

Identity and composed index bijections retain the same simultaneous-kernel
restriction and double-quotient representatives. The ambient original quotient
map provides the composition laws, while native submodule and quotient
restrictions preserve the actual operator-family kernels. All index and operator
families may be empty or infinite over an arbitrary ring.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient

universe uR uI uK uH uJ vP vN

variable {R : Type uR} [Ring R] {I : Type uI} {K : Type uK} {H : Type uH} {J : Type uJ}
  {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Identity reindexing retains the actual simultaneous original kernel.**
For original Aᵢ and arbitrary paired operator family xⱼᵢ, restrict the existing
identity quotient chart to ⋂ⱼker(bⱼ). It equals the native identity linear
equivalence of that same actual submodule, including empty operator families.

Source: derived here.
-/
theorem piReindexRelationSimultaneousKernelIso_refl
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i)) :
    piReindexRelationSimultaneousKernelIso (Equiv.refl I) A x =
      LinearEquiv.refl R (⨅ j, (relationQuotientEnd (piRelationPair A (x j))).ker) := by
  apply LinearEquiv.ext
  intro q
  apply Subtype.ext
  simp only [piReindexRelationSimultaneousKernelIso_value, piReindexRelationQuotientIso_refl]
  rfl

/-- **Actual simultaneous kernel transports respect composition of original index bijections.**
For e:K≃I,f:H≃K and xⱼᵢ, composing the two earned kernel restrictions
is the direct restriction for f;e. Their ambient maps are the same original
quotient isomorphisms, so native subtype extensionality gives the equality.

Source: derived here.
-/
theorem piReindexRelationSimultaneousKernelIso_trans (e : K ≃ I) (f : H ≃ K)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i)) :
    (piReindexRelationSimultaneousKernelIso e A x).trans
      (piReindexRelationSimultaneousKernelIso f (fun k => A (e k))
        (fun j k => x j (e k))) =
      piReindexRelationSimultaneousKernelIso (f.trans e) A x := by
  apply LinearEquiv.ext
  intro q
  apply Subtype.ext
  simp only [LinearEquiv.trans_apply, piReindexRelationSimultaneousKernelIso_value]
  simpa only [LinearEquiv.trans_apply] using
    congrArg (fun c => c (q : (∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)))
      (piReindexRelationQuotientIso_trans e f A)

/-- **Identity reindexing retains the actual original double quotient by the simultaneous kernel.**
For A,x, quotient the original relation quotient C by its actual simultaneous
kernel. The existing identity ambient map and native representative formula give
the identity on C/K, with both original quotient relations retained.

Source: derived here.
-/
theorem piReindexRelationSimultaneousKernelQuotientIso_refl
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i)) :
    piReindexRelationSimultaneousKernelQuotientIso (Equiv.refl I) A x =
      LinearEquiv.refl R (((∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) ⧸
        (⨅ j, (relationQuotientEnd (piRelationPair A (x j))).ker)) := by
  apply LinearEquiv.ext
  intro q
  obtain ⟨z, rfl⟩ := (⨅ j, (relationQuotientEnd (piRelationPair A (x j))).ker).mkQ_surjective q
  simp only [piReindexRelationSimultaneousKernelQuotientIso_mk,
    piReindexRelationQuotientIso_refl]
  rfl

/-- **Double-quotient transport respects actual composed index bijections.**
For e,f,A,x, the original quotient map cₑ then cᶠ sends the class of q to
the class of cᶠ(cₑ(q)). Its ambient composition law equals c_{f;e}(q),
so the two native quotient layers give the direct composed transport.

Source: derived here.
-/
theorem piReindexRelationSimultaneousKernelQuotientIso_trans
    (e : K ≃ I) (f : H ≃ K)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i)) :
    (piReindexRelationSimultaneousKernelQuotientIso e A x).trans
      (piReindexRelationSimultaneousKernelQuotientIso f (fun k => A (e k))
        (fun j k => x j (e k))) =
      piReindexRelationSimultaneousKernelQuotientIso (f.trans e) A x := by
  apply LinearEquiv.ext
  intro q
  obtain ⟨z, rfl⟩ := (⨅ j, (relationQuotientEnd (piRelationPair A (x j))).ker).mkQ_surjective q
  simp only [LinearEquiv.trans_apply, piReindexRelationSimultaneousKernelQuotientIso_mk]
  exact congrArg Submodule.Quotient.mk
    (congrArg (fun c => c z) (piReindexRelationQuotientIso_trans e f A))

/-- **Actual simultaneous kernel transport reflects zero elements in both directions.**
For original q in ⋂ⱼker(bⱼ), its transport under e is zero iff q is zero.
This uses the actual native restriction isomorphism, preserving the original
ambient quotient class and without assuming the kernel is a zero object.

Source: derived here.
-/
theorem piReindexRelationSimultaneousKernelIso_eq_zero_iff (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i))
    (q : ⨅ j, (relationQuotientEnd (piRelationPair A (x j))).ker) :
    piReindexRelationSimultaneousKernelIso e A x q = 0 ↔ q = 0 := by
  exact (piReindexRelationSimultaneousKernelIso e A x).map_eq_zero_iff

/-- **The original quotient by the simultaneous kernel reflects actual zero classes.**
For original z in C/K, its double-quotient transport under e is zero iff z
is zero. Native quotient isomorphism injectivity proves the criterion without
assuming K is trivial or every original coefficient action vanishes.

Source: derived here.
-/
theorem piReindexRelationSimultaneousKernelQuotientIso_eq_zero_iff (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i))
    (q : ((∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) ⧸
      (⨅ j, (relationQuotientEnd (piRelationPair A (x j))).ker)) :
    piReindexRelationSimultaneousKernelQuotientIso e A x q = 0 ↔ q = 0 :=
  (piReindexRelationSimultaneousKernelQuotientIso e A x).map_eq_zero_iff

end MathlibExt.PiRelationReindex
