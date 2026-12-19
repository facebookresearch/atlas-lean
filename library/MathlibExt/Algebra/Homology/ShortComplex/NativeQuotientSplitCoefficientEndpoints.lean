/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.NativeSingleDeltaSplitEndpointReflection

/-!
# Actual quotient endpoint splittings from original coefficient retractions

For original modules M,N, submodules K,P and actual linear maps u:M→N,
v:N→M preserving K,P, native quotient mapQ carries an actual retraction or
section equation to a split quotient map. This is an original representative
calculation, not a new quotient-map factory. Such actual split endpoints can
be used by native singleδ reflection without assuming arbitrary quotient
injectivity or derived single-functor mono/epi preservation.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uR v

variable {R : Type uR} [Ring R]
  {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (K : Submodule R M) (P : Submodule R N)
  (u : M →ₗ[R] N) (v : N →ₗ[R] M)
  (hu : K ≤ P.comap u) (hv : P ≤ K.comap v)

/-- **An actual original coefficient retraction descends to a split quotient monomorphism.**
For u,v preserving K,P and original v∘u=id_M, native mapQ(v) retracts
native mapQ(u). On every original class [x], the composite is [v(ux)]=[x].
This constructs SplitMono of the actual quotient map without an expected
quotient isomorphism or assumed target injectivity outcome.

Source: derived here.
-/
def nativeQuotientSplitMono (h : v.comp u = LinearMap.id) :
    SplitMono (ModuleCat.ofHom (K.mapQ P u hu)) where
  retraction := ModuleCat.ofHom (P.mapQ K v hv)
  id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := K.mkQ_surjective q
    exact congrArg Submodule.Quotient.mk (congrArg (fun f => f x) h)

/-- **An actual original coefficient section descends to a split quotient epimorphism.**
For original u,v preserving K,P and u∘v=id_N, native mapQ(v) is an
actual section of native mapQ(u). Original quotient representatives give
[u(vy)]=[y], so the quotient map has native SplitEpi without assuming a
quotient model, derived epimorphism preservation or target exactness.

Source: derived here.
-/
def nativeQuotientSplitEpi (h : u.comp v = LinearMap.id) :
    SplitEpi (ModuleCat.ofHom (K.mapQ P u hu)) where
  section_ := ModuleCat.ofHom (P.mapQ K v hv)
  id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := P.mkQ_surjective q
    exact congrArg Submodule.Quotient.mk (congrArg (fun f => f x) h)

end CategoryTheory.ShortComplex
