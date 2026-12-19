/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceSourceNaturalTransformations

/-!
# Composition and natural isomorphisms of actual source-coordinate transport

The actual source transformations of compatible kernel and quotient functors
respect identity and vertical composition because their components are the
original source functor maps. An actual natural isomorphism of reindexing
functors gives inverse source transformations; native map identity/composition
earn the two natural-isomorphism roundtrips. No target kernel-preservation or
expected source-coordinate chart is required.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.CompatibleSequenceSubmodules

universe uC vC uD vD uR v

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {R : Type uR} [Ring R] {L : C ⥤ ShortComplex (ModuleCat.{v} R)}
  (K : CompatibleSequenceSubmodules L) {F G H : D ⥤ C}

/-- **The actual identity source transformation induces the identity kernel transformation.**
For F:D→C, each component of sourceKernelNatTrans(id F) is the
original kernelRowMap(id FX). Native source functor identity therefore gives
the identity transformation on the unchanged reindexed kernel functor, with
no comparison isomorphism or expected identity field.

Source: derived here.
-/
theorem sourceKernelNatTrans_id : K.sourceKernelNatTrans (𝟙 F) =
    𝟙 (K.reindex F).kernelRowFunctor := by
  apply NatTrans.ext
  funext X
  exact K.kernelRowMap_id (F.obj X)

/-- **The actual identity source transformation induces the identity quotient transformation.**
For F, the original quotientRowMap(id FX) is the native quotient identity.
Function extensionality on natural components gives the actual identity source
transformation, preserving every original quotient relation and requiring no
flatness or target functor condition.

Source: derived here.
-/
theorem sourceQuotientNatTrans_id : K.sourceQuotientNatTrans (𝟙 F) =
    𝟙 (K.reindex F).quotientRowFunctor := by
  apply NatTrans.ext
  funext X
  exact K.quotientRowMap_id (F.obj X)

/-- **Actual source-kernel transformations respect vertical composition.**
For η:F→G and θ:G→H, the composite component is the original
kernelRowMap(ηX;θX). Its original source composition law gives exactly
the composite of the two native restricted components, with independent
source-category universes and no expected kernel-coordinate transport premise.

Source: derived here.
-/
theorem sourceKernelNatTrans_comp (η : F ⟶ G) (θ : G ⟶ H) :
    K.sourceKernelNatTrans (η ≫ θ) =
      K.sourceKernelNatTrans η ≫ K.sourceKernelNatTrans θ := by
  apply NatTrans.ext
  funext X
  exact K.kernelRowMap_comp (η.app X) (θ.app X)

/-- **Actual source-quotient transformations respect vertical composition.**
For η and θ, the original quotientRowMap(ηX;θX) respects native source
composition. Thus the transformation for η;θ is the actual composite on
every original quotient representative, without a replacement quotient functor
or supplied isomorphism outcome.

Source: derived here.
-/
theorem sourceQuotientNatTrans_comp (η : F ⟶ G) (θ : G ⟶ H) :
    K.sourceQuotientNatTrans (η ≫ θ) =
      K.sourceQuotientNatTrans η ≫ K.sourceQuotientNatTrans θ := by
  apply NatTrans.ext
  funext X
  exact K.quotientRowMap_comp (η.app X) (θ.app X)

/-- **An actual source natural isomorphism gives the native kernel coordinate isomorphism.**
For e:F≅G, use the existing sourceKernelNatTrans of e.hom and e.inv.
Native original source map composition and the actual e roundtrips give
inverse natural transformations on original compatible kernels. No kernel
model isomorphism or exact target functor is supplied as input.

Source: derived here.
-/
def sourceKernelNatIso (e : F ≅ G) :
    (K.reindex F).kernelRowFunctor ≅ (K.reindex G).kernelRowFunctor where
  hom := K.sourceKernelNatTrans e.hom
  inv := K.sourceKernelNatTrans e.inv
  hom_inv_id := by
    rw [← K.sourceKernelNatTrans_comp, e.hom_inv_id, K.sourceKernelNatTrans_id]
  inv_hom_id := by
    rw [← K.sourceKernelNatTrans_comp, e.inv_hom_id, K.sourceKernelNatTrans_id]

/-- **An actual source natural isomorphism gives the native quotient coordinate isomorphism.**
For e, native mapQ of the actual original e components provides both
quotient source transformations. Their roundtrips use the original source
functor identity/composition laws and e's genuine inverse equations, preserving
all original quotient objects without assumed target kernel preservation.

Source: derived here.
-/
def sourceQuotientNatIso (e : F ≅ G) :
    (K.reindex F).quotientRowFunctor ≅ (K.reindex G).quotientRowFunctor where
  hom := K.sourceQuotientNatTrans e.hom
  inv := K.sourceQuotientNatTrans e.inv
  hom_inv_id := by
    rw [← K.sourceQuotientNatTrans_comp, e.hom_inv_id, K.sourceQuotientNatTrans_id]
  inv_hom_id := by
    rw [← K.sourceQuotientNatTrans_comp, e.inv_hom_id, K.sourceQuotientNatTrans_id]

end CategoryTheory.ShortComplex.CompatibleSequenceSubmodules
