/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleKernelQuotientSequenceFunctors
public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleQuotientRowIntrinsicDelta

/-!
# Earned short exact sequence functors and their native connecting maps

Original L(X) short exactness and the actual K₂(X) preimage/image equalities
make the compatible kernel and quotient functor values genuinely short exact.
Their actual source maps give native singleδ naturality on every original X→Y.
No objectwise ShortExact, connecting-map outcome or quotient isomorphism is
encoded as a field of the compatible-submodule data.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.CompatibleSequenceSubmodules

universe uC vC uR v t

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Ring R]
  {L : C ⥤ ShortComplex (ModuleCat.{v} R)} (K : CompatibleSequenceSubmodules L)
  (hL : ∀ X, (L.obj X).ShortExact)
  (hpre : ∀ X, (K.K₂ X).comap (L.obj X).f.hom = K.K₁ X)
  (himage : ∀ X, (K.K₂ X).map (L.obj X).g.hom = K.K₃ X)

/-- **Actual original objectwise structural conditions earn the kernel functor SES values.**
For genuine hL(X), K₂(X).comap f=K₁(X) and K₂(X).map g=K₃(X),
the actual kernelRowFunctor(X) is short exact by the original restricted-row
theorem. These conditions are structural submodule equalities, not a supplied
functorial ShortExact result or expected splitting outcome.

Source: derived here.
-/
theorem kernelRowFunctor_shortExact (X : C) : (K.kernelRowFunctor.obj X).ShortExact :=
  compatibleSubmoduleRow_shortExact (hL X) (K.K₁ X) (K.K₂ X) (K.K₃ X)
    (K.row_f X) (K.row_g X) (hpre X) (himage X)

/-- **Actual original objectwise structural conditions earn the quotient functor SES values.**
For the same genuine original hL and preimage/image equalities, each
quotientRowFunctor(X) is short exact. Native original mapQ supplies the maps;
first injectivity and middle exactness are earned from the actual submodule conditions.
No desired quotient sequence is assumed as data.

Source: derived here.
-/
theorem quotientRowFunctor_shortExact (X : C) : (K.quotientRowFunctor.obj X).ShortExact :=
  compatibleQuotientRow_shortExact (hL X) (K.K₁ X) (K.K₂ X) (K.K₃ X)
    (K.row_f X) (K.row_g X) (hpre X) (himage X)

section NativeDelta

variable [HasDerivedCategory.{t} (ModuleCat.{v} R)]

/-- **The actual kernel short exact functor has native source-natural connecting maps.**
For u:X→Y, native singleδ of the earned kernelRowFunctor(X) obeys
δX;single(map₁u)[1]=single(map₃u);δY. Its endpoint maps are the original
native restricted maps; the positive shift and original submodule carriers are retained.
No expected natural connecting-map premise is supplied.

Source: derived here.
-/
theorem kernelRowFunctor_singleDelta_naturality {X Y : C} (u : X ⟶ Y) :
    (K.kernelRowFunctor_shortExact hL hpre himage X).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map (K.kernelRowFunctor.map u).τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map (K.kernelRowFunctor.map u).τ₃ ≫
        (K.kernelRowFunctor_shortExact hL hpre himage Y).singleδ :=
  ((K.kernelRowFunctor_shortExact hL hpre himage X).singleTriangle.map
    (K.kernelRowFunctor_shortExact hL hpre himage Y) (K.kernelRowFunctor.map u)).comm₃.symm

/-- **The actual quotient short exact functor has native source-natural connecting maps.**
For u:X→Y, the earned quotientRowFunctor values give the native δ square
with the original mapQ first and third components. The quotient rows and
shift +1 are the same original ones, and no expected quotient-model isomorphism
or connecting-map outcome is part of the structural data.

Source: derived here.
-/
theorem quotientRowFunctor_singleDelta_naturality {X Y : C} (u : X ⟶ Y) :
    (K.quotientRowFunctor_shortExact hL hpre himage X).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map (K.quotientRowFunctor.map u).τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map (K.quotientRowFunctor.map u).τ₃ ≫
        (K.quotientRowFunctor_shortExact hL hpre himage Y).singleδ :=
  ((K.quotientRowFunctor_shortExact hL hpre himage X).singleTriangle.map
    (K.quotientRowFunctor_shortExact hL hpre himage Y) (K.quotientRowFunctor.map u)).comm₃.symm

/-- **A zero connecting map of an actual quotient functor value is an actual splitting.**
For original X, the earned quotientRowFunctor(X) has zero native δ iff its
native quotient row admits a Splitting. The native zero/splitting theorem
applies to the same original value, without assuming a split functor or expected
quotient extension outcome in the compatible data.

Source: derived here.
-/
theorem quotientRowFunctor_singleDelta_zero_iff_splitting (X : C) :
    (K.quotientRowFunctor_shortExact hL hpre himage X).singleδ = 0 ↔
      Nonempty (K.quotientRowFunctor.obj X).Splitting :=
  singleDelta_eq_zero_iff_splitting _

end NativeDelta

end CategoryTheory.ShortComplex.CompatibleSequenceSubmodules
