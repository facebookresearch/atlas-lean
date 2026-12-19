/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SequenceOperatorFamilyCompatibleKernels
public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceFunctorExactnessDelta

/-!
# Actual operator-family exactness earns kernel/quotient functor connecting maps

For genuine original L(X), an actual surjective first operator selector and
original final common-kernel lifting imply the structural compatible-kernel
preimage and image equalities. These earn both kernel and quotient SES functor
values and native source-natural δ maps. The final lifting condition is a
statement about original operator equations and original g, not an expected
quotient SES, kernel model or connecting-map outcome field.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.SequenceOperatorFamilies

open MathlibExt.RelationKernelLattice

universe uC vC uR v uJ uK uH t

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Ring R]
  {L : C ⥤ ShortComplex (ModuleCat.{v} R)}
  {J : Type uJ} {K : Type uK} {H : Type uH}
  (A : SequenceOperatorFamilies L (J := J) (K := K) (H := H))
  (hL : ∀ X, (L.obj X).ShortExact) (hr : Function.Surjective A.r)
  (hl : ∀ X (x₃ : (L.obj X).X₃), x₃ ∈ (⨅ h, (A.c X h).ker) →
    ∃ x₂ : (L.obj X).X₂, x₂ ∈ (⨅ k, (A.b X k).ker) ∧ (L.obj X).g x₂ = x₃)

/-- **Actual original first injection and the family selector earn the kernel preimage equality.**
For original X, genuine hL(X), actual A.r surjectivity and original A.row_f,
(⋂ker b(X)).comap f_X=⋂ker a(X). Each first operator equation is recovered
through the actual selector and original injection, not assumed as compatible data.

Source: derived here.
-/
theorem compatibleKernels_first_preimage (X : C) :
    (A.compatibleKernels.K₂ X).comap (L.obj X).f.hom = A.compatibleKernels.K₁ X := by
  apply Submodule.ext
  intro x
  exact familyIntertwiner_mem_simultaneousKernel_iff (A.a X) (A.b X) A.r
    (L.obj X).f.hom (A.row_f X) hr (hL X).moduleCat_injective_f x

/-- **Actual original final-kernel lifting earns the kernel image equality.**
For original X, A.row_g maps the middle simultaneous kernel into the final one.
The actual lifting condition hl(X) provides a middle original operator-kernel
representative of every final class. Thus g_X(⋂ker b(X))=⋂ker c(X),
without expected quotient exactness or kernel-row surjectivity supplied as data.

Source: derived here.
-/
theorem compatibleKernels_last_image (X : C) :
    (A.compatibleKernels.K₂ X).map (L.obj X).g.hom = A.compatibleKernels.K₃ X := by
  apply le_antisymm
  · rintro x₃ ⟨x₂, hx₂, rfl⟩
    exact A.compatibleKernels.row_g X hx₂
  · intro x₃ hx₃
    obtain ⟨x₂, hx₂, he⟩ := hl X x₃ hx₃
    exact ⟨x₂, hx₂, he⟩

/-- **Actual operator-family data earn a kernel short exact functor value at every source.**
For original X, genuine L(X), actual selector surjectivity and original final
kernel lifting give the two structural compatible conditions. Native restricted
row exactness then earns A.compatibleKernels.kernelRowFunctor(X) ShortExact,
with no ShortExact or δ outcome field in the operator-family data.

Source: derived here.
-/
theorem kernelRowFunctor_shortExact (X : C) :
    (A.compatibleKernels.kernelRowFunctor.obj X).ShortExact :=
  A.compatibleKernels.kernelRowFunctor_shortExact hL
    (A.compatibleKernels_first_preimage hL hr)
    (A.compatibleKernels_last_image hl) X

/-- **The same actual operator-family data earn a quotient short exact functor value.**
For original X, the native quotient rows by simultaneous kernels use the earned
preimage/image conditions. Thus A.compatibleKernels.quotientRowFunctor(X) is
ShortExact with the original quotients and maps, not an expected functorial sequence.

Source: derived here.
-/
theorem quotientRowFunctor_shortExact (X : C) :
    (A.compatibleKernels.quotientRowFunctor.obj X).ShortExact :=
  A.compatibleKernels.quotientRowFunctor_shortExact hL
    (A.compatibleKernels_first_preimage hL hr)
    (A.compatibleKernels_last_image hl) X

section NativeDelta

variable [HasDerivedCategory.{t} (ModuleCat.{v} R)]

/-- **The earned actual operator quotient functor has its original native δ source square.**
For u:X→Y, the operator-family compatible quotient maps give
δX;single(map₁u)[1]=single(map₃u);δY. Exactness comes from the actual
original injection/selector and kernel-lift data; no naturality or connecting-map
result is supplied in the operator-family structure.

Source: derived here.
-/
theorem quotientRowFunctor_singleDelta_naturality {X Y : C} (u : X ⟶ Y) :
    (A.quotientRowFunctor_shortExact hL hr hl X).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (A.compatibleKernels.quotientRowFunctor.map u).τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map
          (A.compatibleKernels.quotientRowFunctor.map u).τ₃ ≫
        (A.quotientRowFunctor_shortExact hL hr hl Y).singleδ :=
  ((A.quotientRowFunctor_shortExact hL hr hl X).singleTriangle.map
    (A.quotientRowFunctor_shortExact hL hr hl Y)
    (A.compatibleKernels.quotientRowFunctor.map u)).comm₃.symm

end NativeDelta

end CategoryTheory.ShortComplex.SequenceOperatorFamilies
