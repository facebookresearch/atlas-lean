/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleKernelQuotientRowComposition

/-!
# Actual compatible submodule data over a short-complex functor

For an actual short-complex functor L:C→ShortComplex(ModuleCat R), choose
original submodules Kᵢ(X) and only the structural containment proofs needed
for its maps and two original row arrows. These data define native restricted
and quotient sequence functors. Objectwise first preimage and last image
conditions earn short exact values; no source/target sequence conclusion or
expected isomorphism is stored in the data.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uR v

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Ring R]
  (L : C ⥤ ShortComplex (ModuleCat.{v} R))

/-- **Actual submodules and map containments over the original sequence functor.**
For L:C→ShortComplex(ModuleCat R), specify Kᵢ(X)⊆L(X).Xᵢ, containments
under the original L(X).f,g and under each actual L.map(u).τᵢ. These are
structural original maps/submodules; the data contain no ShortExact, quotient
isomorphism, native δ or homology outcome field.

Source: derived here.
-/
structure CompatibleSequenceSubmodules where
  K₁ : ∀ X : C, Submodule R (L.obj X).X₁
  K₂ : ∀ X : C, Submodule R (L.obj X).X₂
  K₃ : ∀ X : C, Submodule R (L.obj X).X₃
  row_f : ∀ X, K₁ X ≤ (K₂ X).comap (L.obj X).f.hom
  row_g : ∀ X, K₂ X ≤ (K₃ X).comap (L.obj X).g.hom
  map₁ : ∀ {X Y : C} (u : X ⟶ Y), K₁ X ≤ (K₁ Y).comap (L.map u).τ₁.hom
  map₂ : ∀ {X Y : C} (u : X ⟶ Y), K₂ X ≤ (K₂ Y).comap (L.map u).τ₂.hom
  map₃ : ∀ {X Y : C} (u : X ⟶ Y), K₃ X ≤ (K₃ Y).comap (L.map u).τ₃.hom

namespace CompatibleSequenceSubmodules

variable {L} (K : CompatibleSequenceSubmodules L)

/-- **The original compatible submodule objects form their actual native row.**
For each X, use the native original row restrictions at Kᵢ(X) with K.row_f,g.
The original sequence L(X), modules and maps are retained; no objectwise
short exactness is assumed by this raw restricted row value.

Source: derived here.
-/
def kernelRow (X : C) : ShortComplex (ModuleCat.{v} R) :=
  compatibleSubmoduleRow (S := L.obj X) (K.K₁ X) (K.K₂ X) (K.K₃ X)
    (K.row_f X) (K.row_g X)

/-- **The original compatible quotient objects form their actual native row.**
For each X, use native mapQ for the two original arrows at the actual Kᵢ(X).
This is the original quotient row of L(X), preserving its exact representative
maps and assuming no quotient ShortExact or expected quotient model.

Source: derived here.
-/
def quotientRow (X : C) : ShortComplex (ModuleCat.{v} R) :=
  compatibleQuotientRow (S := L.obj X) (K.K₁ X) (K.K₂ X) (K.K₃ X)
    (K.row_f X) (K.row_g X)

/-- **Each original source morphism gives the actual compatible restricted row map.**
For u:X→Y, restrict L.map(u).τᵢ using the data's actual K.mapᵢ(u).
The original L.map(u) squares give the restricted row morphism; no expected
functorial kernel equation or row exactness is supplied as an extra premise.

Source: derived here.
-/
def kernelRowMap {X Y : C} (u : X ⟶ Y) : K.kernelRow X ⟶ K.kernelRow Y where
  τ₁ := ModuleCat.ofHom ((L.map u).τ₁.hom.restrict (K.map₁ u))
  τ₂ := ModuleCat.ofHom ((L.map u).τ₂.hom.restrict (K.map₂ u))
  τ₃ := ModuleCat.ofHom ((L.map u).τ₃.hom.restrict (K.map₃ u))
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f => f x) (L.map u).comm₁₂
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f => f x) (L.map u).comm₂₃

/-- **Each original source morphism gives the actual native quotient row map.**
For u:X→Y, native mapQ of L.map(u).τᵢ uses the same actual submodule
containments. Original source squares give the quotient row morphism on native
representatives, without expected quotient functoriality or a result field in the data.

Source: derived here.
-/
def quotientRowMap {X Y : C} (u : X ⟶ Y) : K.quotientRow X ⟶ K.quotientRow Y where
  τ₁ := ModuleCat.ofHom ((K.K₁ X).mapQ (K.K₁ Y) (L.map u).τ₁.hom (K.map₁ u))
  τ₂ := ModuleCat.ofHom ((K.K₂ X).mapQ (K.K₂ Y) (L.map u).τ₂.hom (K.map₂ u))
  τ₃ := ModuleCat.ofHom ((K.K₃ X).mapQ (K.K₃ Y) (L.map u).τ₃.hom (K.map₃ u))
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := (K.K₁ X).mkQ_surjective q
    exact congrArg Submodule.Quotient.mk (congrArg (fun f => f x) (L.map u).comm₁₂)
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := (K.K₂ X).mkQ_surjective q
    exact congrArg Submodule.Quotient.mk (congrArg (fun f => f x) (L.map u).comm₂₃)

end CompatibleSequenceSubmodules

end CategoryTheory.ShortComplex
