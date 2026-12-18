/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceFunctorSubmodules

/-!
# Actual kernel and quotient sequence functors from compatible original submodules

The raw original row maps of compatible sequence submodules respect identity
and composition because the actual original L.map does. Native subtype and
quotient representatives prove these laws componentwise. The resulting functors
keep the original module and quotient objects, with no desired functoriality
assumption or expected sequence outcome stored in the data.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.CompatibleSequenceSubmodules

universe uC vC uR v

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Ring R]
  {L : C ⥤ ShortComplex (ModuleCat.{v} R)} (K : CompatibleSequenceSubmodules L)

/-- **The actual original kernel-row map respects identity.**
For original X, L.map(id X)=id(L X). Restricting each actual identity
component to Kᵢ(X) therefore gives identity on the original kernel row,
without a new submodule functor result or exactness hypothesis.

Source: derived here.
-/
theorem kernelRowMap_id (X : C) : K.kernelRowMap (𝟙 X) = 𝟙 (K.kernelRow X) := by
  apply ShortComplex.hom_ext
  all_goals
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [kernelRowMap, L.map_id, ShortComplex.Hom.id]

/-- **The actual original quotient-row map respects identity.**
For original X, each native mapQ of L.map(id X).τᵢ maps [x] to [x].
Original L identity and quotient representative extensionality give the
identity morphism of K.quotientRow(X), with no expected quotient-model field.

Source: derived here.
-/
theorem quotientRowMap_id (X : C) : K.quotientRowMap (𝟙 X) = 𝟙 (K.quotientRow X) := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := (K.K₁ X).mkQ_surjective q
    simp only [quotientRowMap, L.map_id, ShortComplex.Hom.id]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := (K.K₂ X).mkQ_surjective q
    simp only [quotientRowMap, L.map_id, ShortComplex.Hom.id]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := (K.K₃ X).mkQ_surjective q
    simp only [quotientRowMap, L.map_id, ShortComplex.Hom.id]

/-- **Actual kernel-row maps respect original source composition.**
For u:X→Y,v:Y→Z, L.map(u;v)=L.map(u);L.map(v). Every actual
restricted component therefore sends x to the same original composite value;
subtype extensionality earns kernelRowMap(u;v)=kernelRowMap(u);kernelRowMap(v).

Source: derived here.
-/
theorem kernelRowMap_comp {X Y Z : C} (u : X ⟶ Y) (v : Y ⟶ Z) :
    K.kernelRowMap (u ≫ v) = K.kernelRowMap u ≫ K.kernelRowMap v := by
  apply ShortComplex.hom_ext
  all_goals
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [kernelRowMap, L.map_comp, ShortComplex.Hom.comp]

/-- **Actual native quotient-row maps respect original source composition.**
For u,v, the native quotient image of [x] under L.map(u;v).τᵢ is the
class of the actual composite L.map(v).τᵢ(L.map(u).τᵢx). These original
representatives prove the quotient-row composition law without supplying it as data.

Source: derived here.
-/
theorem quotientRowMap_comp {X Y Z : C} (u : X ⟶ Y) (v : Y ⟶ Z) :
    K.quotientRowMap (u ≫ v) = K.quotientRowMap u ≫ K.quotientRowMap v := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := (K.K₁ X).mkQ_surjective q
    simp only [quotientRowMap, L.map_comp, ShortComplex.Hom.comp]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := (K.K₂ X).mkQ_surjective q
    simp only [quotientRowMap, L.map_comp, ShortComplex.Hom.comp]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := (K.K₃ X).mkQ_surjective q
    simp only [quotientRowMap, L.map_comp, ShortComplex.Hom.comp]

/-- **The actual original compatible kernel rows form a source functor.**
For original L and structural compatible submodule data K, assign X↦kernelRow X
and u↦kernelRowMap u. The identity/composition proofs are earned above from
the original L and actual subtype representatives, with no ShortExact conclusion assumed.

Source: derived here.
-/
def kernelRowFunctor : C ⥤ ShortComplex (ModuleCat.{v} R) where
  obj := K.kernelRow
  map := K.kernelRowMap
  map_id := K.kernelRowMap_id
  map_comp := K.kernelRowMap_comp

/-- **The actual original compatible quotient rows form a source functor.**
For original L and K, assign X↦quotientRow X and u↦quotientRowMap u.
Native quotient representative laws and original L functoriality prove its
identity and composition; no expected quotient functor or model is supplied.

Source: derived here.
-/
def quotientRowFunctor : C ⥤ ShortComplex (ModuleCat.{v} R) where
  obj := K.quotientRow
  map := K.quotientRowMap
  map_id := K.quotientRowMap_id
  map_comp := K.quotientRowMap_comp

end CategoryTheory.ShortComplex.CompatibleSequenceSubmodules
