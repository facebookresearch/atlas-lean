/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import MathlibExt.Algebra.Homology.Homotopy.DegreewiseProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Countable

/-!
# Products of K-injective complexes

Nullhomotopies into the factors are assembled using the degreewise product
cones. This applies to arbitrary K-injective cochain complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex

/-- Native degreewise products give countable products of complexes. -/
instance hasCountableProducts_of_base {C : Type*} [Category* C] [HasZeroMorphisms C]
    {I : Type*} (c : ComplexShape I) [HasCountableProducts C] :
    HasCountableProducts (HomologicalComplex C c) where
  out J := by infer_instance

end HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- A degreewise product of K-injective complexes is K-injective. -/
lemma isKInjective_of_degreewiseProduct {α : Type*}
    (L : α → CochainComplex C ℤ) (p : Fan L)
    (hp : ∀ n, IsLimit ((HomologicalComplex.eval C (ComplexShape.up ℤ) n).mapCone p))
    (hL : ∀ a, (L a).IsKInjective) : p.pt.IsKInjective where
  nonempty_homotopy_zero {K} f hK := by
    let h : ∀ a, Homotopy (f ≫ p.proj a) ((0 : K ⟶ p.pt) ≫ p.proj a) :=
      fun a => by
        letI : (L a).IsKInjective := hL a
        simpa only [zero_comp] using
          (IsKInjective.homotopyZero (f ≫ p.proj a) hK)
    exact ⟨Homotopy.ofDegreewiseProduct L p hp h⟩

/-- The categorical product of a family of K-injective cochain complexes is
K-injective whenever the underlying category has products of this shape. -/
lemma isKInjective_pi {α : Type*} [HasProductsOfShape α C]
    (L : α → CochainComplex C ℤ) (hL : ∀ a, (L a).IsKInjective) :
    (∏ᶜ L).IsKInjective := by
  exact isKInjective_of_degreewiseProduct L (limit.cone (Discrete.functor L))
    (fun n => isLimitOfPreserves
      (HomologicalComplex.eval C (ComplexShape.up ℤ) n) (limit.isLimit _)) hL

/-- A countable product of K-injective cochain complexes is K-injective. -/
lemma isKInjective_countableProduct [HasProductsOfShape ℕ C]
    (L : ℕ → CochainComplex C ℤ) (hL : ∀ n, (L n).IsKInjective) :
    (∏ᶜ L).IsKInjective :=
  isKInjective_pi L hL

end CochainComplex
