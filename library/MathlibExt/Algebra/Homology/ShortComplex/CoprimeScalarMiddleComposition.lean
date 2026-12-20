/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarMiddleAdditive

/-!
# Composition and coefficient independence of exact middle extensions

Unique full row extension preserves the identity and the original composition
of middle maps. The extension is independent of the Bezout coefficients used
to prove the cross term zero. All statements concern the actual original row
maps and retain only the endpoint annihilators needed by the displayed maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S T U : ShortComplex C} (n m a b : ℤ)

/-- Original middle identity extends to the actual identity of a coprime exact row. -/
@[simp] theorem coprimeMiddleRowHom_id (hS : S.ShortExact)
    (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 S.X₃ = 0)
    (hbez : a * n + b * m = 1) :
    coprimeMiddleRowHom n m a b hS hS hn hm hbez (𝟙 S.X₂) = 𝟙 S := by
  symm
  exact coprimeMiddleRowHom_unique n m a b hS hS hn hm hbez (𝟙 S.X₂) (𝟙 S) rfl

/-- Exact middle extension preserves the original order of composition. -/
@[simp] theorem coprimeMiddleRowHom_comp
    (hS : S.ShortExact) (hT : T.ShortExact) (hU : U.ShortExact)
    (hnS : n • 𝟙 S.X₁ = 0) (hnT : n • 𝟙 T.X₁ = 0)
    (hmT : m • 𝟙 T.X₃ = 0) (hmU : m • 𝟙 U.X₃ = 0)
    (hbez : a * n + b * m = 1) (β : S.X₂ ⟶ T.X₂) (γ : T.X₂ ⟶ U.X₂) :
    coprimeMiddleRowHom n m a b hS hU hnS hmU hbez (β ≫ γ) =
      coprimeMiddleRowHom n m a b hS hT hnS hmT hbez β ≫
        coprimeMiddleRowHom n m a b hT hU hnT hmU hbez γ := by
  symm
  exact coprimeMiddleRowHom_unique n m a b hS hU hnS hmU hbez (β ≫ γ)
    (coprimeMiddleRowHom n m a b hS hT hnS hmT hbez β ≫
      coprimeMiddleRowHom n m a b hT hU hnT hmU hbez γ) rfl

/-- Different primitive Bezout coefficients give the same original full row map. -/
theorem coprimeMiddleRowHom_independent_of_bezout
    (hS : S.ShortExact) (hT : T.ShortExact)
    (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 T.X₃ = 0)
    (a' b' : ℤ) (hbez : a * n + b * m = 1) (hbez' : a' * n + b' * m = 1)
    (β : S.X₂ ⟶ T.X₂) :
    coprimeMiddleRowHom n m a b hS hT hn hm hbez β =
      coprimeMiddleRowHom n m a' b' hS hT hn hm hbez' β := by
  symm
  exact coprimeMiddleRowHom_unique n m a b hS hT hn hm hbez β
    (coprimeMiddleRowHom n m a' b' hS hT hn hm hbez' β) rfl

/-- The additive readouts are independent of the original Bezout coefficient choices. -/
theorem coprimeMiddleHomAddEquiv_symm_independent
    (hS : S.ShortExact) (hT : T.ShortExact)
    (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 T.X₃ = 0)
    (a' b' : ℤ) (hbez : a * n + b * m = 1) (hbez' : a' * n + b' * m = 1) :
    (coprimeMiddleHomAddEquiv n m a b hS hT hn hm hbez).symm =
      (coprimeMiddleHomAddEquiv n m a' b' hS hT hn hm hbez').symm := by
  apply AddEquiv.ext
  intro β
  exact coprimeMiddleRowHom_independent_of_bezout n m a b hS hT hn hm
    a' b' hbez hbez' β

end CategoryTheory.ShortComplex
