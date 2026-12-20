/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarMiddleMaps
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Additive readout of arbitrary middle maps between coprime exact rows

The unique full row extension of an original middle map identifies the two
Hom groups additively. Its inverse therefore preserves zero, sums, negatives,
and integer coefficient actions. This identification is constructed from
actual exactness and endpoint annihilators.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S T : ShortComplex C} (n m a b : ℤ)
variable (hS : S.ShortExact) (hT : T.ShortExact)
variable (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 T.X₃ = 0)

include hS hT hn hm in
/-- Original middle evaluation is an additive equivalence on the actual row Hom groups. -/
def coprimeMiddleHomAddEquiv (hbez : a * n + b * m = 1) :
    (S ⟶ T) ≃+ (S.X₂ ⟶ T.X₂) where
  toFun φ := φ.τ₂
  invFun β := coprimeMiddleRowHom n m a b hS hT hn hm hbez β
  left_inv φ :=
    (coprimeMiddleRowHom_unique n m a b hS hT hn hm hbez φ.τ₂ φ rfl).symm
  right_inv β := rfl
  map_add' φ ψ := rfl

/-- The additive readout is the original middle component. -/
@[simp] theorem coprimeMiddleHomAddEquiv_apply (hbez : a * n + b * m = 1)
    (φ : S ⟶ T) : coprimeMiddleHomAddEquiv n m a b hS hT hn hm hbez φ = φ.τ₂ := rfl

/-- The inverse additive readout is the native exact row extension. -/
@[simp] theorem coprimeMiddleHomAddEquiv_symm_apply (hbez : a * n + b * m = 1)
    (β : S.X₂ ⟶ T.X₂) :
    (coprimeMiddleHomAddEquiv n m a b hS hT hn hm hbez).symm β =
      coprimeMiddleRowHom n m a b hS hT hn hm hbez β := rfl

/-- The original zero middle map has zero full row extension. -/
@[simp] theorem coprimeMiddleRowHom_zero (hbez : a * n + b * m = 1) :
    coprimeMiddleRowHom n m a b hS hT hn hm hbez 0 = 0 :=
  (coprimeMiddleHomAddEquiv n m a b hS hT hn hm hbez).symm.map_zero

/-- Full row extension preserves sums of original middle maps. -/
@[simp] theorem coprimeMiddleRowHom_add (hbez : a * n + b * m = 1)
    (β γ : S.X₂ ⟶ T.X₂) :
    coprimeMiddleRowHom n m a b hS hT hn hm hbez (β + γ) =
      coprimeMiddleRowHom n m a b hS hT hn hm hbez β +
        coprimeMiddleRowHom n m a b hS hT hn hm hbez γ :=
  (coprimeMiddleHomAddEquiv n m a b hS hT hn hm hbez).symm.map_add β γ

/-- Full row extension preserves the original negative middle map. -/
@[simp] theorem coprimeMiddleRowHom_neg (hbez : a * n + b * m = 1)
    (β : S.X₂ ⟶ T.X₂) :
    coprimeMiddleRowHom n m a b hS hT hn hm hbez (-β) =
      -coprimeMiddleRowHom n m a b hS hT hn hm hbez β :=
  (coprimeMiddleHomAddEquiv n m a b hS hT hn hm hbez).symm.map_neg β

/-- Full row extension keeps the order of integer scalar and original middle map. -/
@[simp] theorem coprimeMiddleRowHom_zsmul (hbez : a * n + b * m = 1)
    (z : ℤ) (β : S.X₂ ⟶ T.X₂) :
    coprimeMiddleRowHom n m a b hS hT hn hm hbez (z • β) =
      z • coprimeMiddleRowHom n m a b hS hT hn hm hbez β :=
  (coprimeMiddleHomAddEquiv n m a b hS hT hn hm hbez).symm.map_zsmul z β

end CategoryTheory.ShortComplex
