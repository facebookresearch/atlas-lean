/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.CofibrantBalancedTensor

/-!
# Tests for balanced tensor products with cofibrant DG modules
-/

open CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.CofibrantBalancedTensor

universe u

variable {k : Type u} [CommRing k] (D : DGAlgebra k)
  (hD : (β_ D.X D.X).hom ≫ MonObj.mul (X := D.X) = MonObj.mul (X := D.X))

/-- The free module of rank one, as a presheaf. -/
private noncomputable def free : RightModule k (algebraCategory D) :=
  ⟨dgRepresentable k (C := algebraCategory D) PUnit.unit⟩

include hD in
-- The free module of rank one is cofibrant, so tensoring with it preserves acyclic modules.
example (X : DGMod D) (hX : X.X.Acyclic) : (tens (ofRight (free D)) X).Acyclic :=
  tens_acyclic hD (free D) (isCofibrantModule_dgRepresentable (C := algebraCategory D) PUnit.unit) hX

-- The quotient map moves a scalar from one factor to the other, with the Koszul sign.
example (Y X : DGMod D) {a b c m n t : ℤ} (h₁ : a + b = m) (h₂ : m + c = t) (h₃ : b + c = n)
    (h₄ : a + n = t) (y : Y.X.X a) (r : D.X.X b) (x : X.X.X c) :
    (tensπ Y X).f t (tmul h₂ (Y.smul (by omega) r y) x) =
      (a * b).negOnePow • (tensπ Y X).f t (tmul h₄ y (X.smul h₃ r x)) :=
  (balanced_iff _).1 (tensπ_balance Y X) a b c m n t h₁ h₂ h₃ h₄ y r x
