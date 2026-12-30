/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.ProductTotalProjection

/-!
# Product total projection tests

These examples instantiate the product-total API with two integer-indexed
cochain directions and retain both signed summands of the differential.
-/

open CategoryTheory Opposite

variable {C : Type*} [Category* C] [Preadditive C]
  (K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  [K.HasTotal (ComplexShape.up ℤ)]

example {A : C} {n : ℤ}
    (f : ∀ i j, ComplexShape.π
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (i, j) = n →
        (A ⟶ unop ((K.X i).X j)))
    (i j : ℤ) (h : ComplexShape.π
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (i, j) = n) :
    K.liftProductTotal (ComplexShape.up ℤ) f ≫ K.πProductTotal (ComplexShape.up ℤ) i j n h =
      f i j h :=
  K.liftProductTotal_π (ComplexShape.up ℤ) f i j h

example (i j n n' : ℤ) (h : ComplexShape.π
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (i, j) = n') :
    ((K.total (ComplexShape.up ℤ)).unop).d n n' ≫ K.πProductTotal (ComplexShape.up ℤ) i j n' h =
      (K.d₁ (ComplexShape.up ℤ) i j n).unop + (K.d₂ (ComplexShape.up ℤ) i j n).unop :=
  K.πProductTotal_comp_directions (ComplexShape.up ℤ) i j n n' h
