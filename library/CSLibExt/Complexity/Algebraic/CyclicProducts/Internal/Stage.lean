/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Rivals
public import CSLibExt.Complexity.Algebraic.MatrixMultiplicationTensorBatches

/-!
# Rectangular products with deletions on two faces
-/

set_option autoImplicit false

@[expose] public section
namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal

open Finset MatrixMultiplicationTensor

noncomputable section

/-- A face consists of a batch index and two matrix indices. -/
abbrev Face (t a b : ℕ) := Fin t × Fin a × Fin b
/-- A point consists of a batch index and three matrix indices. -/
abbrev Point (t a b c : ℕ) := Fin t × Fin a × Fin b × Fin c

/-- A triangle requires a common batch index and cyclic agreement of adjacent matrix indices. -/
def Triangle {t a b c : ℕ} (x : Face t a b) (y : Face t b c) (z : Face t c a) : Prop :=
  x.1 = y.1 ∧ y.1 = z.1 ∧ x.2.2 = y.2.1 ∧ y.2.2 = z.2.1 ∧ z.2.2 = x.2.1

open scoped Classical in
/-- Count points whose middle face is outside `U` or whose last face is outside `V`. -/
def gaps {t a b c : ℕ} (U : Set (Face t b c)) (V : Set (Face t c a)) :=
  #{p : Point t a b c | (p.1, p.2.2) ∉ U ∨ (p.1, p.2.2.2, p.2.1) ∉ V}

/-- Project a product face to its outer batch and matrix indices. -/
def high {t a b t' a' b' : ℕ} (x : Face (t * t') (a * a') (b * b')) : Face t a b :=
  ((finProdFinEquiv.symm x.1).1, outer x.2)

/-- Project a product face to its inner batch and matrix indices. -/
def low {t a b t' a' b' : ℕ} (x : Face (t * t') (a * a') (b * b')) : Face t' a' b' :=
  ((finProdFinEquiv.symm x.1).2, MatrixMultiplicationTensor.inner x.2)

/-- Three product faces form a triangle exactly when their outer and inner projections both form
triangles. -/
theorem triangle_product {t a b c t' a' b' c' : ℕ}
    (x : Face (t * t') (a * a') (b * b')) (y : Face (t * t') (b * b') (c * c'))
    (z : Face (t * t') (c * c') (a * a')) :
    Triangle x y z ↔ Triangle (high x) (high y) (high z) ∧ Triangle (low x) (low y) (low z) := by
  have split {m n : ℕ} (i j : Fin (m * n)) : i = j ↔
      (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
      (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 :=
    finProdFinEquiv.symm.injective.eq_iff.symm.trans Prod.ext_iff
  simp only [Triangle, high, low, outer, MatrixMultiplicationTensor.inner, split]
  tauto

variable {t a b c : ℕ}

/-- Keep the batch index and the second and third matrix indices. -/
def mid (p : Point t a b c) : Face t b c := (p.1, p.2.2)
/-- Keep the batch index and the third and first matrix indices in that order. -/
def last (p : Point t a b c) : Face t c a := (p.1, p.2.2.2, p.2.1)
/-- Keep the batch index and the first two matrix indices. -/
def first (p : Point t a b c) : Face t a b := (p.1, p.2.1, p.2.2.1)

/-- A stage specifies three types and a ternary relation on them. -/
structure Stage where
  X : Type
  Y : Type
  Z : Type
  rel : X → Y → Z → Prop

/-- The stage relation on the three face maps must agree with the triangle test when the middle
and last faces belong to `U` and `V` respectively. -/
def Stage.Reads (W : Stage) (L : Face t a b → W.X) (M : Face t b c → W.Y)
    (D : Face t c a → W.Z) (U : Set (Face t b c)) (V : Set (Face t c a)) : Prop :=
  ∀ x y z, y ∈ U → z ∈ V → (W.rel (L x) (M y) (D z) ↔ Triangle x y z)

end
end Cslib.Complexity.Algebraic.CyclicProducts.Internal
