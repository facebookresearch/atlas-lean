/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic
public meta import Mathlib.Tactic.Abel

/-!
# A section of the signed sequential difference from actual bonding sections

For an actual limiting product fan, right inverses of the bonding maps give a
right inverse of identity minus shift. Its rows are finite recursive maps:
the next row is the current row minus the original projection, followed by
the given bonding section. The construction works in a preadditive category
and does not use exactness of countable products.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
    {X : ℕ → C} {P : C}

/-- The next finite section row uses the previous row and the original projection. -/
def splitSequentialDifferenceRow (π : ∀ n, P ⟶ X n) (s : ∀ n, X n ⟶ X (n + 1)) :
    ∀ n, P ⟶ X n
  | 0 => 0
  | n + 1 => (splitSequentialDifferenceRow π s n - π n) ≫ s n

private lemma splitDifferenceRow_equation (π : ∀ n, P ⟶ X n)
    (t : ∀ n, X (n + 1) ⟶ X n) (s : ∀ n, X n ⟶ X (n + 1))
    (hs : ∀ n, s n ≫ t n = 𝟙 _) (n : ℕ) :
    splitSequentialDifferenceRow π s n - splitSequentialDifferenceRow π s (n + 1) ≫ t n =
      π n := by
  change splitSequentialDifferenceRow π s n -
    ((splitSequentialDifferenceRow π s n - π n) ≫ s n) ≫ t n = π n
  rw [Category.assoc, hs n, Category.comp_id]
  abel

/-- The given product fan lifts the finite recursive difference-section rows. -/
def splitSequentialDifferenceSection (π : ∀ n, P ⟶ X n)
    (hP : IsLimit (Fan.mk P π)) (s : ∀ n, X n ⟶ X (n + 1)) : P ⟶ P :=
  hP.lift (Fan.mk P (splitSequentialDifferenceRow π s))

/-- The section followed by the `n`th projection is the `n`th recursive row. -/
@[reassoc]
lemma splitSequentialDifferenceSection_π (π : ∀ n, P ⟶ X n)
    (hP : IsLimit (Fan.mk P π)) (s : ∀ n, X n ⟶ X (n + 1)) (n : ℕ) :
    splitSequentialDifferenceSection π hP s ≫ π n = splitSequentialDifferenceRow π s n :=
  hP.fac _ (Discrete.mk n)

/-- The actual identity-minus-shift characteristic gives the constructed right inverse. -/
lemma splitSequentialDifferenceSection_comp (π : ∀ n, P ⟶ X n)
    (hP : IsLimit (Fan.mk P π)) (d : P ⟶ P)
    (t : ∀ n, X (n + 1) ⟶ X n) (s : ∀ n, X n ⟶ X (n + 1))
    (hs : ∀ n, s n ≫ t n = 𝟙 _)
    (hd : ∀ n, d ≫ π n = π n - π (n + 1) ≫ t n) :
    splitSequentialDifferenceSection π hP s ≫ d = 𝟙 P := by
  apply hP.hom_ext
  intro j
  change (splitSequentialDifferenceSection π hP s ≫ d) ≫ π j.as = (𝟙 P) ≫ π j.as
  calc
    (splitSequentialDifferenceSection π hP s ≫ d) ≫ π j.as =
        splitSequentialDifferenceSection π hP s ≫
          (π j.as - π (j.as + 1) ≫ t j.as) := by rw [Category.assoc, hd]
    _ = (splitSequentialDifferenceSection π hP s ≫ π j.as) -
        (splitSequentialDifferenceSection π hP s ≫ π (j.as + 1)) ≫ t j.as := by
      rw [Preadditive.comp_sub, ← Category.assoc]
    _ = splitSequentialDifferenceRow π s j.as -
        splitSequentialDifferenceRow π s (j.as + 1) ≫ t j.as := by
      rw [splitSequentialDifferenceSection_π, splitSequentialDifferenceSection_π]
    _ = π j.as := splitDifferenceRow_equation π t s hs j.as
    _ = (𝟙 P) ≫ π j.as := (Category.id_comp _).symm

end CategoryTheory.Limits
