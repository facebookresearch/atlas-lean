/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import MathlibExt.CategoryTheory.Preadditive.CountableTriangularProduct

/-!
# Product coordinates of complex morphisms

Projection equations determine each component of a complex morphism in given
countable-product coordinates. The equations retain the original component
map and both coordinate isomorphisms, for an arbitrary complex shape.
Invertible diagonal entries and finite earlier-row entries then earn the
component isomorphisms and the original complex morphism's invertibility.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uι

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type uι} {c : ComplexShape ι} {A B : HomologicalComplex C c}

/-- Projection equations identify the original component with the product
lift in the two specified degreewise coordinate charts. -/
theorem component_eq_of_pi_rows (φ : A ⟶ B) (X Y : ι → ℕ → C)
    [∀ i, HasProduct (X i)] [∀ i, HasProduct (Y i)]
    (a : ∀ i, A.X i ≅ ∏ᶜ (X i)) (b : ∀ i, B.X i ≅ ∏ᶜ (Y i))
    (r : ∀ i n, (∏ᶜ (X i)) ⟶ Y i n)
    (h : ∀ i n, φ.f i ≫ (b i).hom ≫ Pi.π (Y i) n = (a i).hom ≫ r i n) (i : ι) :
    φ.f i = (a i).hom ≫ Pi.lift (r i) ≫ (b i).inv := by
  have hr : φ.f i ≫ (b i).hom = (a i).hom ≫ Pi.lift (r i) := by
    apply Pi.hom_ext
    intro n
    simpa only [Category.assoc, Pi.lift_comp_π] using h i n
  simpa only [Category.assoc] using (Iso.eq_comp_inv (b i)).mpr hr

/-- The original component equals the earned lower-triangular product map
in its two supplied coordinate charts. -/
theorem component_eq_of_lowerTriangular_pi_rows (φ : A ⟶ B) (X Y : ι → ℕ → C)
    [∀ i, HasProduct (X i)] [∀ i, HasProduct (Y i)]
    (a : ∀ i, A.X i ≅ ∏ᶜ (X i)) (b : ∀ i, B.X i ≅ ∏ᶜ (Y i))
    (d : ∀ i n, X i n ≅ Y i n)
    (off : ∀ i n, (k : Fin n) → X i k.val ⟶ Y i n)
    (h : ∀ i n, φ.f i ≫ (b i).hom ≫ Pi.π (Y i) n =
      (a i).hom ≫ (Pi.π (X i) n ≫ (d i n).hom +
        ∑ k : Fin n, Pi.π (X i) k.val ≫ off i n k)) (i : ι) :
    φ.f i = (a i).hom ≫ (Pi.lowerTriangularIso (X i) (Y i) (d i) (off i)).hom ≫
      (b i).inv := by
  exact component_eq_of_pi_rows φ X Y a b
    (fun i n => Pi.lowerTriangularRow (X i) (Y i) (d i) (off i) n) h i

/-- Actual lower-triangular component equations with invertible diagonals
make a morphism of complexes invertible in any shape and preadditive category. -/
theorem isIso_of_lowerTriangular_pi_rows (φ : A ⟶ B) (X Y : ι → ℕ → C)
    [∀ i, HasProduct (X i)] [∀ i, HasProduct (Y i)]
    (a : ∀ i, A.X i ≅ ∏ᶜ (X i)) (b : ∀ i, B.X i ≅ ∏ᶜ (Y i))
    (d : ∀ i n, X i n ≅ Y i n)
    (off : ∀ i n, (k : Fin n) → X i k.val ⟶ Y i n)
    (h : ∀ i n, φ.f i ≫ (b i).hom ≫ Pi.π (Y i) n =
      (a i).hom ≫ (Pi.π (X i) n ≫ (d i n).hom +
        ∑ k : Fin n, Pi.π (X i) k.val ≫ off i n k)) : IsIso φ := by
  letI : ∀ i, IsIso (φ.f i) := fun i => by
    rw [component_eq_of_lowerTriangular_pi_rows φ X Y a b d off h i]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components φ

end HomologicalComplex
