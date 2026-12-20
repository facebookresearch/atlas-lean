/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Component homotopies into a product of cochain complexes

The degreewise product universal property lifts a family of homotopies between
projected chain maps to a homotopy between the maps into the product vertex.
The homotopy components are determined by the product projections.
-/

@[expose] public noncomputable section

namespace Homotopy

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasProducts.{w} C]
  {α : Type w} (K : α → CochainComplex C ℤ)

/-- A family of component homotopies lifts to the product vertex. -/
def intoProduct {P A : CochainComplex C ℤ}
    (π : ∀ a, P ⟶ K a) (hp : IsLimit (Fan.mk P π))
    {f g : A ⟶ P} (ha : ∀ a, Homotopy (f ≫ π a) (g ≫ π a)) : Homotopy f g := by
  let hj (j : ℤ) : IsLimit (Fan.mk (P.X j) (fun a => (π a).f j)) :=
    isLimitFanMkObjOfIsLimit (HomologicalComplex.eval C (ComplexShape.up ℤ) j) K π hp
  let h (i j : ℤ) : A.X i ⟶ P.X j :=
    (hj j).lift (Fan.mk (A.X i) (fun a => (ha a).hom i j))
  have hπ (i j : ℤ) (a : α) : h i j ≫ (π a).f j = (ha a).hom i j :=
    (hj j).fac (Fan.mk (A.X i) (fun b => (ha b).hom i j)) ⟨a⟩
  refine { hom := h, zero := ?_, comm := ?_ }
  · intro i j hji
    apply Fan.IsLimit.hom_ext (hj j)
    intro a
    rw [hπ, (ha a).zero i j hji, Limits.zero_comp]
  · intro i
    apply Fan.IsLimit.hom_ext (hj i)
    intro a
    change f.f i ≫ (π a).f i =
      (A.d i ((ComplexShape.up ℤ).next i) ≫ h ((ComplexShape.up ℤ).next i) i +
        h i ((ComplexShape.up ℤ).prev i) ≫ P.d ((ComplexShape.up ℤ).prev i) i + g.f i) ≫
          (π a).f i
    rw [Preadditive.add_comp, Preadditive.add_comp, Category.assoc, hπ,
      Category.assoc, (π a).comm, ← Category.assoc, hπ]
    simpa only [HomologicalComplex.comp_f, dNext, prevD] using (ha a).comm i

end Homotopy
