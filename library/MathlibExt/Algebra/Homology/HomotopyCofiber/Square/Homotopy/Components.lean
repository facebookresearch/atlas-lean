/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Data
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Components

/-!
# Components of the cofiber map of a filled square

The original source map gives the first diagonal component, the original target
map gives the second, and the chosen homotopy gives the positive off-diagonal
component. At a missing successor the original target component is the whole
map. Only the binary biproducts already supplied by the two cofibers are used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.CofiberSquare.HomotopySquare

open CategoryTheory homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {A B A' B' : HomologicalComplex C c}
  {φ : A ⟶ B} {ψ : A' ⟶ B'}
  [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]

/-- The original two maps and positive correction give the actual cofiber component. -/
def mapX (s : HomotopySquare φ ψ) (j : ι) :
    (homotopyCofiber φ).X j ⟶ (homotopyCofiber ψ).X j :=
  if hj : c.Rel j (c.next j) then
    fstX φ j (c.next j) hj ≫
        (s.left.f (c.next j) ≫ inlX ψ (c.next j) j hj +
          s.homotopy.hom (c.next j) j ≫ inrX ψ j) +
      sndX φ j ≫ s.right.f j ≫ inrX ψ j
  else sndX φ j ≫ s.right.f j ≫ inrX ψ j

/-- At a missing successor the original target map determines the whole component. -/
lemma mapX_of_not_next (s : HomotopySquare φ ψ) (j : ι)
    (hj : ¬ c.Rel j (c.next j)) :
    s.mapX j = sndX φ j ≫ s.right.f j ≫ inrX ψ j := by
  simp only [mapX, dif_neg hj]

/-- Every original first inclusion reads the source map and positive homotopy correction. -/
@[reassoc]
lemma inlX_mapX (s : HomotopySquare φ ψ) (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ s.mapX j =
      s.left.f i ≫ inlX ψ i j hji + s.homotopy.hom i j ≫ inrX ψ j := by
  have hi : c.next j = i := c.next_eq' hji
  subst i
  simp only [mapX, dif_pos hji, Preadditive.comp_add, ← Category.assoc,
    inlX_fstX, inlX_sndX, Category.id_comp, zero_comp, add_zero]

/-- Every original second inclusion reads the target map without a correction. -/
@[reassoc]
lemma inrX_mapX (s : HomotopySquare φ ψ) (j : ι) :
    inrX φ j ≫ s.mapX j = s.right.f j ≫ inrX ψ j := by
  by_cases hj : c.Rel j (c.next j)
  · simp only [mapX, dif_pos hj, Preadditive.comp_add, ← Category.assoc,
      inrX_fstX, inrX_sndX, zero_comp, Category.id_comp, zero_add]
  · simp only [mapX, dif_neg hj, ← Category.assoc, inrX_sndX, Category.id_comp]

/-- The first target projection reads exactly the original first diagonal map. -/
@[reassoc]
lemma mapX_fstX (s : HomotopySquare φ ψ) (i j : ι) (hij : c.Rel i j) :
    s.mapX i ≫ fstX ψ i j hij = fstX φ i j hij ≫ s.left.f j := by
  have hj : c.next i = j := c.next_eq' hij
  subst j
  simp only [mapX, dif_pos hij, Preadditive.add_comp, Preadditive.comp_add,
    Category.assoc, inlX_fstX, inrX_fstX, Category.comp_id,
    comp_zero, zero_comp, add_zero]

/-- The second target projection retains the original correction and second diagonal map. -/
lemma mapX_sndX (s : HomotopySquare φ ψ) (j : ι) (hj : c.Rel j (c.next j)) :
    s.mapX j ≫ sndX ψ j =
      fstX φ j (c.next j) hj ≫ s.homotopy.hom (c.next j) j +
        sndX φ j ≫ s.right.f j := by
  simp only [mapX, dif_pos hj, Preadditive.add_comp, Preadditive.comp_add,
    Category.assoc, inlX_sndX, inrX_sndX, Category.comp_id,
    comp_zero, zero_comp, zero_add]

/-- At a missing successor the second target projection retains the whole original target map. -/
lemma mapX_sndX_of_not_next (s : HomotopySquare φ ψ) (j : ι)
    (hj : ¬ c.Rel j (c.next j)) :
    s.mapX j ≫ sndX ψ j = sndX φ j ≫ s.right.f j := by
  simp only [mapX, dif_neg hj, Category.assoc, inrX_sndX, Category.comp_id]

/-- Two filled squares have equal first-inclusion readouts when their original components agree. -/
lemma inlX_mapX_eq {s t : HomotopySquare φ ψ} (i j : ι) (hji : c.Rel j i)
    (hl : s.left.f i = t.left.f i) (hh : s.homotopy.hom i j = t.homotopy.hom i j) :
    inlX φ i j hji ≫ s.mapX j = inlX φ i j hji ≫ t.mapX j := by
  rw [inlX_mapX, inlX_mapX, hl, hh]

/-- Two filled squares have equal second-inclusion readouts when their original target components agree. -/
lemma inrX_mapX_eq {s t : HomotopySquare φ ψ} (j : ι)
    (hr : s.right.f j = t.right.f j) :
    inrX φ j ≫ s.mapX j = inrX φ j ≫ t.mapX j := by
  rw [inrX_mapX, inrX_mapX, hr]

end HomologicalComplex.CofiberSquare.HomotopySquare
