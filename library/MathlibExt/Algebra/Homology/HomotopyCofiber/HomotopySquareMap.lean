/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCofiber

/-!
# Cofiber maps from homotopy-commuting squares

Let φ : F ⟶ G and φ' : F' ⟶ G' be morphisms of homological complexes.
Maps u : F ⟶ F' and v : G ⟶ G' need only satisfy a specified chain homotopy
from φ ≫ v to u ≫ φ'. The native null homotopy of φ' followed by its cofiber
inclusion then supplies a map from the cofiber of φ to the cofiber of φ'.

The map on the G component is v. On the shifted F component it has the
u component and the specified homotopy as an additional off-diagonal term.
The latter remains visible even when both u and v are zero.

Only the displayed cofibers and the predecessor condition on the complex
shape are required. All constructions use the native cofiber descent and
native inclusion/null-homotopy interfaces.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Preadditive

universe u v w

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G F' G' : HomologicalComplex C c}
  (φ : F ⟶ G) (φ' : F' ⟶ G')
  [HasHomotopyCofiber φ] [HasHomotopyCofiber φ']
  (hc : ∀ j, ∃ i, c.Rel i j)
  (u : F ⟶ F') (v : G ⟶ G')
  (h : Homotopy (φ ≫ v) (u ≫ φ'))

/-- The chosen square homotopy followed by the native target-cofiber null
homotopy makes φ followed by v and the target inclusion null homotopic. -/
def homotopySquareNull :
    Homotopy (φ ≫ (v ≫ inr φ')) 0 :=
  (Homotopy.ofEq (Category.assoc φ v (inr φ')).symm).trans
    ((h.compRight (inr φ')).trans
      ((Homotopy.ofEq (Category.assoc u φ' (inr φ'))).trans
        (((inrCompHomotopy φ' hc).compLeft u).trans
          (Homotopy.ofEq (by simp only [comp_zero])))))

/-- Its degree-(i,j) homotopy is the sum of the transported square homotopy
and the u transport of the native target-cofiber null homotopy. -/
lemma homotopySquareNull_hom (i j : ι) :
    (homotopySquareNull φ φ' hc u v h).hom i j =
      h.hom i j ≫ inrX φ' j +
        u.f i ≫ (inrCompHomotopy φ' hc).hom i j := by
  simp only [homotopySquareNull, Homotopy.trans, Homotopy.ofEq,
    Homotopy.compRight, Homotopy.compLeft, inr, zero_add, add_zero, add_assoc]

/-- The native cofiber descent map associated to the specified homotopy square. -/
def homotopySquareMap :
    homotopyCofiber φ ⟶ homotopyCofiber φ' :=
  desc φ (v ≫ inr φ') (homotopySquareNull φ φ' hc u v h)

/-- On the unshifted G summand, the cofiber map is v followed by the target
cofiber inclusion. -/
@[reassoc (attr := simp)]
lemma inr_homotopySquareMap :
    inr φ ≫ homotopySquareMap φ φ' hc u v h = v ≫ inr φ' := by
  exact inr_desc φ (v ≫ inr φ') (homotopySquareNull φ φ' hc u v h)

/-- The same unshifted component equation in each degree. -/
@[reassoc (attr := simp)]
lemma inrX_homotopySquareMap_f (j : ι) :
    inrX φ j ≫ (homotopySquareMap φ φ' hc u v h).f j =
      v.f j ≫ inrX φ' j := by
  simpa only [homotopySquareMap, comp_f, inr] using
    (inrX_desc_f φ (v ≫ inr φ')
      (homotopySquareNull φ φ' hc u v h) j)

/-- On the shifted F summand, the map is u together with the specified
homotopy correction. The relation is c.Rel j i because homotopies raise degree. -/
@[reassoc (attr := simp)]
lemma inlX_homotopySquareMap_f (i j : ι) (hij : c.Rel j i) :
    inlX φ i j hij ≫ (homotopySquareMap φ φ' hc u v h).f j =
      h.hom i j ≫ inrX φ' j + u.f i ≫ inlX φ' i j hij := by
  rw [homotopySquareMap, inlX_desc_f, homotopySquareNull_hom,
    inrCompHomotopy_hom]

/-- Projecting that shifted-input component to the unshifted target recovers
the square homotopy itself. This detects a nonzero correction. -/
@[reassoc (attr := simp)]
lemma inlX_homotopySquareMap_f_sndX (i j : ι) (hij : c.Rel j i) :
    inlX φ i j hij ≫ (homotopySquareMap φ φ' hc u v h).f j ≫ sndX φ' j =
      h.hom i j := by
  rw [← Category.assoc, inlX_homotopySquareMap_f, add_comp]
  simp only [Category.assoc, inrX_sndX, comp_id, inlX_sndX, comp_zero, add_zero]

/-- Projecting to the shifted target recovers the corresponding component of u. -/
@[reassoc (attr := simp)]
lemma inlX_homotopySquareMap_f_fstX (i j : ι) (hij : c.Rel j i) :
    inlX φ i j hij ≫ (homotopySquareMap φ φ' hc u v h).f j ≫ fstX φ' j i hij =
      u.f i := by
  rw [← Category.assoc, inlX_homotopySquareMap_f, add_comp]
  simp only [Category.assoc, inrX_fstX, comp_zero, inlX_fstX, comp_id, zero_add]

end HomologicalComplex.homotopyCofiber
