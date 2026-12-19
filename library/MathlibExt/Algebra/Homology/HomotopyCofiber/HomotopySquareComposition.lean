/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomotopySquareMap

/-!
# Identity and composition of homotopy-square cofiber maps

The identity square carries the zero homotopy. Composing specified homotopy
squares transports the first homotopy through the second right endpoint map
and adds the second homotopy transported through the first left endpoint map.
The resulting cofiber map is the composition of the two constructed maps.

These identities retain the homotopy data. They follow from the native
cofiber component readers in a preadditive category.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Preadditive

universe u v w

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G F' G' F'' G'' : HomologicalComplex C c}

/-- The identity square has the zero homotopy between its two identity composites. -/
def identitySquareHomotopy (φ : F ⟶ G) :
    Homotopy (φ ≫ 𝟙 G) (𝟙 F ≫ φ) :=
  Homotopy.ofEq (by simp only [comp_id, id_comp])

variable (φ : F ⟶ G) [HasHomotopyCofiber φ]
  (hc : ∀ j, ∃ i, c.Rel i j)

/-- The cofiber map induced by the identity square is the identity morphism. -/
@[simp]
lemma homotopySquareMap_identity :
    homotopySquareMap φ φ hc (𝟙 F) (𝟙 G) (identitySquareHomotopy φ) =
      𝟙 (homotopyCofiber φ) := by
  apply HomologicalComplex.hom_ext
  intro j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · simp only [inlX_homotopySquareMap_f, identitySquareHomotopy,
        Homotopy.ofEq, HomologicalComplex.id_f, zero_comp, zero_add,
        id_comp, comp_id]
    · simp only [inrX_homotopySquareMap_f, HomologicalComplex.id_f,
        id_comp, comp_id]
  · apply ext_from_X' φ j hj
    simp only [inrX_homotopySquareMap_f, HomologicalComplex.id_f,
      id_comp, comp_id]

variable (φ' : F' ⟶ G') (φ'' : F'' ⟶ G'')
  [HasHomotopyCofiber φ'] [HasHomotopyCofiber φ'']
  (u : F ⟶ F') (v : G ⟶ G')
  (h : Homotopy (φ ≫ v) (u ≫ φ'))
  (u' : F' ⟶ F'') (v' : G' ⟶ G'')
  (h' : Homotopy (φ' ≫ v') (u' ≫ φ''))

/-- The specified homotopy of the composite square. Its two summands are the
first homotopy transported by v' and the second homotopy transported by u. -/
def compositionSquareHomotopy :
    Homotopy (φ ≫ (v ≫ v')) ((u ≫ u') ≫ φ'') :=
  (Homotopy.ofEq (Category.assoc φ v v').symm).trans
    ((h.compRight v').trans
      ((Homotopy.ofEq (Category.assoc u φ' v')).trans
        ((h'.compLeft u).trans
          (Homotopy.ofEq (Category.assoc u u' φ'').symm))))

/-- The homotopy component of a composed square is its two transported summands. -/
lemma compositionSquareHomotopy_hom (i j : ι) :
    (compositionSquareHomotopy φ φ' φ'' u v h u' v' h').hom i j =
      h.hom i j ≫ v'.f j + u.f i ≫ h'.hom i j := by
  simp only [compositionSquareHomotopy, Homotopy.trans, Homotopy.ofEq,
    Homotopy.compRight, Homotopy.compLeft, zero_add, add_zero, add_assoc]

/-- Cofiber maps compose using the transported sum of the specified square
homotopies. No vanishing of either homotopy correction is assumed. -/
lemma homotopySquareMap_comp :
    homotopySquareMap φ φ' hc u v h ≫
        homotopySquareMap φ' φ'' hc u' v' h' =
      homotopySquareMap φ φ'' hc (u ≫ u') (v ≫ v')
        (compositionSquareHomotopy φ φ' φ'' u v h u' v' h') := by
  apply HomologicalComplex.hom_ext
  intro j
  simp only [HomologicalComplex.comp_f]
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · simp only [inlX_homotopySquareMap_f_assoc,
        inlX_homotopySquareMap_f, inrX_homotopySquareMap_f,
        inrX_homotopySquareMap_f_assoc, compositionSquareHomotopy_hom,
        HomologicalComplex.comp_f, Category.assoc, comp_add, add_comp,
        add_assoc]
    · simp only [inrX_homotopySquareMap_f_assoc,
        inrX_homotopySquareMap_f, HomologicalComplex.comp_f, Category.assoc]
  · apply ext_from_X' φ j hj
    simp only [inrX_homotopySquareMap_f_assoc,
      inrX_homotopySquareMap_f, HomologicalComplex.comp_f, Category.assoc]

end HomologicalComplex.homotopyCofiber
