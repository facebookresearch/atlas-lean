/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiberHomotopyMap

/-!
# Composition and extensionality of homotopy-square cofiber maps

In a preadditive category, two composable homotopy squares with homotopies
H₁:b₁∘φ₁ ∼ φ₂∘a₁ and H₂:b₂∘φ₂ ∼ φ₃∘a₂ paste to a homotopy
from (b₂∘b₁)∘φ₁ to φ₃∘(a₂∘a₁). Its component is
H_paste(i,j)=b₂,j ∘ H₁(i,j)+H₂(i,j) ∘ a₁,i.

For cofibers in a preadditive category with a zero object and binary
biproducts, a decidable shape relation and predecessors in every degree,
the map of the pasted square equals the composite of the two cofiber maps.
The identity square gives the identity cofiber map. For fixed vertical
maps, equality of the homotopy components H(i,j) on c.Rel(j,i) determines
the cofiber map.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

universe u v w

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F₁ G₁ F₂ G₂ F₃ G₃ : HomologicalComplex C c}
  (φ₁ : F₁ ⟶ G₁) (φ₂ : F₂ ⟶ G₂) (φ₃ : F₃ ⟶ G₃)
  (hc : ∀ j : ι, ∃ i, c.Rel i j)
  (a₁ : F₁ ⟶ F₂) (b₁ : G₁ ⟶ G₂) (a₂ : F₂ ⟶ F₃) (b₂ : G₂ ⟶ G₃)
  (H₁ : _root_.Homotopy (φ₁ ≫ b₁) (a₁ ≫ φ₂))
  (H₂ : _root_.Homotopy (φ₂ ≫ b₂) (a₂ ≫ φ₃))

/-- **Pasting homotopy squares.** Let $\mathcal C$ be a preadditive category, and let
$\varphi_r:F_r\to G_r$ for $r=1,2,3$ be maps of complexes of one shape. Suppose $a_1:F_1\to
F_2$, $b_1:G_1\to G_2$, $a_2:F_2\to F_3$, $b_2:G_2\to G_3$ and homotopies
$H_1:b_1\circ\varphi_1\simeq\varphi_2\circ a_1$ and $H_2:b_2\circ\varphi_2\simeq\varphi_3\circ
a_2$ are given. Their pasting is a homotopy $(b_2\circ
b_1)\circ\varphi_1\simeq\varphi_3\circ(a_2\circ a_1)$.

Source: derived here. -/
def composeMapHomotopy :
    _root_.Homotopy (φ₁ ≫ (b₁ ≫ b₂)) ((a₁ ≫ a₂) ≫ φ₃) :=
  (_root_.Homotopy.ofEq (Category.assoc φ₁ b₁ b₂).symm).trans
    ((H₁.compRight b₂).trans
      ((_root_.Homotopy.ofEq (Category.assoc a₁ φ₂ b₂)).trans
        ((H₂.compLeft a₁).trans
          (_root_.Homotopy.ofEq (Category.assoc a₁ a₂ φ₃).symm))))

omit [HasZeroObject C] [HasBinaryBiproducts C] [DecidableRel c.Rel] in
/-- **Components of a pasted homotopy square.** Let $\mathcal C$ be a preadditive category, and let
$\varphi_r:F_r\to G_r$ for $r=1,2,3$ be maps of complexes of one shape. For composable homotopy
squares $(a_1,b_1,H_1)$ and $(a_2,b_2,H_2)$, with $H_1:b_1\circ\varphi_1\simeq\varphi_2\circ
a_1$ and $H_2:b_2\circ\varphi_2\simeq\varphi_3\circ a_2$, their pasted homotopy has component
$H_{ij}=b_{2,j}\circ H_{1,ij}+H_{2,ij}\circ a_{1,i}$ for every pair of indices $i,j$.

Source: derived here. -/
theorem composeMapHomotopy_hom (i j : ι) :
    (composeMapHomotopy φ₁ φ₂ φ₃ a₁ b₁ a₂ b₂ H₁ H₂).hom i j =
      H₁.hom i j ≫ b₂.f j + a₁.f i ≫ H₂.hom i j := by
  simp only [composeMapHomotopy, _root_.Homotopy.trans_hom,
    _root_.Homotopy.ofEq_hom, _root_.Homotopy.compRight_hom,
    _root_.Homotopy.compLeft_hom, Pi.zero_apply,
    zero_add, add_zero]

omit [HasZeroObject C] in
/-- **Composition of homotopy-square cofiber maps.** Let $\mathcal C$ be a preadditive category with
binary biproducts, and let $c$ have decidable differential relation with every degree the target
of a differential. For maps $\varphi_1$, $\varphi_2$, $\varphi_3$ of complexes of shape $c$, let
$(a_1,b_1,H_1)$ be a homotopy square from $\varphi_1$ to $\varphi_2$ and $(a_2,b_2,H_2)$ one
from $\varphi_2$ to $\varphi_3$. Paste them into $(a_2\circ a_1,b_2\circ b_1,H)$, where
$H_{ij}=b_{2,j}\circ H_{1,ij}+H_{2,ij}\circ a_{1,i}$. The cofiber map of the pasted square is
$M(a_2,b_2,H_2)\circ M(a_1,b_1,H_1)$.

Source: derived here. -/
theorem mapOfHomotopy_comp :
    mapOfHomotopy φ₁ φ₃ hc (a₁ ≫ a₂) (b₁ ≫ b₂)
        (composeMapHomotopy φ₁ φ₂ φ₃ a₁ b₁ a₂ b₂ H₁ H₂) =
      mapOfHomotopy φ₁ φ₂ hc a₁ b₁ H₁ ≫ mapOfHomotopy φ₂ φ₃ hc a₂ b₂ H₂ := by
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ₁ (c.next j) j hj
    · simp only [HomologicalComplex.comp_f, inlX_mapOfHomotopy,
        inlX_mapOfHomotopy_assoc, composeMapHomotopy_hom,
        add_comp, comp_add, Category.assoc, inrX_mapOfHomotopy_assoc,
        inlX_mapOfHomotopy_assoc, add_assoc]
      rw [inrX_mapOfHomotopy]
    · simp only [HomologicalComplex.comp_f, inrX_mapOfHomotopy,
        inrX_mapOfHomotopy_assoc, Category.assoc]
  · apply ext_from_X' φ₁ j hj
    simp only [HomologicalComplex.comp_f, inrX_mapOfHomotopy,
      inrX_mapOfHomotopy_assoc, Category.assoc]

section Identity

variable {F G : HomologicalComplex C c} (φ : F ⟶ G)

omit [HasZeroObject C] in
/-- **Identity homotopy-square cofiber map.** Let $\mathcal C$ be a preadditive category with binary
biproducts, and let $c$ have decidable differential relation with every degree the target of a
differential. For a complex map $\varphi:F\to G$, the cofiber map of the identity square, with
vertical maps $\mathrm{id}_F$, $\mathrm{id}_G$ and homotopy components zero, is
$\mathrm{id}_{\operatorname{Cofib}(\varphi)}$.

Source: derived here. -/
@[simp]
theorem mapOfHomotopy_id :
    mapOfHomotopy φ φ hc (𝟙 F) (𝟙 G) (_root_.Homotopy.ofEq (by simp)) = 𝟙 _ := by
  rw [mapOfHomotopy_ofEq]
  have h : Arrow.homMk' (𝟙 F) (𝟙 G) (by simp) = 𝟙 (Arrow.mk φ) := rfl
  rw [h, mapArrowHom_id]

end Identity

section Extensionality

variable {F G F' G' : HomologicalComplex C c}
  (φ : F ⟶ G) (ψ : F' ⟶ G') (a : F ⟶ F') (b : G ⟶ G')
  (H H' : _root_.Homotopy (φ ≫ b) (a ≫ ψ))

omit [HasZeroObject C] in
/-- **Equality from homotopy-square coordinates.** Let $\mathcal C$ be a preadditive category with
binary biproducts, and let $c$ have decidable differential relation with every degree the target
of a differential. Fix complex maps $\varphi:F\to G$, $\psi:F'\to G'$, $a:F\to F'$ and $b:G\to
G'$. If two homotopies $H,H':b\circ\varphi\simeq\psi\circ a$ have $H_{ij}=H'_{ij}$ whenever the
shape permits $j\to i$, their induced maps
$\operatorname{Cofib}(\varphi)\to\operatorname{Cofib}(\psi)$ are equal.

Source: derived here. -/
theorem mapOfHomotopy_congr
    (h : ∀ i j (_ : c.Rel j i), H.hom i j = H'.hom i j) :
    mapOfHomotopy φ ψ hc a b H = mapOfHomotopy φ ψ hc a b H' := by
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · rw [inlX_mapOfHomotopy, inlX_mapOfHomotopy, h _ _ hj]
    · rw [inrX_mapOfHomotopy, inrX_mapOfHomotopy]
  · apply ext_from_X' φ j hj
    rw [inrX_mapOfHomotopy, inrX_mapOfHomotopy]

end Extensionality

end HomologicalComplex.homotopyCofiber

end
