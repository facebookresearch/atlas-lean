/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomotopyChange.Isomorphism

/-!
# Naturality for compatible homotopies and arrow squares

Two strict arrow squares with the same endpoint maps intertwine the
cofiber change maps when those endpoint maps intertwine the homotopy
components. The endpoint maps may be noninvertible. The proof compares
the actual shifted-source and target inclusions, preserving the order
of all four maps in the square.
Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.homotopyCofiber

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable {F G F' G' : HomologicalComplex C c}
variable {φ ψ : F ⟶ G} {φ' ψ' : F' ⟶ G'}
variable [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]
variable [HasHomotopyCofiber φ'] [HasHomotopyCofiber ψ']

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. The native arrow map sends the
shifted-source inclusion through the left component of its arrow square. Source: derived here. -/
@[reassoc] theorem inlX_mapArrowHom_of_cofibers (a : Arrow.mk φ ⟶ Arrow.mk φ')
    (hc : ∀ j, ∃ i, c.Rel i j) (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ (mapArrowHom φ φ' hc a).f j = a.left.f i ≫ inlX φ' i j hji := by
  rw [mapArrowHom, inlX_desc_f]
  change 0 + (a.left.f i ≫ (inrCompHomotopy φ' hc).hom i j + 0) = _
  rw [add_zero, zero_add, inrCompHomotopy_hom]

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. The native arrow map sends the
target inclusion through the right component of its square. Source: derived here. -/
@[reassoc] theorem inrX_mapArrowHom_of_cofibers (a : Arrow.mk φ ⟶ Arrow.mk φ')
    (hc : ∀ j, ∃ i, c.Rel i j) (j : ι) :
    inrX φ j ≫ (mapArrowHom φ φ' hc a).f j = a.right.f j ≫ inrX φ' j := by
  rw [mapArrowHom, inrX_desc_f]
  rfl

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. Let a and b be strict arrow
squares for φ to φ' and ψ to ψ' with the same left and right maps. For every related pair
require the first homotopy component followed by the common right map to equal the common left
map followed by the second homotopy component: `h.hom i j ≫ b.right.f j = a.left.f i ≫ h'.hom i
j`. Under this compatibility the arrow maps intertwine the two cofiber change maps. Source:
derived here. -/
theorem homotopyChangeMap_naturality (h : Homotopy φ ψ) (h' : Homotopy φ' ψ')
    (hc : ∀ j, ∃ i, c.Rel i j)
    (a : Arrow.mk φ ⟶ Arrow.mk φ') (b : Arrow.mk ψ ⟶ Arrow.mk ψ')
    (hl : a.left = b.left) (hr : a.right = b.right)
    (hh : ∀ i j, c.Rel j i → h.hom i j ≫ b.right.f j = a.left.f i ≫ h'.hom i j) :
    mapArrowHom φ φ' hc a ≫ homotopyChangeMap h' hc =
      homotopyChangeMap h hc ≫ mapArrowHom ψ ψ' hc b := by
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · have l : inlX φ (c.next j) j hj ≫
          ((mapArrowHom φ φ' hc a).f j ≫ (homotopyChangeMap h' hc).f j) =
          (a.left.f (c.next j) ≫ h'.hom (c.next j) j) ≫ inrX ψ' j +
            a.left.f (c.next j) ≫ inlX ψ' (c.next j) j hj := by
        rw [← Category.assoc, inlX_mapArrowHom_of_cofibers, Category.assoc,
          inlX_homotopyChangeMap, Preadditive.comp_add, ← Category.assoc]
      have r : inlX φ (c.next j) j hj ≫
          ((homotopyChangeMap h hc).f j ≫ (mapArrowHom ψ ψ' hc b).f j) =
          ((h.hom (c.next j) j ≫ b.right.f j) ≫ inrX ψ' j :
            F.X (c.next j) ⟶ X ψ' j) +
          (b.left.f (c.next j) ≫ inlX ψ' (c.next j) j hj :
            F.X (c.next j) ⟶ X ψ' j) := by
        rw [← Category.assoc, inlX_homotopyChangeMap, Preadditive.add_comp, Category.assoc,
          inrX_mapArrowHom_of_cofibers, inlX_mapArrowHom_of_cofibers, ← Category.assoc]
      change inlX φ (c.next j) j hj ≫
        ((mapArrowHom φ φ' hc a).f j ≫ (homotopyChangeMap h' hc).f j) = _
      rw [l, r, hh (c.next j) j hj, hl]
    · change inrX φ j ≫
        ((mapArrowHom φ φ' hc a).f j ≫ (homotopyChangeMap h' hc).f j) =
          inrX φ j ≫ ((homotopyChangeMap h hc).f j ≫ (mapArrowHom ψ ψ' hc b).f j)
      rw [← Category.assoc, inrX_mapArrowHom_of_cofibers, Category.assoc, inrX_homotopyChangeMap,
        ← Category.assoc, inrX_homotopyChangeMap, inrX_mapArrowHom_of_cofibers, hr]
  · apply ext_from_X' φ j hj
    change inrX φ j ≫
      ((mapArrowHom φ φ' hc a).f j ≫ (homotopyChangeMap h' hc).f j) =
        inrX φ j ≫ ((homotopyChangeMap h hc).f j ≫ (mapArrowHom ψ ψ' hc b).f j)
    rw [← Category.assoc, inrX_mapArrowHom_of_cofibers, Category.assoc, inrX_homotopyChangeMap,
      ← Category.assoc, inrX_homotopyChangeMap, inrX_mapArrowHom_of_cofibers, hr]

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. For strict arrow squares a
from φ to φ' and b from ψ to ψ' sharing their right map, the two composites of the arrow maps
and homotopy-change maps agree after the original target inclusion `inr φ`. The left maps need
not coincide. Source: derived here. -/
theorem inr_homotopyChangeMap_naturality (h : Homotopy φ ψ) (h' : Homotopy φ' ψ')
    (hc : ∀ j, ∃ i, c.Rel i j)
    (a : Arrow.mk φ ⟶ Arrow.mk φ') (b : Arrow.mk ψ ⟶ Arrow.mk ψ')
    (hr : a.right = b.right) :
    inr φ ≫ mapArrowHom φ φ' hc a ≫ homotopyChangeMap h' hc =
      inr φ ≫ homotopyChangeMap h hc ≫ mapArrowHom ψ ψ' hc b := by
  ext j
  change inrX φ j ≫
    ((mapArrowHom φ φ' hc a).f j ≫ (homotopyChangeMap h' hc).f j) =
      inrX φ j ≫ ((homotopyChangeMap h hc).f j ≫ (mapArrowHom ψ ψ' hc b).f j)
  rw [← Category.assoc, inrX_mapArrowHom_of_cofibers, Category.assoc, inrX_homotopyChangeMap,
    ← Category.assoc, inrX_homotopyChangeMap, inrX_mapArrowHom_of_cofibers, hr]

end HomologicalComplex.homotopyCofiber
