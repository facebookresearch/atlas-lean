/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomotopyChange.Basic

/-!
# Cofiber isomorphisms and composition of homotopies

Concatenating homotopies composes their cofiber maps. Reversing a homotopy
negates its off-diagonal component and gives the inverse map. These are
identities of chain maps, so no acyclicity or homology preservation is
needed. A loop of homotopies can therefore act nontrivially by a cofiber
automorphism even though the defining chain map does not change.
Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.homotopyCofiber

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable {F G : HomologicalComplex C c} {φ ψ χ : F ⟶ G}
variable [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ] [HasHomotopyCofiber χ]

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. Concatenation gives the
ordered composite of cofiber maps. Source: derived here. -/
theorem homotopyChangeMap_trans (h : Homotopy φ ψ) (k : Homotopy ψ χ)
    (hc : ∀ j, ∃ i, c.Rel i j) :
    homotopyChangeMap (h.trans k) hc = homotopyChangeMap h hc ≫ homotopyChangeMap k hc := by
  symm
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · change inlX φ (c.next j) j hj ≫
        ((homotopyChangeMap h hc).f j ≫ (homotopyChangeMap k hc).f j) = _
      rw [← Category.assoc, inlX_homotopyChangeMap, Preadditive.add_comp, Category.assoc,
        inrX_homotopyChangeMap, inlX_homotopyChangeMap, inlX_homotopyChangeMap]
      change h.hom (c.next j) j ≫ inrX χ j +
          (k.hom (c.next j) j ≫ inrX χ j + inlX χ (c.next j) j hj) =
        (h.hom (c.next j) j + k.hom (c.next j) j) ≫ inrX χ j +
          inlX χ (c.next j) j hj
      rw [Preadditive.add_comp]
      abel
    · change inrX φ j ≫
        ((homotopyChangeMap h hc).f j ≫ (homotopyChangeMap k hc).f j) = _
      rw [← Category.assoc, inrX_homotopyChangeMap,
        inrX_homotopyChangeMap, inrX_homotopyChangeMap]
  · apply ext_from_X' φ j hj
    change inrX φ j ≫
      ((homotopyChangeMap h hc).f j ≫ (homotopyChangeMap k hc).f j) = _
    rw [← Category.assoc, inrX_homotopyChangeMap,
      inrX_homotopyChangeMap, inrX_homotopyChangeMap]

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. A constant homotopy gives the
identity cofiber map. Source: derived here. -/
@[simp] theorem homotopyChangeMap_refl (hc : ∀ j, ∃ i, c.Rel i j) :
    homotopyChangeMap (Homotopy.refl φ) hc = 𝟙 (homotopyCofiber φ) := by
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · rw [inlX_homotopyChangeMap]
      change (0 : F.X (c.next j) ⟶ G.X j) ≫ inrX φ j +
        inlX φ (c.next j) j hj = inlX φ (c.next j) j hj ≫ 𝟙 _
      simp only [zero_comp, zero_add, Category.comp_id]
    · have hinr : inrX φ j ≫
          (homotopyChangeMap (Homotopy.refl φ) hc).f j = inrX φ j :=
        inrX_homotopyChangeMap (Homotopy.refl φ) hc j
      change inrX φ j ≫ (homotopyChangeMap (Homotopy.refl φ) hc).f j =
        inrX φ j ≫ 𝟙 ((homotopyCofiber φ).X j)
      exact hinr.trans (Category.comp_id (inrX φ j)).symm
  · apply ext_from_X' φ j hj
    have hinr : inrX φ j ≫
        (homotopyChangeMap (Homotopy.refl φ) hc).f j = inrX φ j :=
      inrX_homotopyChangeMap (Homotopy.refl φ) hc j
    change inrX φ j ≫ (homotopyChangeMap (Homotopy.refl φ) hc).f j =
      inrX φ j ≫ 𝟙 ((homotopyCofiber φ).X j)
    exact hinr.trans (Category.comp_id (inrX φ j)).symm

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. Reversing a homotopy gives the
right inverse cofiber map. Source: derived here. -/
@[simp] theorem homotopyChangeMap_symm_comp (h : Homotopy φ ψ)
    (hc : ∀ j, ∃ i, c.Rel i j) :
    homotopyChangeMap h hc ≫ homotopyChangeMap h.symm hc = 𝟙 _ := by
  rw [← homotopyChangeMap_trans]
  have e : h.trans h.symm = Homotopy.refl φ := by
    ext i j
    change h.hom i j + -h.hom i j = 0
    exact add_neg_cancel _
  rw [e, homotopyChangeMap_refl]

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. Reversing a homotopy also
gives the left inverse. Source: derived here. -/
@[simp] theorem homotopyChangeMap_comp_symm (h : Homotopy φ ψ)
    (hc : ∀ j, ∃ i, c.Rel i j) :
    homotopyChangeMap h.symm hc ≫ homotopyChangeMap h hc = 𝟙 _ := by
  rw [← homotopyChangeMap_trans]
  have e : h.symm.trans h = Homotopy.refl ψ := by
    ext i j
    change -h.hom i j + h.hom i j = 0
    exact neg_add_cancel _
  rw [e, homotopyChangeMap_refl]

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. The forward chain isomorphism
is change by the given homotopy from φ to ψ, and its inverse is change by the reversed
homotopy. Each map descends the corresponding target inclusion using the postcomposed homotopy
concatenated with the native inclusion nullhomotopy; both ordered composites are identities.
Source: derived here. -/
def homotopyChangeIso (h : Homotopy φ ψ) (hc : ∀ j, ∃ i, c.Rel i j) :
    homotopyCofiber φ ≅ homotopyCofiber ψ where
  hom := homotopyChangeMap h hc
  inv := homotopyChangeMap h.symm hc
  hom_inv_id := homotopyChangeMap_symm_comp h hc
  inv_hom_id := homotopyChangeMap_comp_symm h hc

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. A homotopy loop gives the
identity precisely when every component is zero. Source: derived here. -/
theorem homotopyChangeMap_eq_id_iff (h : Homotopy φ φ)
    (hc : ∀ j, ∃ i, c.Rel i j) :
    homotopyChangeMap h hc = 𝟙 _ ↔ ∀ i j, h.hom i j = 0 := by
  rw [← homotopyChangeMap_refl hc]
  constructor
  · intro e
    have q := homotopyChangeMap_injective hc e
    intro i j
    rw [q]
    rfl
  · intro e
    apply congrArg (fun t : Homotopy φ φ => homotopyChangeMap t hc)
    ext i j
    exact e i j

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. Equality of homotopies, rather
than mere homotopy of their endpoints, is the exact condition for equality of the associated
isomorphisms. Source: derived here. -/
theorem homotopyChangeIso_eq_iff (h k : Homotopy φ ψ)
    (hc : ∀ j, ∃ i, c.Rel i j) :
    homotopyChangeIso h hc = homotopyChangeIso k hc ↔ h = k := by
  constructor
  · intro e
    exact homotopyChangeMap_injective hc (congrArg Iso.hom e)
  · rintro rfl
    rfl

end HomologicalComplex.homotopyCofiber
