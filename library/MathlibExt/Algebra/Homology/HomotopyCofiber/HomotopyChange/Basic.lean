/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCofiber

/-!
# Changing the defining map of a cofiber by a homotopy

A homotopy from φ to ψ gives a map between their native homotopy cofibers.
It fixes the target inclusion and adds the homotopy to the shifted-source
component. The construction uses the native descent and its canonical
nullhomotopy. The shape condition requires an incoming differential at each
index; it holds for chain complexes indexed by the integers.

The component formula is the triangular matrix with diagonal identities
and upper-right entry h. In particular, the homotopy has coefficient one.
Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.homotopyCofiber

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable {F G : HomologicalComplex C c} {φ ψ : F ⟶ G}
variable [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. Postcompose the given homotopy
from φ to ψ with the target inclusion of ψ, then concatenate it with the native inclusion
nullhomotopy of ψ. This gives a nullhomotopy of `φ ≫ inr ψ`. Source: derived here. -/
def homotopyChangeNull (h : Homotopy φ ψ) (hc : ∀ j, ∃ i, c.Rel i j) :
    Homotopy (φ ≫ inr ψ) 0 :=
  (h.compRight (inr ψ)).trans (inrCompHomotopy ψ hc)

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. Descend the actual target
inclusion of ψ using the given homotopy from φ to ψ postcomposed with that inclusion and
concatenated with the native canonical inclusion nullhomotopy of ψ. This specifies the change
map from the cofiber of φ to the cofiber of ψ. Source: derived here. -/
def homotopyChangeMap (h : Homotopy φ ψ) (hc : ∀ j, ∃ i, c.Rel i j) :
    homotopyCofiber φ ⟶ homotopyCofiber ψ :=
  desc φ (inr ψ) (homotopyChangeNull h hc)

omit [HasHomotopyCofiber φ] in
/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. At an adjacent pair, the
nullhomotopy is the sum of the given homotopy followed by the target inclusion and the
shifted-source inclusion. Source: derived here. -/
theorem homotopyChangeNull_hom (h : Homotopy φ ψ) (hc : ∀ j, ∃ i, c.Rel i j)
    (i j : ι) (hji : c.Rel j i) :
    (homotopyChangeNull h hc).hom i j =
      h.hom i j ≫ inrX ψ j + inlX ψ i j hji := by
  change h.hom i j ≫ (inr ψ).f j + (inrCompHomotopy ψ hc).hom i j = _
  rw [inrCompHomotopy_hom]
  rfl

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. The map fixes the target
inclusion. Source: derived here. -/
@[reassoc] theorem inr_homotopyChangeMap (h : Homotopy φ ψ)
    (hc : ∀ j, ∃ i, c.Rel i j) :
    inr φ ≫ homotopyChangeMap h hc = inr ψ := by
  exact inr_desc φ (inr ψ) (homotopyChangeNull h hc)

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. The target summand is
unchanged in each degree. Source: derived here. -/
@[reassoc] theorem inrX_homotopyChangeMap (h : Homotopy φ ψ)
    (hc : ∀ j, ∃ i, c.Rel i j) (j : ι) :
    inrX φ j ≫ (homotopyChangeMap h hc).f j = inrX ψ j := by
  exact inrX_desc_f φ (inr ψ) (homotopyChangeNull h hc) j

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. Given a homotopy
`h : Homotopy φ ψ`, the shifted-source summand acquires the original component
`h.hom i j` followed by the target inclusion. Source: derived here. -/
@[reassoc] theorem inlX_homotopyChangeMap (h : Homotopy φ ψ)
    (hc : ∀ j, ∃ i, c.Rel i j) (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ (homotopyChangeMap h hc).f j =
      h.hom i j ≫ inrX ψ j + inlX ψ i j hji := by
  rw [homotopyChangeMap, inlX_desc_f, homotopyChangeNull_hom]

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. Given a homotopy
`h : Homotopy φ ψ`, the target projection after the shifted-source inclusion reads
`h.hom i j` as an equality of morphisms in C. Source: derived here. -/
@[reassoc] theorem inlX_homotopyChangeMap_sndX (h : Homotopy φ ψ)
    (hc : ∀ j, ∃ i, c.Rel i j) (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ (homotopyChangeMap h hc).f j ≫ sndX ψ j = h.hom i j := by
  rw [← Category.assoc, inlX_homotopyChangeMap, Preadditive.add_comp, Category.assoc,
    inrX_sndX, Category.comp_id, inlX_sndX, add_zero]

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. The shifted-source projection
is also unchanged. Source: derived here. -/
@[reassoc] theorem homotopyChangeMap_fstX (h : Homotopy φ ψ)
    (hc : ∀ j, ∃ i, c.Rel i j) (j i : ι) (hji : c.Rel j i) :
    (homotopyChangeMap h hc).f j ≫ fstX ψ j i hji = fstX φ j i hji := by
  apply ext_from_X φ i j hji
  · rw [← Category.assoc, inlX_homotopyChangeMap, Preadditive.add_comp, Category.assoc,
      inrX_fstX, comp_zero, inlX_fstX, zero_add, inlX_fstX]
  · rw [← Category.assoc, inrX_homotopyChangeMap, inrX_fstX, inrX_fstX]

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. Distinct homotopy data give
distinct cofiber maps. The map retains all adjacent homotopy components, even when their
endpoints agree. Source: derived here. -/
theorem homotopyChangeMap_injective (hc : ∀ j, ∃ i, c.Rel i j) :
    Function.Injective (fun h : Homotopy φ ψ => homotopyChangeMap h hc) := by
  intro h k e
  ext i j
  by_cases hji : c.Rel j i
  · have q := congrArg (fun f : homotopyCofiber φ ⟶ homotopyCofiber ψ =>
      inlX φ i j hji ≫ f.f j ≫ sndX ψ j) e
    simpa only [inlX_homotopyChangeMap_sndX] using q
  · rw [h.zero i j hji, k.zero i j hji]

end HomologicalComplex.homotopyCofiber
