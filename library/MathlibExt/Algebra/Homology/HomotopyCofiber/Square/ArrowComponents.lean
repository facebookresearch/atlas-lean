/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Components

/-!
# Cofiber square maps in arbitrary complex shapes

A commuting square acts on the shifted source and target coordinates of a
native cofiber. The component formula defines a complex morphism even when
an index has no incoming neighbour. Its source differential keeps the native
negative sign, and the original square equation supplies the mixed term.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.CofiberSquare

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable {K L K' L' : HomologicalComplex C c}
variable (φ : K ⟶ L) (ψ : K' ⟶ L')
variable [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]

/-- The square acts diagonally on the existing source and target coordinates. -/
def mapSquareX (a : Arrow.mk φ ⟶ Arrow.mk ψ) (j : ι) :
    (homotopyCofiber φ).X j ⟶ (homotopyCofiber ψ).X j :=
  if hj : c.Rel j (c.next j) then
    homotopyCofiber.fstX φ j (c.next j) hj ≫ a.left.f (c.next j) ≫
        homotopyCofiber.inlX ψ (c.next j) j hj +
      homotopyCofiber.sndX φ j ≫ a.right.f j ≫ homotopyCofiber.inrX ψ j
  else
    homotopyCofiber.sndX φ j ≫ a.right.f j ≫ homotopyCofiber.inrX ψ j

/-- A shifted source value retains the original left map of the square. -/
@[reassoc] theorem inlX_mapSquareX (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (i j : ι) (hji : c.Rel j i) :
    homotopyCofiber.inlX φ i j hji ≫ mapSquareX φ ψ a j =
      a.left.f i ≫ homotopyCofiber.inlX ψ i j hji := by
  have hi := c.next_eq' hji
  subst i
  simp only [mapSquareX, dite_eq_left hji, Preadditive.comp_add,
    ← Category.assoc, homotopyCofiber.inlX_fstX, homotopyCofiber.inlX_sndX,
    Limits.zero_comp, Category.id_comp, add_zero]

/-- A target value retains the original right map of the square. -/
@[reassoc] theorem inrX_mapSquareX (a : Arrow.mk φ ⟶ Arrow.mk ψ) (j : ι) :
    homotopyCofiber.inrX φ j ≫ mapSquareX φ ψ a j =
      a.right.f j ≫ homotopyCofiber.inrX ψ j := by
  by_cases hj : c.Rel j (c.next j)
  · simp only [mapSquareX, dite_eq_left hj, Preadditive.comp_add,
      ← Category.assoc, homotopyCofiber.inrX_fstX, homotopyCofiber.inrX_sndX,
      Limits.zero_comp, Category.id_comp, zero_add]
  · simp only [mapSquareX, dite_eq_right hj, ← Category.assoc,
      homotopyCofiber.inrX_sndX, Category.id_comp]

/-- Without a next edge, the incoming shifted source differential is the arrow itself. -/
@[reassoc] theorem inlX_d_of_not_next (i j : ι) (hij : c.Rel i j)
    (hj : ¬ c.Rel j (c.next j)) :
    homotopyCofiber.inlX φ j i hij ≫ (homotopyCofiber φ).d i j =
      φ.f j ≫ homotopyCofiber.inrX φ j := by
  haveI := isIso_sndX_of_not_rel φ j hj
  apply (cancel_mono (homotopyCofiber.sndX φ j)).1
  calc
    (homotopyCofiber.inlX φ j i hij ≫ (homotopyCofiber φ).d i j) ≫
        homotopyCofiber.sndX φ j =
      homotopyCofiber.inlX φ j i hij ≫
        (homotopyCofiber.fstX φ i j hij ≫ φ.f j +
          homotopyCofiber.sndX φ i ≫ L.d i j) := by
      rw [Category.assoc, homotopyCofiber.d_sndX φ i j hij]
    _ = (homotopyCofiber.inlX φ j i hij ≫ homotopyCofiber.fstX φ i j hij) ≫ φ.f j +
        (homotopyCofiber.inlX φ j i hij ≫ homotopyCofiber.sndX φ i) ≫ L.d i j := by
      simp only [Preadditive.comp_add, Category.assoc]
    _ = φ.f j := by
      rw [homotopyCofiber.inlX_fstX, homotopyCofiber.inlX_sndX,
        Category.id_comp, Limits.zero_comp, add_zero]
    _ = (φ.f j ≫ homotopyCofiber.inrX φ j) ≫ homotopyCofiber.sndX φ j := by
      rw [Category.assoc, homotopyCofiber.inrX_sndX, Category.comp_id]

/-- The diagonal square components commute with the native cofiber differential. -/
theorem mapSquareX_comm (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (i j : ι) (hij : c.Rel i j) :
    (homotopyCofiber φ).d i j ≫ mapSquareX φ ψ a j =
      mapSquareX φ ψ a i ≫ (homotopyCofiber ψ).d i j := by
  apply coordinate_hom_ext φ i
  · intro k hik
    have hk : k = j := (c.next_eq' hik).symm.trans (c.next_eq' hij)
    subst k
    have hw := congrArg (fun f : K ⟶ L' => f.f j) a.w
    change a.left.f j ≫ ψ.f j = φ.f j ≫ a.right.f j at hw
    by_cases hj : c.Rel j (c.next j)
    · simp only [← Category.assoc]
      rw [homotopyCofiber.inlX_d φ i j (c.next j) hij hj,
        inlX_mapSquareX]
      simp only [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
        inlX_mapSquareX, inrX_mapSquareX]
      rw [homotopyCofiber.inlX_d ψ i j (c.next j) hij hj]
      simp only [Preadditive.comp_add, Preadditive.comp_neg,
        Preadditive.neg_comp, ← Category.assoc, a.left.comm j (c.next j), hw]
    · simp only [← Category.assoc]
      rw [inlX_d_of_not_next φ i j hij hj, inlX_mapSquareX]
      simp only [Category.assoc, inrX_mapSquareX]
      rw [inlX_d_of_not_next ψ i j hij hj]
      simp only [← Category.assoc, hw]
  · simp only [← Category.assoc]
    rw [homotopyCofiber.inrX_d, inrX_mapSquareX]
    simp only [Category.assoc, inrX_mapSquareX, homotopyCofiber.inrX_d]
    simp only [← Category.assoc, a.right.comm i j]

/-- Every commuting square induces its cofiber morphism in the given shape. -/
def mapSquare (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    homotopyCofiber φ ⟶ homotopyCofiber ψ where
  f j := mapSquareX φ ψ a j
  comm' i j hij := (mapSquareX_comm φ ψ a i j hij).symm

/-- The resulting complex map has its original left coordinate. -/
@[reassoc] theorem inlX_mapSquare (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (i j : ι) (hji : c.Rel j i) :
    homotopyCofiber.inlX φ i j hji ≫ (mapSquare φ ψ a).f j =
      a.left.f i ≫ homotopyCofiber.inlX ψ i j hji :=
  inlX_mapSquareX φ ψ a i j hji

/-- The resulting complex map has its original right coordinate. -/
@[reassoc] theorem inrX_mapSquare (a : Arrow.mk φ ⟶ Arrow.mk ψ) (j : ι) :
    homotopyCofiber.inrX φ j ≫ (mapSquare φ ψ a).f j =
      a.right.f j ≫ homotopyCofiber.inrX ψ j :=
  inrX_mapSquareX φ ψ a j

/-- The native target chain map is natural in the original square. -/
@[reassoc] theorem inr_mapSquare (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    homotopyCofiber.inr φ ≫ mapSquare φ ψ a = a.right ≫ homotopyCofiber.inr ψ := by
  ext j
  exact inrX_mapSquare φ ψ a j

/-- When the native incoming-neighbour hypothesis holds, both square maps agree. -/
theorem mapSquare_eq_mapArrowHom (hc : ∀ j, ∃ i, c.Rel i j)
    (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    mapSquare φ ψ a = homotopyCofiber.mapArrowHom φ ψ hc a := by
  apply hom_ext φ
  · intro i j hji
    rw [inlX_mapSquare]
    simp [homotopyCofiber.mapArrowHom, homotopyCofiber.inlX_desc_f,
      homotopyCofiber.inrCompHomotopy_hom]
  · intro j
    rw [inrX_mapSquare]
    simp [homotopyCofiber.mapArrowHom, homotopyCofiber.inrX_desc_f]

end HomologicalComplex.CofiberSquare
