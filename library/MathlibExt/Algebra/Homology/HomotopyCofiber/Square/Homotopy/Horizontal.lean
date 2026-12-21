/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Data

/-!
# Horizontal pasting along an original middle map

Two filled squares on composable chain maps paste when their original middle
maps agree. The homotopy is the second fill preceded by the first source
arrow plus the first fill followed by the second target arrow. All original
maps and their order are retained in this arbitrary-shape construction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.CofiberSquare.HomotopySquare

open CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι}
  {A B E A' B' E' : HomologicalComplex C c}
  {φ : A ⟶ B} {χ : B ⟶ E} {ψ : A' ⟶ B'} {ω : B' ⟶ E'}

/-- Two original filled squares paste along their identified middle chain map. -/
def hcomp (s : HomotopySquare φ ψ) (t : HomotopySquare χ ω)
    (hm : s.right = t.left) : HomotopySquare (φ ≫ χ) (ψ ≫ ω) where
  left := s.left
  right := t.right
  homotopy :=
    (Homotopy.ofEq (Category.assoc φ χ t.right)).trans
      ((t.homotopy.compLeft φ).trans
        ((Homotopy.ofEq (Category.assoc φ t.left ω).symm).trans
          ((Homotopy.ofEq (congrArg (fun f => (φ ≫ f) ≫ ω) hm.symm)).trans
            ((s.homotopy.compRight ω).trans
              (Homotopy.ofEq (Category.assoc s.left ψ ω))))))

/-- Horizontal pasting retains the first original source map. -/
@[simp]
lemma hcomp_left (s : HomotopySquare φ ψ) (t : HomotopySquare χ ω)
    (hm : s.right = t.left) : (s.hcomp t hm).left = s.left := rfl

/-- Horizontal pasting retains the second original target map. -/
@[simp]
lemma hcomp_right (s : HomotopySquare φ ψ) (t : HomotopySquare χ ω)
    (hm : s.right = t.left) : (s.hcomp t hm).right = t.right := rfl

/-- The horizontal correction retains the two original fills and their ordered arrow factors. -/
@[simp]
lemma hcomp_hom (s : HomotopySquare φ ψ) (t : HomotopySquare χ ω)
    (hm : s.right = t.left) (i j : ι) :
    (s.hcomp t hm).homotopy.hom i j =
      φ.f i ≫ t.homotopy.hom i j + s.homotopy.hom i j ≫ ω.f j := by
  simp only [hcomp, Homotopy.trans, Homotopy.ofEq, Homotopy.compLeft,
    Homotopy.compRight, zero_add, add_zero]
  rfl

/-- Vanishing original corrections give a commuting composite square with its native zero fill. -/
lemma hcomp_ofComm (a : A ⟶ A') (b : B ⟶ B') (d : E ⟶ E')
    (hφ : φ ≫ b = a ≫ ψ) (hχ : χ ≫ d = b ≫ ω) :
    (ofComm a b hφ).hcomp (ofComm b d hχ) rfl =
      ofComm a d (by
        rw [Category.assoc, hχ, ← Category.assoc, hφ, Category.assoc]) := by
  apply HomotopySquare.ext
  · rfl
  · rfl
  · intro i j
    simp only [hcomp_hom, ofComm_hom, Limits.comp_zero, Limits.zero_comp, add_zero]

/-- Equal original source, target and correction data retain the horizontal fill. -/
lemma hcomp_congr {s s' : HomotopySquare φ ψ} {t t' : HomotopySquare χ ω}
    (hs : s = s') (ht : t = t') (hm : s.right = t.left)
    (hm' : s'.right = t'.left) : s.hcomp t hm = s'.hcomp t' hm' := by
  cases hs
  cases ht
  rfl

end HomologicalComplex.CofiberSquare.HomotopySquare
