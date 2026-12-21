/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Maps

/-!
# Original commuting squares as zero-filled cofiber maps

The zero-filled construction retains the existing arbitrary-shape square map.
Its two original inclusion readouts give the agreement on the actual cofiber,
including degrees with a missing successor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.CofiberSquare.HomotopySquare

open CategoryTheory homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {A B A' B' : HomologicalComplex C c} {φ : A ⟶ B} {ψ : A' ⟶ B'}
  [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]

/-- The native zero fill retains the existing actual cofiber map of the original arrow square. -/
lemma map_ofArrow (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    (ofComm a.left a.right a.w.symm).map = CofiberSquare.mapSquare φ ψ a := by
  apply CofiberSquare.hom_ext φ
  · intro i j hji
    simp only [inlX_map_f, ofComm_left, ofComm_hom,
      CofiberSquare.inlX_mapSquare, zero_comp, add_zero]
  · intro j
    simp only [inrX_map_f, ofComm_right, CofiberSquare.inrX_mapSquare]

end HomologicalComplex.CofiberSquare.HomotopySquare
