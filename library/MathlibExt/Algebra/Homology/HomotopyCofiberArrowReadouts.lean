/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCofiber

/-!
# Component maps of a homotopy cofiber

An arrow square induces the native map of homotopy cofibers. When the
shape has the indicated successor, its two projections read off the
source and target maps of the square. In a shape with a successor and
predecessor at every index, a square of monomorphisms induces a monomorphism.
-/

public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace HomologicalComplex.homotopyCofiber

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G F' G' : HomologicalComplex C c} (a : F ⟶ G) (b : F' ⟶ G')
  (hPrev : ∀ j : ι, ∃ i : ι, c.Rel i j) (α : Arrow.mk a ⟶ Arrow.mk b)

/-- On the shifted source term, the cofiber map uses the left side of the arrow square. -/
@[reassoc]
theorem mapArrowHom_comp_fstX (i j : ι) (hij : c.Rel i j) :
    (mapArrowHom a b hPrev α).f i ≫ fstX b i j hij =
      fstX a i j hij ≫ α.left.f j := by
  unfold mapArrowHom
  rw [desc_f _ _ _ i j hij]
  simp [inrCompHomotopy_hom b hPrev j i hij, Category.assoc, Preadditive.add_comp]

/-- On the target term, the cofiber map uses the right side of the arrow square. -/
@[reassoc]
theorem mapArrowHom_comp_sndX (i j : ι) (hij : c.Rel i j) :
    (mapArrowHom a b hPrev α).f i ≫ sndX b i = sndX a i ≫ α.right.f i := by
  unfold mapArrowHom
  rw [desc_f _ _ _ i j hij]
  simp [inrCompHomotopy_hom b hPrev j i hij, Category.assoc, Preadditive.add_comp]

/-- The native cofiber map is monic when both sides of its arrow square are monic. -/
theorem mono_mapArrowHom (hNext : ∀ i : ι, ∃ j : ι, c.Rel i j)
    [Mono α.left] [Mono α.right] : Mono (mapArrowHom a b hPrev α) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  obtain ⟨j, hij⟩ := hNext i
  let left : F.X j ⟶ F'.X j := α.left.f j
  let right : G.X i ⟶ G'.X i := α.right.f i
  letI : Mono left := inferInstanceAs (Mono ((HomologicalComplex.eval C c j).map α.left))
  letI : Mono right := inferInstanceAs (Mono ((HomologicalComplex.eval C c i).map α.right))
  constructor
  intro Z x y h
  apply ext_to_X a i j hij
  · apply (cancel_mono left).mp
    have hh := congrArg (fun k : Z ⟶ (homotopyCofiber b).X i => k ≫ fstX b i j hij) h
    simpa only [left, Category.assoc, mapArrowHom_comp_fstX a b hPrev α i j hij] using hh
  · apply (cancel_mono right).mp
    have hh := congrArg (fun k : Z ⟶ (homotopyCofiber b).X i => k ≫ sndX b i) h
    simpa only [right, Category.assoc, mapArrowHom_comp_sndX a b hPrev α i j hij] using hh

end HomologicalComplex.homotopyCofiber
