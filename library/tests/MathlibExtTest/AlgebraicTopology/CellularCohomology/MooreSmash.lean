/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CellularCohomology.MooreSmash.Grading
import Mathlib.Tactic

/-!
# Signs, coefficient lifts and absolute degrees for Moore smash powers
-/

noncomputable section
open CategoryTheory CellularCohomology.MooreSmash
open MathlibExt.AlgebraicGeometry.MotivicBocksteinModels (modInjectionAdd)
namespace MooreSmashTest

private abbrev ll : Face 2 0 := ()
private abbrev lu : Face 2 1 := .inl (.inr ())
private abbrev ul : Face 2 1 := .inr ()
private abbrev uu : Face 2 2 := .inr (.inr ())
private abbrev first : Co (ZMod 3) 3 1 := Sum.elim (fun _ => 0) (fun _ => 1)

example : Fintype.card (Face 7 3) = 35 := (face_card ..).trans (by decide)
example : Fintype.card (Face 5 6) = 0 := (face_card ..).trans (by decide)
example : (red 3) ((modInjectionAdd 3) 2) = 0 := by decide
example : (modInjectionAdd 3) (2 : ZMod 3) = 6 := (inc_cast 3 2).trans (by decide)

-- The three arrows out of the bottom cell have alternating signs over ℤ/3 for odd n.
private abbrev start (n : ℕ) := (modCoord 3 n 3 0).inv (fun _ => (1 : ZMod 3))
private lemma readStart (n : ℕ) : (modCoord 3 n 3 1).hom (beta 3 n 3 0 (by decide) (start n)) =
    diff n 3 0 (fun _ => (1 : ZMod 3)) := by
  rw [beta_read]; unfold start; rw [Iso.inv_hom_id_apply]

example : (modCoord 3 1 3 1).hom (beta 3 1 3 0 (by decide) (start 1)) (.inr ll) = 1 := by
  rw [readStart]; decide
example : (modCoord 3 1 3 1).hom (beta 3 1 3 0 (by decide) (start 1)) (.inl ul) = 2 := by
  rw [readStart]; decide
example : (modCoord 3 1 3 1).hom (beta 3 1 3 0 (by decide) (start 1)) (.inl lu) = 1 := by
  rw [readStart]; decide
example : (modCoord 3 2 3 1).hom (beta 3 2 3 0 (by decide) (start 2)) (.inl ul) = 1 := by
  rw [readStart]; decide
example : diff 1 3 1 first (.inr ul) = 1 ∧ diff 1 3 1 first (.inr lu) = 2 ∧
    diff 1 3 1 first (.inl uu) = 0 := by decide
example : diff 2 3 1 first (.inr ul) = 2 := by decide

-- A nonzero integral class on two Moore factors starts with signed residues on both mixed cells.
private abbrev marked := integralClass 3 1 1 0 (fun _ => (1 : ℤ))
example : integralCoord 3 1 1 0 (by decide) marked () = 1 := by rw [integral_read]; rfl
example : (modCoord 3 1 2 1).hom (reduction 3 1 1 0 marked) lu = 2 := by
  rw [reduction_read 3 1 1 0 (by decide), integral_read]; decide
example : (modCoord 3 1 2 1).hom (reduction 3 1 1 0 marked) ul = 1 := by
  rw [reduction_read 3 1 1 0 (by decide), integral_read]; rfl
example : integralClass 3 1 1 0 (fun _ => (6 : ℤ)) = 0 := (integralClass_zero ..).mpr (by decide)
example : beta 3 1 2 1 (by decide) (reduction 3 1 1 0 marked) = 0 :=
  (reduction_kernel 3 1 1 0 (by decide)).2 _ |>.mpr ⟨marked, rfl⟩

-- Three lower circles: integral cohomology has 1,2,1 cyclic summands of order 3 in degrees
-- four, five and six.
example : (ordinary 3 1 3 ℤ).homology 0 ≃+ ℤ := ordinaryZero 3 1 2 ℤ (by decide)
example : (ordinary 3 1 3 ℤ).homology 4 ≃+ (Fin 1 → ZMod 3) := ordinaryGroup 3 1 2 (by decide) 0
example : (ordinary 3 1 3 ℤ).homology 5 ≃+ (Fin 2 → ZMod 3) := ordinaryGroup 3 1 2 (by decide) 1
example : (ordinary 3 1 3 ℤ).homology 6 ≃+ (Fin 1 → ZMod 3) := ordinaryGroup 3 1 2 (by decide) 2
example : Limits.IsZero ((ordinary 3 1 3 ℤ).homology 3) := ordinary_vanish 3 1 2 (by decide) 3
  (by decide) (.inl (by decide))
example : Limits.IsZero ((ordinary 3 1 3 ℤ).homology 7) := ordinary_vanish 3 1 2 (by decide) 7
  (by decide) (.inr (by decide))
example : (reduced 2 2 4 (ZMod 2)).homology 10 ≃+ (Fin 6 → ZMod 2) := modularGroup 2 2 4 2

end MooreSmashTest
