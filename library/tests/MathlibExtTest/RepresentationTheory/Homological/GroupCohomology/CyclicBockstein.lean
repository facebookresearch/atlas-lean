/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicBockstein

open CategoryTheory groupCohomology groupCohomology.Bockstein

noncomputable section

private abbrev C (m : ℕ) := Multiplicative (ZMod m)

private lemma size (m : ℕ) [NeZero m] : Fintype.card (C m) = m :=
  (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card m)

-- An equality at the carry threshold counts; one unit below it does not.
example : let x := Multiplicative.ofAdd (4 : ZMod 6)
    carryCocycle 6 (x, Multiplicative.ofAdd 1) = 0 ∧
      carryCocycle 6 (x, Multiplicative.ofAdd 2) = 1 := by
  intro x; constructor <;> rw [carryCocycle_apply] <;> decide

-- The boundary of minus twice the residue character is minus twice the positive carry.
example : beta (C 6) 6 1 ((-2 : ℤ) • H1π _ (residue 6)) =
    (-2 : ℤ) • H2π _ (carryCocycle 6) := by
  rw [map_zsmul, beta_residue]

-- Having order six is stronger than being nonzero: neither two nor three copies vanish.
example : let x := H2π _ (carryCocycle 6)
    (2 : ℕ) • x ≠ 0 ∧ (3 : ℕ) • x ≠ 0 ∧ (6 : ℕ) • x = 0 := by
  intro x
  have test (k : ℕ) : k • x = 0 ↔ 6 ∣ k := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, carry_order]
  exact ⟨(by decide : ¬6 ∣ 2) ∘ (test 2).mp, (by decide : ¬6 ∣ 3) ∘ (test 3).mp,
    (test 6).mpr (dvd_refl 6)⟩

-- In characteristic two the carry class is still detected by the same coefficient boundary.
example : let x := H1π _ (residue 2)
    addOrderOf (beta (C 2) 2 1 x) = 2 ∧ beta (C 2) 2 2 (beta (C 2) 2 1 x) = 0 := by
  intro x
  constructor
  · exact (congrArg addOrderOf (beta_residue 2)).trans (carry_order 2)
  · rw [(parity (C 2) 2 (size 2) 2).2 (by decide)]; rfl

-- Even-degree reduction from the square modulus is onto; a nonzero class in degree
-- seven does not lift. Both maps below are the actual coefficient reduction from 36 to 6.
private abbrev reduce₆ (n : ℕ) : H (C 6) (ZMod 36) n ⟶ H (C 6) (ZMod 6) n :=
  (groupCohomology.functor ℤ (C 6) n).map ((Rep.trivialFunctor ℤ (C 6)).map (ModuleCat.ofHom
    (ZMod.castHom (dvd_mul_right 6 6) (ZMod 6)).toAddMonoidHom.toIntLinearMap))

example (x : H (C 6) (ZMod 6) 8) : ∃ y, reduce₆ 8 y = x :=
  (lifts_iff (C 6) 6 (size 6) 8 x).mpr (Or.inl (by decide))

example : let e := modIso (C 6) 6 (size 6) 7
    ¬ ∃ y, reduce₆ 7 y = e.inv (2 : ZMod 6) := by
  intro e h
  rcases (lifts_iff (C 6) 6 (size 6) 7 _).mp h with h | h
  · exact (by decide : ¬ Even 7) h
  · have hz := congrArg e.hom h
    rw [Iso.inv_hom_id_apply, map_zero] at hz
    exact (by decide : (2 : ZMod 6) ≠ 0) hz

-- The integral boundary followed by reduction yields the same carry class, not its negative.
example : reduction (C 6) 6 2 (integral (C 6) 6 1 (H1π _ (residue 6))) =
    H2π _ (carryCocycle 6) :=
  (ConcreteCategory.congr_hom (integral_reduce (C 6) 6 1) _).trans (beta_residue 6)

-- Below the square modulus, degree-seven classes map bijectively to degree-eight classes.
example (y : H (C 4) (ZMod 4) 8) : ∃! x, beta (C 4) 4 7 x = y := by
  have := (parity (C 4) 4 (size 4) 7).1 (by decide)
  exact (ConcreteCategory.bijective_of_isIso (beta (C 4) 4 7)).existsUnique y

-- At modulus one even the degree-zero zero map is an isomorphism: both groups vanish.
example : beta (C 1) 1 0 = 0 ∧ IsIso (beta (C 1) 1 0) := by
  have h (n : ℕ) : Limits.IsZero (H (C 1) (ZMod 1) n) :=
    (ModuleCat.isZero_iff_subsingleton.mpr (inferInstance : Subsingleton (ZMod 1))).of_iso
      (modIso (C 1) 1 (size 1) n)
  exact ⟨(parity (C 1) 1 (size 1) 0).2 (by decide), (h 0).isIso (h 1) _⟩
