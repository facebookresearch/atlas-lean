/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.SpectralSequence.FiniteOutgoing
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.ZMod.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# Rational term with a nonzero finite outgoing target

The term at `(0, 0)` is rational. Its page-two target `(2, -1)` is
`ZMod 3`, and every possible incoming source is zero. The rational term
survives to page three and the differential to the finite target vanishes.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.SpectralSequence.FiniteOutgoing

private abbrev zeroGroup : AddCommGrpCat.{0} := AddCommGrpCat.of PUnit

private def term (i : ℤ × ℤ) : AddCommGrpCat.{0} :=
  if i = (0, 0) then AddCommGrpCat.of ℚ
  else if i = (2, -1) then AddCommGrpCat.of (ZMod 3)
  else zeroGroup

private def testPage (r : ℤ) :
    HomologicalComplex AddCommGrpCat.{0} (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) where
  X := term
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private noncomputable def sequence : E₂CohomologicalSpectralSequence AddCommGrpCat.{0} where
  page r _ := testPage r
  iso r _ i _ _ :=
    ((testPage r).isoHomologyπ _ i rfl (by rfl)).symm ≪≫
      (testPage r).iCyclesIso i _ rfl (by rfl)

private theorem incoming (r : ℤ) (hr : 2 ≤ r) :
    IsZero ((sequence.page 2 le_rfl).X (0 - r, 0 + r - 1)) := by
  change IsZero (term (0 - r, 0 + r - 1))
  have hRat : (0 - r, 0 + r - 1) ≠ ((0, 0) : ℤ × ℤ) := by
    intro h
    have h₁ := congrArg Prod.fst h
    omega
  have hFinite : (0 - r, 0 + r - 1) ≠ ((2, -1) : ℤ × ℤ) := by
    intro h
    have h₁ := congrArg Prod.fst h
    omega
  simp only [term, if_neg hRat, if_neg hFinite]
  exact AddCommGrpCat.isZero_of_subsingleton _

private theorem outgoing (r : ℤ) (hr : 2 ≤ r) :
    Finite ((sequence.page 2 le_rfl).X (0 + r, 0 + (1 - r))) := by
  change Finite (term (0 + r, 0 + (1 - r)))
  have hRat : (0 + r, 0 + (1 - r)) ≠ ((0, 0) : ℤ × ℤ) := by
    intro h
    have h₁ := congrArg Prod.fst h
    omega
  simp only [term, if_neg hRat]
  split
  · infer_instance
  · infer_instance

/-- A rational term survives a differential with genuinely nonzero finite target. -/
theorem rational_term_survives_finite_target :
    ∃ E : E₂CohomologicalSpectralSequence AddCommGrpCat.{0},
      Nonempty (AddCommGrpCat.of ℚ ≅ (E.page 3 (by decide)).X (0, 0)) ∧
        (E.page 2 le_rfl).d (0, 0) (2, -1) = 0 ∧
          ¬ IsZero ((E.page 2 le_rfl).X (2, -1)) := by
  let e₂ : AddCommGrpCat.of ℚ ≅ (sequence.page 2 le_rfl).X (0, 0) :=
    eqToIso (by
      change AddCommGrpCat.of ℚ = term (0, 0)
      simp [term])
  letI : DivisibleBy (AddCommGrpCat.of ℚ) ℕ := AddGroup.divisibleByNatOfDivisibleByInt ℚ
  have h₃ : (2 : ℤ) ≤ 3 := by decide
  obtain ⟨⟨e₃⟩, _, _⟩ := sequence.pageX_iso_and_zero_differentials_of_finite_outgoing
    le_rfl 0 0 e₂ incoming outgoing 3 h₃ h₃
  obtain ⟨_, hOut₂, _⟩ := sequence.pageX_iso_and_zero_differentials_of_finite_outgoing
    le_rfl 0 0 e₂ incoming outgoing 2 le_rfl le_rfl
  refine ⟨sequence, ⟨e₂ ≪≫ e₃⟩, hOut₂ (2, -1), ?_⟩
  intro hZ
  change IsZero (term (2, -1)) at hZ
  have hEq : term (2, -1) = AddCommGrpCat.of (ZMod 3) := by
    have hd : ((2, -1) : ℤ × ℤ) ≠ (0, 0) := by decide
    simp [term, hd]
  rw [hEq] at hZ
  letI : Subsingleton (ZMod 3) := AddCommGrpCat.subsingleton_of_isZero hZ
  exact (zero_ne_one : (0 : ZMod 3) ≠ 1) (Subsingleton.elim _ _)

/-- Every rational-to-cyclic-three morphism vanishes. -/
theorem rational_to_zmod_three_eq_zero
    (f : AddCommGrpCat.of ℚ ⟶ AddCommGrpCat.of (ZMod 3)) : f = 0 := by
  letI : DivisibleBy (AddCommGrpCat.of ℚ) ℕ := AddGroup.divisibleByNatOfDivisibleByInt ℚ
  exact AddCommGrpCat.hom_eq_zero_of_divisibleBy_of_finite f

end MathlibExtTest.SpectralSequence.FiniteOutgoing
