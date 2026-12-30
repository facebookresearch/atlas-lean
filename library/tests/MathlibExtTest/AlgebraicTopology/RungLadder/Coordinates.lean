/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.RungLadder.Coordinates
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Tests of the topology and signed coordinates of the two-rail ladder -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AddCommGrpCat Set AlgebraicTopology
open AlgebraicTopology.RationalLadder
open scoped unitInterval

namespace RationalLadderTest

private def left : Set.Icc (0 : ℚ) 1 := ⟨0, by norm_num⟩
private def mid : Set.Icc (0 : ℚ) 1 := ⟨1 / 2, by norm_num⟩
private def right : Set.Icc (0 : ℚ) 1 := ⟨1, by norm_num⟩
private lemma ml : mid ≠ left := by
  intro h; have := congrArg Subtype.val h; norm_num [mid, left] at this
private lemma mr : mid ≠ right := by
  intro h; have := congrArg Subtype.val h; norm_num [mid, right] at this
private lemma lr : left ≠ right := by
  intro h; have := congrArg Subtype.val h; norm_num [left, right] at this

-- An irrational abscissa occurs on both rails but cannot occur in the overlap.
-- At the rational midpoint we keep the point at height one-third.
example : (∃ x : I, Irrational x.val ∧ (∃ a b : Space, a.val = (x, 0) ∧ b.val = (x, 1)) ∧
    ¬∃ z : Overlap, z.val.val.1 = x) ∧ ∃ z : Overlap, overlapEquiv z = mid := by
  obtain ⟨r, hr, h₀, h₁⟩ := exists_irrational_btwn (zero_lt_one : (0 : ℝ) < 1)
  let x : I := ⟨r, h₀.le, h₁.le⟩
  refine ⟨⟨x, hr, ⟨⟨(x, 0), Or.inl rfl⟩, ⟨(x, 1), Or.inr (Or.inl rfl)⟩, rfl, rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨z, eq⟩; have e := (overlap_abscissa z).trans eq
    exact hr.ne_rat (overlapEquiv z).val (congrArg Subtype.val e).symm
  · let y : I := ⟨1 / 3, by norm_num⟩
    let z : Overlap := ⟨⟨(abscissa mid, y), Or.inr (Or.inr (mem_range_self _))⟩,
      fun e => by have := congrArg Subtype.val e; norm_num [y] at this,
      fun e => by have := congrArg Subtype.val e; norm_num [y] at this⟩
    refine ⟨z, Subtype.ext (Rat.cast_injective (α := ℝ) ?_)⟩
    exact congrArg Subtype.val (overlap_abscissa z)

-- Replacing reference 0 by 1 sends 2 on the midpoint rung to coefficients 2 on
-- the midpoint and -2 = 4 on the old reference over Z/6. Using the midpoint itself
-- as reference drops its entry, leaving just -2 on the old reference.
example : let G := of (ZMod 6)
    let q : {q : Set.Icc (0 : ℚ) 1 // q ≠ left} := ⟨mid, ml⟩
    let v := (coordinates left G).inv (Finsupp.single q 2)
    ((coordinates right G).hom v) ⟨mid, mr⟩ = 2 ∧
    ((coordinates right G).hom v) ⟨left, lr⟩ = 4 ∧
    (coordinates mid G).hom v = Finsupp.single ⟨left, ml.symm⟩ (-2) := by
  intro G q v
  have r := change_reference left right G q 2
  have m := change_reference left mid G q 2
  change (coordinates right G).hom v = _ at r
  change (coordinates mid G).hom v = _ at m
  have nr : q.val ≠ right := mr
  have nm : q.val = mid := rfl
  rw [dite_eq_right nr, dite_eq_right lr] at r
  rw [dite_eq_left nm, dite_eq_right ml.symm, zero_sub, ← Finsupp.single_neg] at m
  refine ⟨?_, ?_, m⟩ <;> rw [r] <;> simp [q, ml, ml.symm, G]
  decide

-- The marked integral generator distinguishes three copies from two.
example : let q : {q : Set.Icc (0 : ℚ) 1 // q ≠ left} := ⟨mid, ml⟩
    (3 : ℤ) • integralBasis left q ≠ (2 : ℤ) • integralBasis left q := by
  intro q h
  have e := congrArg (fun v => (integralBasis left).repr v q) h
  simp at e

end RationalLadderTest
