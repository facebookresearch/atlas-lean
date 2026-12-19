/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.AssociativeNormalModalLogicAk2IsLeast
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Tests for the least associative normal modal logic

Exercise normality on a multiplication frame with three distinct positive factors, and
use minimality to derive one direction of associativity in every associative normal logic.
The atom counterexample ensures that the semantic logic is a proper set of formulas.
Propositional evaluation treats a whole binary diamond as an atom, while substitution
descends into both of its operands in order. Algebraic completeness gives the associativity axiom
in the variety of `AK₂`, a Boolean semigroup in that variety refuting the atom counterexample, and
the equality of two associative normal logics with the same formulas valid in their varieties.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Definition 2.1 and the remark after Definition 2.6 that
`AK₂ = Log(A)`, numbered as in
https://arxiv.org/abs/2506.16366v2.
-/

namespace CSLibExtTest.Logic.AssociativeNormalModalLogicAk2IsLeast

open AssociativeModalLogic AssociativeModalLogic.Wanted
open Cslib.Logic.Modal (Model Satisfies Proposition)

private def multiplicationModel : Model ℕ signature ℕ where
  toFrame := Frame.ofSemigroup ℕ
  v x n := x = if n = 0 then 5 else if n = 1 then 7 else 11

example : Satisfies multiplicationModel 385
    (binaryDiamond (.atom 0) (binaryDiamond (.atom 1) (.atom 2))) := by
  have h := ak2_isLeast.1.2 ℕ (Frame.ofSemigroup ℕ)
    (Frame.ofSemigroup_isAssociative ℕ) multiplicationModel rfl 385
  apply (Satisfies.iff_iff_iff.mp h).mp
  change Satisfies multiplicationModel 385
    (binaryDiamond (binaryDiamond (.atom 0) (.atom 1)) (.atom 2))
  rw [satisfies_binaryDiamond]
  refine ⟨35, 11, ?_, by simp [multiplicationModel, Satisfies], rfl⟩
  change Satisfies multiplicationModel 35 (binaryDiamond (.atom 0) (.atom 1))
  rw [satisfies_binaryDiamond]
  exact ⟨5, 7, by simp [multiplicationModel, Satisfies],
    by simp [multiplicationModel, Satisfies], rfl⟩

example : Satisfies multiplicationModel 35
    (Proposition.iff (binaryDiamond (.or (.atom 0) (.atom 2)) (.atom 1))
      (.or (binaryDiamond (.atom 0) (.atom 1)) (binaryDiamond (.atom 2) (.atom 1)))) :=
  ak2_isLeast.1.1.2.1 (.atom 0) (.atom 2) (.atom 1) ℕ (Frame.ofSemigroup ℕ)
    (Frame.ofSemigroup_isAssociative ℕ) multiplicationModel rfl 35

example : ¬ AK2.{0, 0} (.atom 0) := by
  intro h
  have hs := h ℕ (Frame.ofSemigroup ℕ) (Frame.ofSemigroup_isAssociative ℕ)
    multiplicationModel rfl 7
  change 7 = 5 at hs
  contradiction

example (L : Set (Formula ℕ)) (hL : IsAssociativeNormal L) :
    Proposition.imp (binaryDiamond (binaryDiamond (.atom 0) (.atom 1)) (.atom 2))
      (binaryDiamond (.atom 0) (binaryDiamond (.atom 1) (.atom 2))) ∈ L := by
  apply ak2_isLeast.2 hL
  intro X F hF M hM x
  apply Satisfies.imp_iff_imp.mpr
  exact (Satisfies.iff_iff_iff.mp (ak2_isLeast.1.2 X F hF M hM x)).mp

/-- Propositional evaluation passes a whole binary diamond to the valuation: here the diamond
is true while both of its atoms are false. -/
example :
    let v : Formula ℕ → Prop := fun φ => φ = binaryDiamond (.atom 0) (.atom 1)
    propositionalEval v (binaryDiamond (.atom 0) (.atom 1)) ∧
      ¬ propositionalEval v (.atom 0) ∧ ¬ propositionalEval v (.atom 1) := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [propositionalEval, binaryDiamond]

/-- Substitution descends into both operands of a binary diamond, keeping their order. -/
example :
    substitute (fun n => if n = 0 then .false else .not .false)
        (binaryDiamond (.atom 0) (.atom 1)) =
      binaryDiamond .false (.not .false) := by
  simp only [binaryDiamond, substitute]
  congr 1
  funext i
  cases i <;> rfl

/-! ### Algebraic completeness -/

-- The associativity axiom holds in every Boolean semigroup that validates `AK₂`.
example : VarietyValid {φ | AK2.{0, 0} φ} associativityAxiom :=
  (mem_iff_varietyValid _ ak2_isLeast.1 _).1 ak2_isLeast.1.2

-- The atom `p` is outside `AK₂`, so some Boolean semigroup validating `AK₂` refutes it under some
-- valuation.
example : ∃ (A : Type) (_ : BooleanAlgebra A) (B : BooleanSemigroup A) (v : ℕ → A),
    InVariety {φ | AK2.{0, 0} φ} B ∧ algebraEval B v (.atom 0) ≠ ⊤ := by
  have hp : ¬ AK2.{0, 0} (.atom 0) := by
    intro h
    have hs := h ℕ (Frame.ofSemigroup ℕ) (Frame.ofSemigroup_isAssociative ℕ)
      multiplicationModel rfl 7
    change 7 = 5 at hs
    contradiction
  have h : ¬ VarietyValid {φ | AK2.{0, 0} φ} (.atom 0) := fun h =>
    hp ((mem_iff_varietyValid _ ak2_isLeast.1 _).2 h)
  simp only [VarietyValid, AlgebraValid, not_forall] at h
  obtain ⟨A, inst, B, hB, v, hv⟩ := h
  exact ⟨A, inst, B, v, hB, hv⟩

-- Two associative normal logics with the same formulas valid in their varieties are equal.
example (L L' : Set (Formula ℕ)) (hL : IsAssociativeNormal L) (hL' : IsAssociativeNormal L')
    (h : ∀ φ, VarietyValid L φ ↔ VarietyValid L' φ) : L = L' :=
  Set.ext fun φ =>
    (mem_iff_varietyValid L hL φ).trans ((h φ).trans (mem_iff_varietyValid L' hL' φ).symm)

end CSLibExtTest.Logic.AssociativeNormalModalLogicAk2IsLeast
