/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.AssociativeNormalModalLogicLogicDecidableIff

/-!
# Tests for decidability of an associative modal logic and its equational theory

Exercise `logicDecidable_iff` on the inconsistent logic `Set.univ`, on the consistent logic of the
two-element Boolean semigroup with constant bottom product, and on `AK₂`. Also check structural
formula and equation codes, malformed code handling (behavior outside the image of `formulaCode`),
and failure of `IsAssociativeNormal` on the empty set.

## References

* [S. B. Knudstorp, *Diamonds and Dominoes: Impossibility Results for Associative Modal Logics*
  (Proposition 2.3, final sentence, p. 4 of arXiv:2506.16366v2)][knudstorp2026diamonds]. Published
  edition: The Journal of Symbolic Logic (2026), pp. 1–26,
  https://doi.org/10.1017/jsl.2026.10256 (not read; unverified).
-/

namespace CSLibExtTest.Logic.AssociativeNormalModalLogicLogicDecidableIff

open AssociativeModalLogic AssociativeModalLogic.Wanted
open Cslib.Logic.Modal (Proposition)

private theorem univ_isAssociativeNormal : IsAssociativeNormal (Set.univ : Set (Formula ℕ)) :=
  ⟨⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ => trivial,
    fun _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ _ _ _ => trivial⟩, trivial⟩

-- Degenerate inconsistent case: `Set.univ` is decidable, so its equational theory is decidable.
example : EquationalTheoryDecidable (Set.univ : Set (Formula ℕ)) :=
  (logicDecidable_iff Set.univ univ_isAssociativeNormal).mp
    ⟨fun _ => true, Computable.const true, fun _ => by simp⟩

-- Backward direction on `Set.univ`: every algebra in `V_{Set.univ}` is trivial, so every equation
-- holds and the equational theory is decidable.
example : LogicDecidable (Set.univ : Set (Formula ℕ)) := by
  refine (logicDecidable_iff Set.univ univ_isAssociativeNormal).mpr
    ⟨fun _ => true, Computable.const true, fun e => ?_⟩
  simp only [true_iff]
  intro A _ B hB v
  have hbot : (⊥ : A) = ⊤ := hB .false trivial v
  have h1 : algebraEval B v e.1 = ⊤ := eq_top_iff.mpr (hbot ▸ bot_le)
  have h2 : algebraEval B v e.2 = ⊤ := eq_top_iff.mpr (hbot ▸ bot_le)
  exact h1.trans h2.symm

-- Malformed code handling: `Nat.pair 5 0` is not in the image of `formulaCode`, and a total
-- computable decider returning `false` on `Nat.pair 5 0` and `true` elsewhere still witnesses
-- `LogicDecidable Set.univ`, which transfers to `EquationalTheoryDecidable Set.univ`.
private theorem pair_five_not_formulaCode (φ : Formula ℕ) : formulaCode φ ≠ Nat.pair 5 0 := by
  intro h
  cases φ with
  | atom n =>
    have := congrArg (fun k => k.unpair.1) h
    simp [formulaCode] at this
  | false =>
    have := congrArg (fun k => k.unpair.1) h
    simp [formulaCode] at this
  | not ψ =>
    have := congrArg (fun k => k.unpair.1) h
    simp [formulaCode] at this
  | or ψ χ =>
    have := congrArg (fun k => k.unpair.1) h
    simp [formulaCode] at this
  | triangle op args =>
    have := congrArg (fun k => k.unpair.1) h
    simp [formulaCode] at this

example : EquationalTheoryDecidable (Set.univ : Set (Formula ℕ)) := by
  refine (logicDecidable_iff Set.univ univ_isAssociativeNormal).mp ?_
  refine ⟨fun n => decide (n ≠ Nat.pair 5 0), ?_, fun φ => ?_⟩
  · have hne : PrimrecPred (fun n : ℕ => n ≠ Nat.pair 5 0) :=
      (Primrec.eq.comp Primrec.id (Primrec.const (Nat.pair 5 0))).not
    exact hne.decide.to_comp
  · simp [pair_five_not_formulaCode φ]

-- Distinct formula constructors receive distinct natural-number codes.
example : formulaCode (.atom 0) ≠ formulaCode .false := by
  intro h
  have := congrArg (fun k => k.unpair.1) h
  simp [formulaCode] at this

example :
    formulaCode (binaryDiamond (.atom 0) (.atom 1)) ≠ formulaCode (.or (.atom 0) (.atom 1)) := by
  intro h
  have := congrArg (fun k => k.unpair.1) h
  simp [formulaCode, binaryDiamond] at this

-- Undecidability transfers in both directions for `AK₂`.
example : ¬ LogicDecidable {φ | AK2.{0, 0} φ} ↔ ¬ EquationalTheoryDecidable {φ | AK2.{0, 0} φ} :=
  not_congr (logicDecidable_iff {φ | AK2.{0, 0} φ} ak2_isLeast.1)

-- A consistent nontrivial associative normal modal logic: the logic of the two-element Boolean
-- semigroup with identically bottom product.
private def deadEndSemigroup : BooleanSemigroup Bool where
  product _ _ := false
  sup_left _ _ _ := rfl
  sup_right _ _ _ := rfl
  bot_left _ := rfl
  bot_right _ := rfl
  assoc _ _ _ := rfl

private def deadEndLogic : Set (Formula ℕ) :=
  {φ | AlgebraValid deadEndSemigroup φ}

private theorem algebraEval_deadEnd_eq_propositionalEval (v : ℕ → Bool) (φ : Formula ℕ) :
    (algebraEval deadEndSemigroup v φ = true) ↔
      propositionalEval (fun ψ => algebraEval deadEndSemigroup v ψ = true) φ := by
  induction φ with
  | atom n => rfl
  | false => simp [algebraEval, propositionalEval]
  | not ψ ih =>
    simp only [algebraEval, propositionalEval, ← ih]
    cases algebraEval deadEndSemigroup v ψ <;> decide
  | or ψ χ ihψ ihχ =>
    simp only [algebraEval, propositionalEval, ← ihψ, ← ihχ]
    cases algebraEval deadEndSemigroup v ψ <;> cases algebraEval deadEndSemigroup v χ <;> decide
  | triangle op args => rfl

private theorem algebraEval_substitute {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A)
    (σ : ℕ → Formula ℕ) (v : ℕ → A) (φ : Formula ℕ) :
    algebraEval B v (substitute σ φ) = algebraEval B (fun n => algebraEval B v (σ n)) φ := by
  induction φ with
  | atom n => rfl
  | false => rfl
  | not ψ ih => simp only [substitute, algebraEval, ih]
  | or ψ χ ihψ ihχ => simp only [substitute, algebraEval, ihψ, ihχ]
  | triangle op args ih =>
    cases op
    change B.product (algebraEval B v (substitute σ (args false)))
        (algebraEval B v (substitute σ (args true))) = _
    rw [ih false, ih true]
    rfl

private theorem deadEndLogic_isAssociativeNormal : IsAssociativeNormal deadEndLogic := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro φ h v
    exact (algebraEval_deadEnd_eq_propositionalEval v φ).mpr (h _)
  · intro φ ψ χ v
    rfl
  · intro φ ψ χ v
    rfl
  · intro φ v
    rfl
  · intro φ v
    rfl
  · intro φ ψ hφ himp v
    have h1 : algebraEval deadEndSemigroup v φ = true := hφ v
    have h2 :
        (algebraEval deadEndSemigroup v φ)ᶜ ⊔ algebraEval deadEndSemigroup v ψ = true := himp v
    rw [h1] at h2
    simpa using h2
  · intro σ φ hφ v
    rw [algebraEval_substitute]
    exact hφ _
  · intro φ ψ χ _ v
    rfl
  · intro φ ψ χ _ v
    rfl
  · intro v
    rfl

example : (.atom 0 : Formula ℕ) ∉ deadEndLogic ∧
    ¬ EquationalTheory deadEndLogic (.atom 0, .atom 1) ∧
    EquationalTheory deadEndLogic (binaryDiamond (.atom 0) (.atom 1), .false) ∧
    (LogicDecidable deadEndLogic ↔ EquationalTheoryDecidable deadEndLogic) := by
  refine ⟨?_, ?_, ?_, logicDecidable_iff deadEndLogic deadEndLogic_isAssociativeNormal⟩
  · intro h
    have := h (fun _ => false)
    simp [algebraEval] at this
  · intro h
    have hInV : InVariety deadEndLogic deadEndSemigroup := fun _ hφ => hφ
    have := h Bool deadEndSemigroup hInV (fun n => n == 0)
    simp [algebraEval] at this
  · intro A _ B hB v
    have hbot :
        binaryDiamond (.atom 0) (.atom 1) ∈ {φ | AlgebraValid deadEndSemigroup (.not φ)} :=
      fun _ => rfl
    have hmem : Proposition.not (binaryDiamond (.atom 0) (.atom 1)) ∈ deadEndLogic := hbot
    have hval := hB _ hmem v
    have h0 : (algebraEval B v (binaryDiamond (.atom 0) (.atom 1)))ᶜ = ⊤ := hval
    have h1 : algebraEval B v (binaryDiamond (.atom 0) (.atom 1)) = ⊥ :=
      compl_eq_top.mp h0
    exact h1

-- The empty set is not an associative normal modal logic.
example : ¬ IsAssociativeNormal (∅ : Set (Formula ℕ)) := by
  intro h
  exact h.2

end CSLibExtTest.Logic.AssociativeNormalModalLogicLogicDecidableIff
