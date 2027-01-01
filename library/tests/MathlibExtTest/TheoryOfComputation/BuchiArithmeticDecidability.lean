/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.BuchiArithmeticDecidability

/-!
# Tests for the decidability of Büchi arithmetic

The theorem `buchi_arithmetic_decidable` is exercised through corollaries: the true-sentence
codes form a recursively enumerable set with a computable complement, and the codes of false
sentences form a computable set, by a reduction that sends a code `n` to the code of the
negation `n → ⊥`. Concrete sentences with the relation `V₂`, a successor term and a quantifier
show that the predicate separates true from false sentences.
-/

namespace MathlibExtTest.TheoryOfComputation.BuchiArithmeticDecidability

open FirstOrder FirstOrder.Language Cslib.Logic.BuchiArithmeticWanted

/-- The predicate decided by the theorem: `n` codes a sentence true in `ℕ`. -/
private def TrueCode (n : ℕ) : Prop :=
  ∃ φ : BuchiLanguage.Sentence, codeSentence φ = n ∧ ℕ ⊨ φ

/-- The true-sentence codes form a recursively enumerable set. -/
example : REPred TrueCode :=
  buchi_arithmetic_decidable.to_re

/-- The complement of the set of true-sentence codes is computable. -/
example : ComputablePred fun n => ¬ TrueCode n :=
  buchi_arithmetic_decidable.not

private theorem pair_ne_zero {a b : ℕ} (ha : a ≠ 0) : Nat.pair a b ≠ 0 := fun h =>
  ha (by simpa using congrArg (fun x => x.unpair.1) h)

private theorem code_eq_zero {n : ℕ} {φ : BuchiLanguage.BoundedFormula Empty n}
    (h : codeFormula φ = 0) : φ = .falsum := by
  cases φ with
  | falsum => rfl
  | equal => exact absurd h (pair_ne_zero one_ne_zero)
  | rel => exact absurd h (pair_ne_zero two_ne_zero)
  | imp => exact absurd h (pair_ne_zero three_ne_zero)
  | all => exact absurd h (pair_ne_zero four_ne_zero)

/-- A code `n` belongs to a false sentence iff the code of its negation `n → ⊥` belongs to a
true sentence. -/
private theorem false_iff_neg_true (n : ℕ) :
    (∃ φ : BuchiLanguage.Sentence, codeSentence φ = n ∧ ¬ ℕ ⊨ φ) ↔
      TrueCode (Nat.pair 3 (Nat.pair n 0)) := by
  constructor
  · rintro ⟨φ, rfl, hφ⟩
    exact ⟨φ.imp .falsum, rfl, hφ⟩
  · rintro ⟨ψ, hψ, htrue⟩
    cases ψ with
    | falsum => exact absurd hψ.symm (pair_ne_zero three_ne_zero)
    | equal => simp [codeSentence, codeFormula, Nat.pair_eq_pair] at hψ
    | rel => simp [codeSentence, codeFormula, Nat.pair_eq_pair] at hψ
    | all => simp [codeSentence, codeFormula, Nat.pair_eq_pair] at hψ
    | imp φ χ =>
      simp only [codeSentence, codeFormula, Nat.pair_eq_pair, true_and] at hψ
      obtain ⟨hφ, hχ⟩ := hψ
      cases code_eq_zero hχ
      exact ⟨φ, hφ, htrue⟩

/-- The codes of false sentences form a computable set. -/
theorem false_codes_computable :
    ComputablePred fun n : ℕ => ∃ φ : BuchiLanguage.Sentence, codeSentence φ = n ∧ ¬ ℕ ⊨ φ := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 buchi_arithmetic_decidable
  have hneg : Computable fun n : ℕ => Nat.pair 3 (Nat.pair n 0) :=
    (Primrec₂.natPair.comp (Primrec.const 3)
      (Primrec₂.natPair.comp Primrec.id (Primrec.const 0))).to_comp
  refine ComputablePred.computable_iff.2 ⟨fun n => f (Nat.pair 3 (Nat.pair n 0)), hf.comp hneg,
    funext fun n => propext ((false_iff_neg_true n).trans (Iff.of_eq (congrFun hfeq _)))⟩

/-- The numeral `0`. -/
private def zero : BuchiLanguage.Term (Empty ⊕ Fin 0) :=
  .func (BuchiFunctions.zero : BuchiLanguage.Functions 0) Fin.elim0

/-- The numeral `S 0`. -/
private def one : BuchiLanguage.Term (Empty ⊕ Fin 0) :=
  .func (BuchiFunctions.succ : BuchiLanguage.Functions 1) ![zero]

/-- The numeral `S (S 0)`. -/
private def two : BuchiLanguage.Term (Empty ⊕ Fin 0) :=
  .func (BuchiFunctions.succ : BuchiLanguage.Functions 1) ![one]

/-- `V₂(2, 2)`: the largest power of two dividing `2` is `2`. -/
private def v2TwoTwo : BuchiLanguage.Sentence :=
  .rel (BuchiRelations.v2 : BuchiLanguage.Relations 2) ![two, two]

/-- `V₂(1, 2)`: false, since `2` does not divide `1`. -/
private def v2OneTwo : BuchiLanguage.Sentence :=
  .rel (BuchiRelations.v2 : BuchiLanguage.Relations 2) ![one, two]

/-- `∀ x, x = x`. -/
private def reflAll : BuchiLanguage.Sentence :=
  (BoundedFormula.equal (.var (Sum.inr 0)) (.var (Sum.inr 0))).all

example : TrueCode (codeSentence v2TwoTwo) := by
  refine ⟨v2TwoTwo, rfl, ⟨1, rfl, dvd_refl 2, fun k hk => ?_⟩⟩
  by_contra hle
  have h4 : 2 < 2 ^ (k + 1) :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  change 2 % 2 ^ (k + 1) = 0 at hk
  rw [Nat.mod_eq_of_lt h4] at hk
  exact two_ne_zero hk

example : TrueCode (codeSentence reflAll) :=
  ⟨reflAll, rfl, fun _ => rfl⟩

/-- `V₂(1, 2)` is false, so its code lies in the computable set of false-sentence codes, and
the code of its negation is a true-sentence code. -/
example : TrueCode (Nat.pair 3 (Nat.pair (codeSentence v2OneTwo) 0)) := by
  refine (false_iff_neg_true _).1 ⟨v2OneTwo, rfl, ?_⟩
  rintro ⟨k, -, hd, -⟩
  change 2 ∣ 1 at hd
  exact absurd hd (by decide)

/-- The code `0` belongs only to `⊥`, which is false. -/
example : ¬ TrueCode 0 := by
  rintro ⟨φ, hφ, htrue⟩
  cases code_eq_zero hφ
  exact htrue

end MathlibExtTest.TheoryOfComputation.BuchiArithmeticDecidability
