/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.RandomizedNomination
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for nomination rules and randomized nomination rules

* A constant rule is impartial and has anonymous ballots.
* With three agents, the rule "the nominee of agent `0` wins" is impartial, negatively unanimous and
  monotone, and it excludes agent `0`.
* With two agents, no nomination rule is positively unanimous: at the only profile, both agents
  have score `1 = n - 1`.
* Impartial rules with anonymous ballots are constant: with three agents, such a rule has the same
  winner at any two profiles, and the rule "the nominee of agent `0` wins", impartial but not
  constant, does not have anonymous ballots.
* The randomized rule of a nomination rule puts probability `1` on the winner, and it is impartial
  when the nomination rule is.
* The symmetrization of a randomized nomination rule is symmetric.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.ImpartialNomination

open MathlibExt.GameTheory.SocialChoice.ImpartialNomination Convexity

private def constZero : NominationRule (Fin 3) := fun _ => 0

example : NominationRule.IsImpartial constZero := fun _ _ _ _ => Iff.rfl

example : NominationRule.HasAnonymousBallots constZero := fun _ _ _ => rfl

private def nomineeOfZero : NominationRule (Fin 3) := fun x => x.1 0

private theorem isImpartial_nomineeOfZero : NominationRule.IsImpartial nomineeOfZero := by
  intro x i y h
  rcases eq_or_ne i 0 with rfl | hi
  · simp only [nomineeOfZero, NominationProfile.update_apply_self]
    exact ⟨fun h' => absurd h' (x.2 0), fun h' => absurd h' h⟩
  · simp only [nomineeOfZero, NominationProfile.update_apply_of_ne x y h (Ne.symm hi)]

example : NominationRule.IsNegativelyUnanimous nomineeOfZero := by
  intro x i hs hx
  have hmem : (0 : Fin 3) ∈ Finset.univ.filter fun j => x.1 j = i := by
    simpa [nomineeOfZero] using hx
  rw [NominationProfile.score, Finset.card_eq_zero] at hs
  simp [hs] at hmem

example : NominationRule.IsMonotone nomineeOfZero := by
  intro i j hij x hx
  rcases eq_or_ne j 0 with rfl | hj
  · simp [nomineeOfZero]
  · simpa [nomineeOfZero, NominationProfile.update_apply_of_ne x i hij (Ne.symm hj)] using hx

example : ¬NominationRule.HasNoExclusion nomineeOfZero := fun h => by
  obtain ⟨x, hx⟩ := h 0
  exact x.2 0 hx

private def swapTwo : NominationProfile (Fin 2) := ⟨![1, 0], by decide⟩

example (φ : NominationRule (Fin 2)) : ¬NominationRule.IsPositivelyUnanimous φ := fun h => by
  have h0 := h swapTwo 0 (by decide)
  have h1 := h swapTwo 1 (by decide)
  exact absurd (h0.symm.trans h1) (by decide)

example (φ : NominationRule (Fin 3)) (x : NominationProfile (Fin 3)) :
    (NominationRule.toRandomized φ x).weights (φ x) = 1 := by
  simp [NominationRule.toRandomized]

example (φ : NominationRule (Fin 3)) (hφ : NominationRule.IsImpartial φ) :
    RandomizedRule.IsImpartial (NominationRule.toRandomized φ) := by
  intro x i y h
  simp only [NominationRule.toRandomized, StdSimplex.weights_single, Finsupp.single_apply,
    ← hφ x i y h]

example (φ : RandomizedRule (Fin 3)) :
    RandomizedRule.IsSymmetric (RandomizedRule.symmetrization φ) := by
  intro τ x i
  simp only [RandomizedRule.symmetrization_weights]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => by
    simp [NominationProfile.rename_mul]

-- With three agents, an impartial rule with anonymous ballots has the same winner at any two
-- profiles.
example (φ : NominationRule (Fin 3)) (hI : φ.IsImpartial) (hA : φ.HasAnonymousBallots)
    (x y : NominationProfile (Fin 3)) : φ x = φ y := by
  obtain ⟨i, hi⟩ :=
    (NominationRule.isImpartial_and_hasAnonymousBallots_iff (by simp) φ).mp ⟨hI, hA⟩
  rw [hi x, hi y]

-- The rule "the nominee of agent `0` wins" is impartial and takes the values `1` and `2`, so it
-- does not have anonymous ballots.
example : ¬NominationRule.HasAnonymousBallots nomineeOfZero := fun hA => by
  obtain ⟨i, hi⟩ := (NominationRule.isImpartial_and_hasAnonymousBallots_iff (by simp)
    nomineeOfZero).mp ⟨isImpartial_nomineeOfZero, hA⟩
  have h1 := hi ⟨![1, 0, 0], by decide⟩
  have h2 := hi ⟨![2, 0, 0], by decide⟩
  simp only [nomineeOfZero, Matrix.cons_val_zero] at h1 h2
  exact absurd (h1.trans h2.symm) (by decide)

end MathlibExtTest.GameTheory.SocialChoice.ImpartialNomination
