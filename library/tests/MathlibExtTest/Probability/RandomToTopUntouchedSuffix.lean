/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomToTopUntouchedSuffix
import Mathlib.Tactic.NormNum

/-! # Finite random-to-top likelihood and distance checks -/

open MathlibExt.Probability.RandomToTopUntouchedSuffix

namespace MathlibExtTest.Probability.RandomToTopUntouchedSuffix

-- Enumerate all equally weighted request histories by adding one letter, using ordinary
-- lists for the oracle. A final deck has a Lehmer rank between 0 and n!-1; 14-bit digits
-- retain its complete count (5^6 < 2^14). No coupon or suffix law is used to obtain it.
private def rank : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.filter (· < x)).length * xs.length.factorial + rank xs

private def census (n : ℕ) : ℕ → List ℕ → ℕ
  | 0, xs => 1 <<< (14 * rank xs)
  | t + 1, xs => ((List.range n).map (fun a ↦ census n t (a :: xs.erase a))).sum

-- The last two totals are ∑(U-P)₊ and max(1-P/U), before dividing respectively by
-- n! n^t and n^t. In particular the calculation is done across individual decks.
private def summary (n t : ℕ) :=
  let z := census n t (List.range n)
  let counts := (List.range n.factorial).map (fun j ↦ (z >>> (14 * j)) % (1 <<< 14))
  let deltas := counts.map (fun v ↦ n ^ t - n.factorial * v)
  [counts.sum, counts.head!, counts.getLast!, deltas.sum, deltas.foldl max 0]

example : summary 3 4 = [81, 14, 13, 9, 3] := by decide +kernel

example : summary 4 5 = [1024, 51, 35, 2208, 184] := by decide +kernel

example : summary 5 2 = [25, 2, 0, 2500, 25] := by decide +kernel

example : summary 5 6 = [15625, 202, 80, 361500, 6025] := by decide +kernel

-- The bottom increasing run can include a touched card: four unseen labels, but the
-- full identity deck is increasing. The second history has a genuinely mixed suffix.
example : let w : Fin 2 → Fin 5 := ![0, 0]
    ((display w).val, untouched w, suffix (display w)) = ([0, 1, 2, 3, 4], 4, 5) := by
  decide +kernel

example : let w : Fin 6 → Fin 5 := ![2, 4, 1, 4, 2, 1]
    ((display w).val, untouched w, suffix (display w)) = ([1, 2, 4, 0, 3], 2, 2) := by
  decide +kernel


-- These independent evaluations use the public distance theorems and inclusion–exclusion
-- for untouched types, not the directly enumerated deck counts above.
example : MetaMathlibExt.separationDistance (shuffle 5 6) (uniformDeck 5) = 241 / 625 := by
  rw [separation]
  simp_rw [missed_exact]
  norm_num [Finset.sum_range_succ, Nat.choose]

example : MathlibExt.Probability.TotalVariationDistance.totalVariationDist
    (shuffle 5 6).toMeasure (uniformDeck 5).toMeasure = 241 / 1250 := by
  rw [variation_formula]
  simp_rw [ratio, missed_exact]
  norm_num [Finset.sum_range_succ, Nat.choose, Nat.factorial]

example : MathlibExt.Probability.TotalVariationDistance.totalVariationDist
    (shuffle 5 2).toMeasure (uniformDeck 5).toMeasure = 5 / 6 := by
  rw [variation_formula]
  simp_rw [ratio, missed_exact]
  norm_num [Finset.sum_range_succ, Nat.choose, Nat.factorial]

-- With no labels and one request there is no word. The total arithmetic formula is
-- zero even at zero missing labels, unlike the unit mass for an empty request history.
example : missed 0 1 0 = 0 ∧ missed 0 0 0 = 1 := by
  simp [missed_exact]

-- Of the 202 histories producing the identity, exactly 90 have two untouched cards.
private def initialFive : Deck 5 := ⟨List.finRange 5, .refl _⟩

example : ((PMF.map (fun w : Fin 6 → Fin 5 ↦ (display w, untouched w))
      (wordLaw 5 6)) (initialFive, 2)).toReal / ((shuffle 5 6) initialFive).toReal = 45 / 101 := by
  rw [posterior, show suffix initialFive = 5 by decide +kernel]
  simp_rw [ratio, missed_exact]
  norm_num [Finset.sum_range_succ, Nat.choose, Nat.factorial]

end MathlibExtTest.Probability.RandomToTopUntouchedSuffix
