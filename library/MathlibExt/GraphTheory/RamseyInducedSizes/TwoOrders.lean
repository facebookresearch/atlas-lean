/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Counting size pairs at two possible orders

The two maps from the index to the realized vertex count need not have disjoint images.
Injectivity of each map on the index set limits the overcount to a factor of two.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem sum_columns_le {α β ι : Type*} [DecidableEq α] (P : Finset (α × β))
    (L : Finset ι) (g : ι → α) (hg : Set.InjOn g (L : Set ι)) :
    (∑ i ∈ L, (P.filter fun x => x.1 = g i).card) ≤ P.card := by
  calc
    _ = ∑ a ∈ L.image g, (P.filter fun x => x.1 = a).card := (sum_image hg).symm
    _ = (P.filter (fun x => x.1 ∈ L.image g)).card := sum_card_fiberwise_eq_card_filter ..
    _ ≤ _ := card_filter_le ..

/-- If at every `i ∈ L` one of the columns `g i` and `h i` of `P` has size at least `b`, and
each map is injective on `L`, then `L.card * b ≤ 2 * P.card`. -/
public theorem count_two_columns {α β ι : Type*} [DecidableEq α] (P : Finset (α × β))
    (L : Finset ι) (g h : ι → α) (hg : Set.InjOn g (L : Set ι)) (hh : Set.InjOn h (L : Set ι))
    (b : ℝ) (hb : ∀ i ∈ L, b ≤ (P.filter fun x => x.1 = g i).card ∨
      b ≤ (P.filter fun x => x.1 = h i).card) : (L.card : ℝ) * b ≤ 2 * P.card := by
  let col (a : α) : ℝ := (P.filter fun x => x.1 = a).card
  have hsum (f : ι → α) (hf : Set.InjOn f (L : Set ι)) : (∑ i ∈ L, col (f i)) ≤ P.card := by
    dsimp only [col]
    exact_mod_cast sum_columns_le P L f hf
  calc
    (L.card : ℝ) * b = ∑ _i ∈ L, b := by simp
    _ ≤ ∑ i ∈ L, (col (g i) + col (h i)) := by
      apply sum_le_sum
      intro i hi
      obtain ha | ha := hb i hi
      · exact le_add_of_le_of_nonneg ha (Nat.cast_nonneg _)
      · exact le_add_of_nonneg_of_le (Nat.cast_nonneg _) ha
    _ ≤ _ := by rw [sum_add_distrib]; linarith only [hsum g hg, hsum h hh]

/-- Suppose `n > 0`, there are at least `a n` indices in `L`, all at least `f`, and for each
index `i` either column `(i - f) + h` or column `2 * (i - f) + h` of `P` has size at least
`b n^(3/2)`, with `b ≥ 0`. Then `P` has size at least `(a b / 2) n^(5/2)`. -/
public theorem count_pairs_five_halves (P : Finset (ℕ × ℕ)) (L : Finset ℕ) {n f h : ℕ}
    (hn : 0 < n) {a b : ℝ} (hb : 0 ≤ b) (hL : a * n ≤ L.card) (hf : ∀ i ∈ L, f ≤ i)
    (hcol : ∀ i ∈ L, b * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (P.filter fun x => x.1 = i - f + h).card ∨
      b * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (P.filter fun x => x.1 = 2 * (i - f) + h).card) :
    a * b / 2 * (n : ℝ) ^ (5 / 2 : ℝ) ≤ P.card := by
  have hinj (d : ℕ) (hd : d = 1 ∨ d = 2) : Set.InjOn (fun i => d * (i - f) + h) (L : Set ℕ) := by
    intro i hi j hj heq
    have hi' := hf i hi
    have hj' := hf j hj
    rcases hd with rfl | rfl <;> dsimp only at heq <;> omega
  have hsum := count_two_columns P L (fun i => i - f + h) (fun i => 2 * (i - f) + h)
    (by simpa only [one_mul] using hinj 1 (Or.inl rfl)) (hinj 2 (Or.inr rfl)) _ hcol
  have hscale := mul_le_mul_of_nonneg_right hL (mul_nonneg hb (Real.rpow_nonneg (Nat.cast_nonneg n)
    (3 / 2 : ℝ)))
  rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
  linarith only [hscale, hsum]

end MathlibExt.GraphTheory.RamseyInducedSizes
