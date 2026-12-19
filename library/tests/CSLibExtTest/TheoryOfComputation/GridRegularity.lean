/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.GridRegularity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for uniform products of regular matrices

The uniform-product theorem bounds the fraction of pairs with relative error at least `1/2`.
Two corollaries use moment orders `2` and `4`, with `ε = 1/100`, on matrices with two and
three rows and four middle indices. Both retain nonzero entries, `(2, ⌈k/ε⌉)` grid regularity,
and the left lower bounds.

## References

* Z. Kelley, S. Lovett and R. Meka, "Explicit separations between randomized and
  deterministic Number-on-Forehead communication", ECCC TR23-124 (2023), arXiv:2308.12451,
  Lemma 4.8.
-/

@[expose] public section

namespace CSLibExtTest.TheoryOfComputation.GridRegularity

open scoped BigOperators
open Cslib.Complexity.GridRegularity
open Cslib.GridRegularityWanted

private lemma exceptional_pairs_bound {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (A : X → Z → NNReal) (B : Y → Z → NNReal) (k : ℕ) (ε : ℝ)
    (hk : 0 < k) (hk_even : Even k) (hε : 0 < ε) (hε' : ε < 1 / 20)
    (hA : ∃ x z, A x z ≠ 0) (hB : ∃ y z, B y z ≠ 0)
    (hA_reg : IsGridRegular A 2 (Nat.ceil ((k : ℝ) / ε)) ε)
    (hB_reg : IsGridRegular B 2 (Nat.ceil ((k : ℝ) / ε)) ε)
    (hA_lb : IsLeftLowerBounded A ε) (hB_lb : IsLeftLowerBounded B ε) :
    (∑ x, ∑ y, if 1 / 2 ≤ |normalizedProduct A B x y - 1| then (1 : ℝ) else 0) /
      (Fintype.card X * Fintype.card Y : ℝ) ≤ (40 * ε) ^ k := by
  have hnorm := grid_regular_product_uniform A B k ε hk hk_even hε hε' hA hB
    hA_reg hB_reg hA_lb hB_lb
  have hmoment_nonneg : 0 ≤ (∑ x, ∑ y, |normalizedProduct A B x y - 1| ^ k) /
      (Fintype.card X * Fintype.card Y : ℝ) := by positivity
  have hnorm_nonneg : 0 ≤ lpNorm (fun x y => normalizedProduct A B x y - 1) k :=
    Real.rpow_nonneg hmoment_nonneg _
  have hroot : lpNorm (fun x y => normalizedProduct A B x y - 1) k ^ k =
      (∑ x, ∑ y, |normalizedProduct A B x y - 1| ^ k) /
        (Fintype.card X * Fintype.card Y : ℝ) := by
    unfold lpNorm
    rw [Real.rpow_eq_pow]
    simpa only [one_div] using Real.rpow_inv_natCast_pow hmoment_nonneg hk.ne'
  have hmoment := pow_le_pow_left₀ hnorm_nonneg hnorm k
  rw [hroot] at hmoment
  have hpoint (x : X) (y : Y) :
      (if 1 / 2 ≤ |normalizedProduct A B x y - 1| then (1 : ℝ) else 0) ≤
        (2 : ℝ) ^ k * |normalizedProduct A B x y - 1| ^ k := by
    split_ifs with h
    · have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h k
      have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 2 ^ k)
      simpa only [← mul_pow, mul_one_div, div_self (by norm_num : (2 : ℝ) ≠ 0),
        one_pow] using hmul
    · positivity
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun y _ => hpoint x y))
  simp_rw [← Finset.mul_sum] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum
    (by positivity : (0 : ℝ) ≤ Fintype.card X * Fintype.card Y)
  rw [mul_div_assoc] at hdiv
  have hmul := mul_le_mul_of_nonneg_left hmoment (by positivity : (0 : ℝ) ≤ 2 ^ k)
  have hid : (2 : ℝ) ^ k * (20 * ε) ^ k = (40 * ε) ^ k := by
    rw [← mul_pow, ← mul_assoc]
    norm_num
  exact hdiv.trans (hid ▸ hmul)

/-- The order-two hypotheses bound the fraction of pairs with relative error at least `1/2`. -/
public theorem exceptional_pairs_order_two
    (A : Fin 2 → Fin 4 → NNReal) (B : Fin 3 → Fin 4 → NNReal)
    (hA : ∃ x z, A x z ≠ 0) (hB : ∃ y z, B y z ≠ 0)
    (hA_reg : IsGridRegular A 2 200 (1 / 100))
    (hB_reg : IsGridRegular B 2 200 (1 / 100))
    (hA_lb : IsLeftLowerBounded A (1 / 100)) (hB_lb : IsLeftLowerBounded B (1 / 100)) :
    (∑ x, ∑ y, if 1 / 2 ≤ |normalizedProduct A B x y - 1| then (1 : ℝ) else 0) / 6 ≤
      4 / 25 := by
  have hp : Nat.ceil ((2 : ℝ) / (1 / 100)) = 200 := by norm_num
  have h := exceptional_pairs_bound A B 2 (1 / 100) (by decide) ⟨1, rfl⟩
    (by norm_num) (by norm_num) hA hB (hp ▸ hA_reg) (hp ▸ hB_reg) hA_lb hB_lb
  norm_num only [Fintype.card_fin] at h
  norm_num at h ⊢
  exact h

/-- The order-four hypotheses give a smaller bound for the same relative-error threshold. -/
public theorem exceptional_pairs_order_four
    (A : Fin 2 → Fin 4 → NNReal) (B : Fin 3 → Fin 4 → NNReal)
    (hA : ∃ x z, A x z ≠ 0) (hB : ∃ y z, B y z ≠ 0)
    (hA_reg : IsGridRegular A 2 400 (1 / 100))
    (hB_reg : IsGridRegular B 2 400 (1 / 100))
    (hA_lb : IsLeftLowerBounded A (1 / 100)) (hB_lb : IsLeftLowerBounded B (1 / 100)) :
    (∑ x, ∑ y, if 1 / 2 ≤ |normalizedProduct A B x y - 1| then (1 : ℝ) else 0) / 6 ≤
      16 / 625 := by
  have hp : Nat.ceil ((4 : ℝ) / (1 / 100)) = 400 := by norm_num
  have h := exceptional_pairs_bound A B 4 (1 / 100) (by decide) ⟨2, rfl⟩
    (by norm_num) (by norm_num) hA hB (hp ▸ hA_reg) (hp ▸ hB_reg) hA_lb hB_lb
  norm_num only [Fintype.card_fin] at h
  norm_num at h ⊢
  exact h

end CSLibExtTest.TheoryOfComputation.GridRegularity
