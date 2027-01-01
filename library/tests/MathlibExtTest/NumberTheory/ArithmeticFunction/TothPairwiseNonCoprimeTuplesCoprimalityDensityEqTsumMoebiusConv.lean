/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityDensityEqTsumMoebiusConv

open Finset MetaMathlibExt

namespace MathlibExtTest.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityDensityEqTsumMoebiusConv

-- The graph series also converges for the empty tuple, with its single term equal to one.
example : HasSum (fun n : Fin 0 → ℕ =>
      (∑ d ∈ Fintype.piFinset (fun i => Nat.divisors (n i + 1)),
          (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) *
            (coprimalityIndicator ∅ (fun i => (n i + 1) / d i) : ℝ)) /
        ∏ i, ((n i : ℝ) + 1)) 1 := by
  simpa only [coprimalityDensity_empty] using
    hasSum_moebius_conv_coprimalityIndicator (k := 0) ∅ (by simp)

-- Single edge on two vertices: the Möbius-convolution series sums to `∏_p (1 - 1/p²)`.
example : (∑' n : Fin 2 → ℕ,
      (∑ d ∈ Fintype.piFinset (fun i => Nat.divisors (n i + 1)),
          (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) *
            (coprimalityIndicator ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2))
              (fun i => (n i + 1) / d i) : ℝ)) /
        ∏ i, ((n i : ℝ) + 1)) =
    ∏' p : Nat.Primes, (1 - 1 / ((p : ℕ) : ℝ) ^ 2) := by
  rw [← coprimalityDensity_eq_tsum_moebius_conv le_rfl _ (by decide)]
  unfold coprimalityDensity
  refine tprod_congr fun p => ?_
  have hset : ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)).powerset =
      {∅, {((0 : Fin 2), (1 : Fin 2))}} := by decide
  have c0 : (univ.filter fun i : Fin 2 =>
      ∃ e ∈ (∅ : Finset (Fin 2 × Fin 2)), e.1 = i ∨ e.2 = i).card = 0 := by decide
  have c1 : (univ.filter fun i : Fin 2 =>
      ∃ e ∈ ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)),
        e.1 = i ∨ e.2 = i).card = 2 := by decide
  rw [hset, sum_insert (by decide), sum_singleton, c0, c1]
  simp [sub_eq_add_neg, neg_div]

-- Path `0 - 1 - 2` on three vertices: the series sums to `∏_p (1 - 2/p² + 1/p³)`.
example : (∑' n : Fin 3 → ℕ,
      (∑ d ∈ Fintype.piFinset (fun i => Nat.divisors (n i + 1)),
          (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) *
            (coprimalityIndicator ({((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} :
              Finset (Fin 3 × Fin 3)) (fun i => (n i + 1) / d i) : ℝ)) /
        ∏ i, ((n i : ℝ) + 1)) =
    ∏' p : Nat.Primes,
      (1 - 2 / ((p : ℕ) : ℝ) ^ 2 + 1 / ((p : ℕ) : ℝ) ^ 3) := by
  rw [← coprimalityDensity_eq_tsum_moebius_conv (by decide) _ (by decide)]
  unfold coprimalityDensity
  refine tprod_congr fun p => ?_
  have hset : ({((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} :
      Finset (Fin 3 × Fin 3)).powerset =
      {∅, {((0 : Fin 3), (1 : Fin 3))}, {((1 : Fin 3), (2 : Fin 3))},
        {((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))}} := by decide
  have c0 : (univ.filter fun i : Fin 3 =>
      ∃ e ∈ (∅ : Finset (Fin 3 × Fin 3)), e.1 = i ∨ e.2 = i).card = 0 := by decide
  have c1 : (univ.filter fun i : Fin 3 =>
      ∃ e ∈ ({((0 : Fin 3), (1 : Fin 3))} : Finset (Fin 3 × Fin 3)),
        e.1 = i ∨ e.2 = i).card = 2 := by decide
  have c2 : (univ.filter fun i : Fin 3 =>
      ∃ e ∈ ({((1 : Fin 3), (2 : Fin 3))} : Finset (Fin 3 × Fin 3)),
        e.1 = i ∨ e.2 = i).card = 2 := by decide
  have c3 : (univ.filter fun i : Fin 3 =>
      ∃ e ∈ ({((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} :
        Finset (Fin 3 × Fin 3)), e.1 = i ∨ e.2 = i).card = 3 := by decide
  have k1 : ({((0 : Fin 3), (1 : Fin 3))} : Finset (Fin 3 × Fin 3)).card = 1 := by decide
  have k2 : ({((1 : Fin 3), (2 : Fin 3))} : Finset (Fin 3 × Fin 3)).card = 1 := by decide
  have k3 : ({((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} :
      Finset (Fin 3 × Fin 3)).card = 2 := by decide
  rw [hset, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton, c0, c1, c2, c3, k1, k2, k3, card_empty]
  ring

open CoprimalityDensityMoebiusConv in
-- With no edges, only the empty edge set contributes, and the indicator is `1`.
example (D : Fin 2 → Prop) [DecidablePred D] :
    (∑ F ∈ (∅ : Finset (Fin 2 × Fin 2)).powerset, (-1 : ℤ) ^ F.card *
      ∏ i, (if i ∈ univ.filter (fun i => ∃ e ∈ F, e.1 = i ∨ e.2 = i)
        then (if D i then 1 else 0) else 1)) = 1 := by
  rw [← ite_forall_edges_eq_sum_powerset]
  simp

open CoprimalityDensityMoebiusConv in
-- The factorizations of `2 ^ 2` into two factors match the exponent pairs summing to `2`.
example : (Nat.finMulAntidiag 2 (2 ^ 2)).card = (Finset.Nat.antidiagonalTuple 2 2).card := by
  simpa using sum_finMulAntidiag_prime_pow_eq_sum_antidiagonalTuple Nat.prime_two 2
    (fun _ => (1 : ℕ))

open CoprimalityDensityMoebiusConv in
-- The factorization `2 · 3` of `6`, split along the coprime factors `2` and `3`.
example : ∏ i, Nat.gcd (![2, 3] i) 2 = 2 ∧ ∏ i, Nat.gcd (![2, 3] i) 3 = 3 :=
  prod_gcd_eq_of_mem_finMulAntidiag_mul (M := 2) (N := 3) (by decide)
    (Nat.mem_finMulAntidiag.2 ⟨by simp [Fin.prod_univ_two], by norm_num⟩)

open CoprimalityDensityMoebiusConv in
-- Counting factorizations is multiplicative over coprime moduli.
example : (Nat.finMulAntidiag 2 (2 * 3)).card =
    (Nat.finMulAntidiag 2 2).card * (Nat.finMulAntidiag 2 3).card := by
  simpa using sum_finMulAntidiag_mul_of_coprime (k := 2) (fun _ => (1 : ℕ))
    (fun _ _ _ => (mul_one 1).symm) (M := 2) (N := 3) (by decide)

open CoprimalityDensityMoebiusConv in
-- `(1, 2)` is the shift of the factorization `(2, 3)` of `6`.
example : (![1, 2] : Fin 2 → ℕ) ∈ (Nat.finMulAntidiag 2 6).image (fun m i => m i - 1) :=
  mem_image_finMulAntidiag_sub_one_iff.2 (by simp [Fin.prod_univ_two])

open CoprimalityDensityMoebiusConv in
-- Shifting back and forth does not change a sum over the factorizations of `6`.
example (φ : (Fin 2 → ℕ) → ℤ) :
    ∑ n ∈ (Nat.finMulAntidiag 2 6).image (fun m i => m i - 1), φ (fun i => n i + 1) =
      ∑ m ∈ Nat.finMulAntidiag 2 6, φ m :=
  sum_image_finMulAntidiag_sub_one φ

end MathlibExtTest.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityDensityEqTsumMoebiusConv
