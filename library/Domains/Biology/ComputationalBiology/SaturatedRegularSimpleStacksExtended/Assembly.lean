/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Identity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The coefficients of the extended stack series

Let `z` mark vertices and `y` mark arcs, let `N` be the series of stacks without visible vertices
and `S` the series of saturated stacks. For $n \ge 6$ the coefficients of $z^n$ in `stackE N S`
count the saturated extended 2-regular simple stacks on `n` vertices. If $N = 1 + AN$,
$S = N + sN^2$ and $A = yz^2(S-1)$, then the series $E$ of `stackE N S` makes $y z^4 E$ a polynomial
in $y$, $z$, $A$ and $N$ with eighteen terms. Lagrange inversion turns each term into a sum over `t`
of Lagrange summands, and the weights `weight_one`, ..., `weight_four` collect them into the formula
of Guo, Jin, Sun and Weng.

## Main results

* `coeff_stackE_eq_extendedFormula`: $[z^n y^k]E = $ `extendedFormula n k` for $n \ge 4$ and
  $k \ge 3$.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open PowerSeries Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-- **The extended stack series.** With `N` the series of saturated stacks without visible
vertices and `S` the series of saturated stacks (in `z` for vertices and `y` for arcs),
`stackE N S` is the sum over the primary component types of Guo, Jin, Sun and Weng:
$2A_1 + 2A_2 + 2A_3 + A_4 + A_5 + A_6$ with
$A_1 = y^2z^3\,sN\,S(S-1)$, $A_2 = y^2z^3(S-1)(1+z)N$, $A_3 = y^3z^5(S-1)SN((1+z)N-1)$,
$A_4 = yz^2N$, $A_5 = y^3z^4(S-1)^2S$ and $A_6 = y^4z^6(S-1)^2S^3$. Its coefficients count the
saturated extended stacks on `n` vertices for $n \ge 6$; the summand $yz^2$ of $A_4$ is an arc over
an empty interior, which is no stack.

Source: derived here. -/
noncomputable def stackE (N S : (ℚ⟦X⟧)⟦X⟧) : (ℚ⟦X⟧)⟦X⟧ :=
  2 * (X ^ 2 * C (zz ^ 3) * (C sz * N) * S * (S - 1)) +
    2 * (X ^ 2 * C (zz ^ 3) * (S - 1) * (C (1 + zz) * N)) +
    2 * (X ^ 3 * C (zz ^ 5) * (S - 1) * S * N * (C (1 + zz) * N - 1)) +
    X * C (zz ^ 2) * N +
    X ^ 3 * C (zz ^ 4) * (S - 1) ^ 2 * S +
    X ^ 4 * C (zz ^ 6) * (S - 1) ^ 2 * S ^ 3

/-- **One monomial $c\,z^e y^a A^m N^r$.**

Source: derived here. -/
noncomputable def mono (c : ℚ) (e a m r : ℕ) (A N : (ℚ⟦X⟧)⟦X⟧) : (ℚ⟦X⟧)⟦X⟧ :=
  C (C c * zz ^ e) * X ^ a * (A ^ m * N ^ r)

/-- The polynomial form of $y z^4 E$ in $y$, $z$, $A$ and $N$. -/
private noncomputable def polyG (A N : (ℚ⟦X⟧)⟦X⟧) : (ℚ⟦X⟧)⟦X⟧ :=
  mono 1 0 0 5 0 A N + mono 3 2 1 4 0 A N + mono 3 4 2 3 0 A N + mono 1 2 1 3 0 A N +
    mono 2 6 2 2 2 A N + mono 2 5 2 2 2 A N + mono (-2) 5 2 2 1 A N + mono 2 5 1 2 1 A N +
    mono 2 4 1 2 1 A N + mono 1 6 3 2 0 A N + mono 1 4 2 2 0 A N + mono 2 8 3 1 2 A N +
    mono 2 7 3 1 2 A N + mono (-2) 7 3 1 1 A N + mono 2 7 2 1 1 A N + mono 4 6 2 1 1 A N +
    mono 2 5 2 1 1 A N + mono 1 6 2 0 1 A N

/-- **$yz^4E$ as a polynomial in $A$ and $N$.** -/
private theorem X_mul_stackE_eq {N S A : (ℚ⟦X⟧)⟦X⟧} (hAS : A = X * C (zz ^ 2) * (S - 1)) :
    X * (C (zz ^ 4) * stackE N S) = polyG A N := by
  rw [polyG, stackE, hAS]
  simp only [mono, map_mul, map_pow, map_add, map_one, sz, map_ofNat, map_neg]
  ring

/-- Extraction of the coefficient of one monomial. -/
private theorem coeff_mono {c : ℚ} {e a m r n' K' : ℕ} (he : e ≤ n') (ha : a ≤ K')
    (A N : (ℚ⟦X⟧)⟦X⟧) :
    coeff n' (coeff K' (mono c e a m r A N)) =
      c * coeff (n' - e) (coeff (K' - a) (A ^ m * N ^ r)) := by
  rw [mono, mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left ha, mul_comm (C c),
    mul_assoc, coeff_X_pow_mul', ite_eq_left he, coeff_C_mul]

/-- The vertex binomial of a monomial as an `intChoose`. -/
private theorem third_eq {n k e a t i : ℕ} (hi : (i : ℤ) = 4 - e + 2 * a) (he : e ≤ n + 4)
    (ha : a ≤ k + 1) :
    (if 2 * (k + 1 - a) + t ≤ n + 4 - e then
        (t.choose (n + 4 - e - (2 * (k + 1 - a) + t)) : ℚ) else 0) =
      (intChoose t ((n : ℤ) - 2 * k - 2 - t + i) : ℚ) := by
  rw [intChoose]
  by_cases h : 2 * (k + 1 - a) + t ≤ n + 4 - e
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    congr 2
    omega
  · rw [ite_eq_right h, ite_eq_right (by omega), Nat.cast_zero]

variable {N A : (ℚ⟦X⟧)⟦X⟧}

/-- **One monomial as a sum of Lagrange summands.** -/
private theorem coeff_mono_eq_sum (hN : N = 1 + A * N)
    (hA : A = X * C (zz ^ 2) * (A * N + C sz * N ^ 2)) {n k : ℕ} (hn : 4 ≤ n) (hk : 3 ≤ k)
    (c : ℚ) {e a m r i : ℕ} (hi : (i : ℤ) = 4 - e + 2 * a) (he : e ≤ 8) (ha : a ≤ 3) :
    coeff (n + 4) (coeff (k + 1) (mono c e a m r A N)) =
      ∑ t ∈ Finset.range (k + 3), c / ((k + 1 - a : ℕ) : ℚ) * termCoeff (k + 1 - a) m r t *
        (intChoose t ((n : ℤ) - 2 * k - 2 - t + i) : ℚ) := by
  rw [coeff_mono (by omega) (by omega), coeff_coeff_pow_mul_pow hN hA (by omega)]
  rw [Finset.mul_sum, Finset.mul_sum]
  have hsub : Finset.range (k + 1 - a + 1) ⊆ Finset.range (k + 3) :=
    Finset.range_subset_range.mpr (by omega)
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [third_eq hi (by omega) (by omega)]
    ring
  · intro t _ ht
    rw [Finset.mem_range] at ht
    rw [termCoeff, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- A Lagrange summand vanishes for $t > K$. -/
private theorem termCoeff_eq_zero_of_lt {K m r t : ℕ} (h : K < t) : termCoeff K m r t = 0 := by
  rw [termCoeff, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]

/-- A Lagrange summand vanishes at `t = 0`. -/
private theorem termCoeff_zero (K m r : ℕ) : termCoeff K m r 0 = 0 := by
  rw [termCoeff]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  · simp [show ¬ m ≤ 0 by omega]

/-- **The coefficients of the extended stack series.** If $N = 1 + AN$, $S = N + sN^2$ and
$A = y z^2 (S - 1)$, then for $n \ge 4$ and $k \ge 3$ the coefficient $[z^n y^k]$ of
`stackE N S` is `extendedFormula n k`.

Source: derived here; `extendedFormula` is the formula of Q. Guo, Y. Jin, L. H. Sun and M. Weng, *A
semi-bijective algorithm for saturated extended 2-regular simple stacks*, arXiv:2112.13087 (2021),
Theorem 1, equation (1.3). -/
theorem coeff_stackE_eq_extendedFormula {S : (ℚ⟦X⟧)⟦X⟧} (hN : N = 1 + A * N)
    (hS : S = N + C sz * N ^ 2) (hAS : A = X * C (zz ^ 2) * (S - 1)) {n k : ℕ} (hn : 4 ≤ n)
    (hk : 3 ≤ k) :
    coeff n (coeff k (stackE N S)) = extendedFormula n k := by
  have hA : A = X * C (zz ^ 2) * (A * N + C sz * N ^ 2) := by
    have h1 : S - 1 = A * N + C sz * N ^ 2 := by
      rw [hS]
      linear_combination hN
    rw [← h1]
    exact hAS
  have hshift : coeff n (coeff k (stackE N S)) =
      coeff (n + 4) (coeff (k + 1) (X * (C (zz ^ 4) * stackE N S))) := by
    rw [coeff_succ_X_mul, coeff_C_mul, coeff_X_pow_mul]
  rw [hshift, X_mul_stackE_eq hAS, polyG]
  simp only [map_add]
  rw [coeff_mono_eq_sum hN hA hn hk 1 (i := 4) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk 3 (i := 4) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk 3 (i := 4) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk 1 (i := 4) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk 2 (i := 2) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk 2 (i := 3) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk (-2) (i := 3) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk 2 (i := 1) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk 2 (i := 2) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk 1 (i := 4) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk 1 (i := 4) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk 2 (i := 2) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk 2 (i := 3) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk (-2) (i := 3) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk 2 (i := 1) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk 4 (i := 2) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk 2 (i := 3) (by norm_num) (by norm_num) (by norm_num),
    coeff_mono_eq_sum hN hA hn hk 1 (i := 2) (by norm_num) (by norm_num) (by norm_num)]
  simp only [← Finset.sum_add_distrib]
  -- the formula as a sum over `range (k + 3)`
  have hF : extendedFormula n k = ∑ t ∈ Finset.range (k + 3),
      if 1 ≤ t ∧ t ≤ k + 1 then
        (((k + 1).choose t * (2 * t + k).choose (t - 1) : ℕ) : ℚ) *
          ((intChoose t ((n : ℤ) - 2 * k - 2 - t + 1) : ℚ) * extendedP1 k t +
            (intChoose t ((n : ℤ) - 2 * k - 2 - t + 2) : ℚ) * extendedP2 k t +
            (intChoose t ((n : ℤ) - 2 * k - 2 - t + 3) : ℚ) * extendedP3 k t +
            (intChoose t ((n : ℤ) - 2 * k - 2 - t + 4) : ℚ) * extendedP4 k t)
      else 0 := by
    rw [extendedFormula, ← Finset.sum_filter]
    congr 1
    ext t
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  rw [hF]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  by_cases htr : 1 ≤ t ∧ t ≤ k + 1
  · rw [ite_eq_left htr]
    have w1 := weight_one hk htr.1 htr.2
    have w2 := weight_two hk htr.1 htr.2
    have w3 := weight_three hk htr.1 htr.2
    have w4 := weight_four hk htr.1 htr.2
    push_cast at w1 w2 w3 w4 ⊢
    linear_combination
      (intChoose t ((n : ℤ) - 2 * k - 2 - t + 1) : ℚ) * w1 +
        (intChoose t ((n : ℤ) - 2 * k - 2 - t + 2) : ℚ) * w2 +
        (intChoose t ((n : ℤ) - 2 * k - 2 - t + 3) : ℚ) * w3 +
        (intChoose t ((n : ℤ) - 2 * k - 2 - t + 4) : ℚ) * w4
  · rw [ite_eq_right htr]
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      simp only [termCoeff_zero]
      ring
    · have hkt : t = k + 2 := by omega
      subst hkt
      simp (disch := omega) only [termCoeff_eq_zero_of_lt]
      ring

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
