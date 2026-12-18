/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OddPartFactorialTwoAdic
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring

/-! # Two-adic divisibility of powers of shifted odd products -/

namespace MetaMathlibExt

private theorem dvd_pow_two_difference {x y : ℤ} (hx : Odd x) (hy : Odd y) {t : ℕ}
    (h : (2 : ℤ) ^ t ∣ x - y) (j : ℕ) : 2 ^ (t + j) ∣ x ^ (2 ^ j) - y ^ (2 ^ j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have he := (hx.pow (n := 2 ^ j)).add_odd (hy.pow (n := 2 ^ j))
    rw [Nat.add_succ, pow_succ (2 : ℤ), pow_succ (2 : ℕ), pow_mul, pow_mul,
      sq_sub_sq, mul_comm (x ^ 2 ^ j + y ^ 2 ^ j)]
    exact mul_dvd_mul ih (even_iff_two_dvd.mp he)

private theorem shifted_product_odd (A : ℤ) {e : ℕ} (he : 0 < e) :
    Odd (∏ i ∈ oddBelowTwoPow e, (A * (2 : ℤ) ^ e + (i : ℤ))) := by
  have he₂ : (2 : ℤ) ∣ A * (2 : ℤ) ^ e :=
    dvd_mul_of_dvd_right (dvd_pow_self _ he.ne') _
  have odd_product (s : Finset ℕ) (hs : s ⊆ oddBelowTwoPow e) :
      Odd (∏ i ∈ s, (A * (2 : ℤ) ^ e + i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have hi' : Odd i := ((mem_oddSet e i).mp (hs (Finset.mem_insert_self ..))).2.2
      have hx : Odd (i : ℤ) := by exact_mod_cast hi'
      exact ((even_iff_two_dvd.mpr he₂).add_odd hx).mul (ih (Finset.Subset.trans (Finset.subset_insert ..) hs))
  exact odd_product _ (Finset.Subset.refl _)

/--
**Powers of shifted products over the odd numbers below $2^e$.** For all integers $A$ and $B$ and
all natural numbers $j$ and $e$ with $e \ge 2$, let $S_e$ be the set of odd integers $i$ with
$1 \le i < 2^e$. Then
$$
\prod_{i \in S_e} (A \cdot 2^e + i)^{2^j} \equiv \prod_{i \in S_e} (B \cdot 2^e + i)^{2^j}
\pmod{2^{3e-1+j}}.
$$

Source: Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
Sequences 29 (2026), Article 26.3.1, Corollary 17.
-/
public theorem oddSet_product_power_shift_congr
    (A B : ℤ) (j e : ℕ) (he : 2 ≤ e) :
    (2 : ℤ) ^ (3 * e - 1 + j) ∣
      (∏ i ∈ oddBelowTwoPow e, (A * (2 : ℤ) ^ e + (i : ℤ)) ^ (2 ^ j)) -
        ∏ i ∈ oddBelowTwoPow e, (B * (2 : ℤ) ^ e + (i : ℤ)) ^ (2 ^ j) := by
  rw [Finset.prod_pow, Finset.prod_pow]
  apply dvd_pow_two_difference (shifted_product_odd A (by omega)) (shifted_product_odd B (by omega))
  have h := dvd_sub (oddSet_product_linear_shift_congr A e he) (oddSet_product_linear_shift_congr B e he)
  simpa only [sub_sub_sub_cancel_right] using h

end MetaMathlibExt
