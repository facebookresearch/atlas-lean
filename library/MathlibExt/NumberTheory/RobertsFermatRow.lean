/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.BitIndices
public import Mathlib.NumberTheory.Fermat
public import Mathlib.Data.Nat.Choose.Lucas

/-!
# The Fermat-number product for a binary Pascal row

## References

* A. Granville, *Binomial coefficients modulo prime powers*, §1, p. 4, (10).
-/

namespace Nat
open Finset

private def row (n x : ℕ) := ∑ k ∈ range (n+1), x^k * (n.choose k % 2)

private lemma sum_pairs (f : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ range (2*n), f k = ∑ k ∈ range n, (f (2*k) + f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ _ (2*n+1), sum_range_succ _ (2*n), ih,
      sum_range_succ]; omega

private lemma low_digit (n k r s : ℕ) (hr : r < 2) (hs : s < 2) :
    (2*n+r).choose (2*k+s) % 2 = r.choose s * (n.choose k % 2) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 2*n+r) (k := 2*k+s)
  change _ % 2 = _ % 2 at h
  rw [show (2*n+r)%2=r by omega, show (2*k+s)%2=s by omega,
    show (2*n+r)/2=n by omega, show (2*k+s)/2=k by omega] at h
  interval_cases r <;> interval_cases s <;> simpa using h

private lemma row_step (n r x : ℕ) (hr : r < 2) : row (2*n+r) x = (1 + r*x) * row n (x^2) := by
  unfold row
  let f (k : ℕ) := x^k * ((2*n+r).choose k % 2)
  have hpad : ∑ k ∈ range (2*n+r+1), f k = ∑ k ∈ range (2*(n+1)), f k := by
    apply sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    simp [f, Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hk; omega : 2*n+r < k)]
  rw [show (fun k => x^k * ((2*n+r).choose k % 2)) = f from rfl, hpad, sum_pairs, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change x^(2*k) * ((2*n+r).choose (2*k+0)%2) + x^(2*k+1) * ((2*n+r).choose (2*k+1)%2) = _
  rw [low_digit _ _ _ _ hr (by decide), low_digit _ _ _ _ hr (by decide), pow_succ, pow_mul]
  simp [Nat.choose_one_right]; ring

private lemma row_prod (n : ℕ) :
    ∀ x : ℕ, row n x = (n.bitIndices.map (fun i => x^(2^i)+1)).prod := by
  induction n using Nat.binaryRec with
  | zero => simp [row]
  | bit b n ih =>
    intro x
    have step : (fun i : ℕ => (x^2)^(2^i)+1) = fun i => x^(2^(i+1))+1 := by
      funext i; rw [← pow_mul, pow_succ']
    cases b
    · rw [Nat.bit_false, bitIndices_two_mul, List.map_map]
      simpa [Function.comp_def, step, ih] using (row_step n 0 x (by decide))
    · rw [Nat.bit_true, row_step _ _ _ (by decide), ih, bitIndices_two_mul_add_one, List.map_cons,
        List.prod_cons, List.map_map, step]
      simp [Function.comp_def, add_comm]

/-- **Roberts's Fermat-number product.** Encode row $n$ of Pascal's triangle modulo two as
an integer whose bit $k$ is the parity of $\binom nk$, for $0\le k\le n$. This integer equals
the product of the Fermat numbers $2^{2^i}+1$ at the set-bit positions $i$ of $n$.

Source: A. Granville, [*Binomial coefficients modulo prime powers*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/granville-ocr.pdf), §1, p. 4, equation (10), attributed there to L. Roberts. -/
public theorem sum_choose_parity_bits_eq_prod_fermatNumber (n : ℕ) :
    ∑ k ∈ range (n+1), 2^k * (n.choose k % 2) = (n.bitIndices.map fermatNumber).prod :=
  row_prod n 2

end Nat
