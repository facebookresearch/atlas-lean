/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AscendingNaplesRecurrence
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Generating functions for ascending Naples parking functions

Let $I_{n,k}$ be the number of weakly increasing $k$-Naples parking functions of length $n$ and
$U_{n,k}$ the number of those whose first entry is $1$. The recurrences
`ascendingNaplesCount_recurrence_of_one_le` express $I_{n,k}$ and $U_{n,k}$ through the counts for
$k - 1$ and a convolution with $U_{\cdot,k}$, for every length $n$. Read coefficient by
coefficient, they are the identities between the formal power series
$I_k(x) = \sum_{n \ge 0} I_{n,k} x^n$ and $U_k(x) = \sum_{n \ge 0} U_{n,k} x^n$ stated in
`ascendingNaples_generatingFunction`. In degrees $n < k$ the convolution term of the recurrence is
$U_{0,k} = 0$ times a count, matching the vanishing coefficients of $x^k I_{k-1}(x) U_k(x)$.

## Main results

* `ascendingNaples_generatingFunction`: the generating-function identities for $I_k$ and $U_k$.
-/

namespace MetaMathlibExt

namespace AscendingNaples

/-- A recurrence of the shape of `ascendingNaplesCount_recurrence_of_one_le`, holding for every
length, is an identity between the generating functions, given `u 0 = 0`. -/
private theorem mk_eq_of_recurrence {k : ℕ} {f g u : ℕ → ℕ} (hu : u 0 = 0)
    (h : ∀ n, f n = g n + catalan k * ∑ i ∈ Finset.range (n - k + 1), g i * u (n - k - i)) :
    PowerSeries.mk f = PowerSeries.mk g + (catalan k : PowerSeries ℕ) * PowerSeries.X ^ k *
      PowerSeries.mk g * PowerSeries.mk u := by
  ext n
  rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, mul_assoc, mul_assoc,
    PowerSeries.coeff_natCast_mul, Nat.cast_id, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, h n]
  simp only [PowerSeries.coeff_mk]
  split_ifs with hkn
  · rfl
  · rw [show n - k = 0 by omega]
    simp [hu]

end AscendingNaples

open AscendingNaples

/-- **Generating functions for ascending $k$-Naples parking functions.** Let $I_{n,k}$ be the
number of weakly increasing $k$-Naples parking functions of length $n$, let $U_{n,k}$ be the
number of those whose first entry is $1$, and let $C_k$ be the $k$-th Catalan number. Write
$I_k(x) = \sum_{n \ge 0} I_{n,k} x^n$ and $U_k(x) = \sum_{n \ge 0} U_{n,k} x^n$, formal power
series with natural number coefficients. For every natural number $k \ge 1$,
$$I_k(x) = I_{k-1}(x) + C_k x^k I_{k-1}(x) U_k(x)$$
and
$$U_k(x) = U_{k-1}(x) + C_k x^k U_{k-1}(x) U_k(x).$$

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Theorem 6. -/
public theorem ascendingNaples_generatingFunction {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.mk (fun n => ascendingNaplesCount n k) =
        PowerSeries.mk (fun n => ascendingNaplesCount n (k - 1)) +
          (catalan k : PowerSeries ℕ) * PowerSeries.X ^ k *
            PowerSeries.mk (fun n => ascendingNaplesCount n (k - 1)) *
            PowerSeries.mk (fun n => ascendingNaplesOneCount n k) ∧
      PowerSeries.mk (fun n => ascendingNaplesOneCount n k) =
        PowerSeries.mk (fun n => ascendingNaplesOneCount n (k - 1)) +
          (catalan k : PowerSeries ℕ) * PowerSeries.X ^ k *
            PowerSeries.mk (fun n => ascendingNaplesOneCount n (k - 1)) *
            PowerSeries.mk (fun n => ascendingNaplesOneCount n k) := by
  have hu : ascendingNaplesOneCount 0 k = 0 := by
    simp [ascendingNaplesOneCount]
  exact ⟨mk_eq_of_recurrence hu fun _ => (ascendingNaplesCount_recurrence_of_one_le hk).1,
    mk_eq_of_recurrence hu fun _ => (ascendingNaplesCount_recurrence_of_one_le hk).2⟩

end MetaMathlibExt
