/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Spec
public import Mathlib.GroupTheory.OrderOfElement

import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Modulus.Existence
import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Modulus.Search
import Mathlib.Data.ZMod.Basic

/-!
# The AKS modulus

The search of `aksR` succeeds: for `n ≥ 2` it returns an AKS modulus `r` with
`2 ≤ r ≤ size n ^ 5 + 3`, and a coprime AKS modulus has multiplicative order of `n` above
`size n ^ 2`.

The existence of a small AKS modulus is `Modulus.exists_isGoodModulus` (Lemma 4.3 of the paper,
in `AKS/Modulus/Existence.lean`); the search is analysed in `AKS/Modulus/Search.lean`.

## References

* Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, "PRIMES is in P", *Annals of Mathematics*
  **160** (2004), 781–793, Lemma 4.3 (p. 785).
-/

public section

namespace Cslib.Algorithms.Lean.AKS

open Finset

/- **The AKS modulus is at least two.** For every natural number `n`, `2 ≤ aksR n`. -/
theorem two_le_aksR (n : ℕ) : 2 ≤ aksR n :=
  Modulus.le_aksRAux n _ 2

private theorem aksR_spec {n : ℕ} (hn : 2 ≤ n) :
    IsGoodModulus n (aksR n) ∧ aksR n ≤ Nat.size n ^ 5 := by
  obtain ⟨s, hs, hg⟩ := Modulus.exists_isGoodModulus hn
  rw [mem_Icc] at hs
  have h := Modulus.aksRAux_spec n (Nat.size n ^ 5 + 2) 2 s hs.1 (by omega) hg
  exact ⟨h.1, h.2.trans hs.2⟩

/-- **The AKS modulus is small.** Let $n \ge 2$ be a natural number with $s$ binary digits. Then the
least $r \ge 2$ such that $n^k \bmod r \ne 1$ for every $k$ with $1 \le k \le s^2$ is at most
$s^5 + 3$, so the search of the AKS test finds it.

Source: derived here, adapting Lemma 4.3 of [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P*
(p. 785)][agrawal2004primes], whose bound is $\max\{3, \lceil \log_2^5 n \rceil\}$. -/
theorem aksR_le {n : ℕ} (hn : 2 ≤ n) : aksR n ≤ Nat.size n ^ 5 + 3 :=
  (aksR_spec hn).2.trans (Nat.le_add_right _ _)

/-- **The AKS modulus search succeeds.** Let $n \ge 2$ be a natural number with $s$ binary digits,
and let $r$ be the AKS modulus of $n$, found by searching $2, 3, \dots, s^5 + 3$. Then
$n^k \bmod r \ne 1$ for every $k$ with $1 \le k \le s^2$.

Source: derived here, adapting Lemma 4.3 of [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P*
(p. 785)][agrawal2004primes]. -/
theorem isGoodModulus_aksR {n : ℕ} (hn : 2 ≤ n) : IsGoodModulus n (aksR n) :=
  (aksR_spec hn).1

/-- **Large order from a coprime AKS modulus.** Let $n$ be a natural number with $s$ binary digits,
and let $r \ge 2$ be coprime to $n$ with $n^k \bmod r \ne 1$ for every $k$ with $1 \le k \le s^2$.
Then the multiplicative order of $n$ modulo $r$ exceeds $s^2$.

Source: derived here, for step 2 of the algorithm of [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is
in P* (p. 784)][agrawal2004primes]. -/
theorem size_sq_lt_orderOf {n r : ℕ} (hr : 2 ≤ r) (hcop : n.Coprime r)
    (hg : IsGoodModulus n r) : Nat.size n ^ 2 < orderOf (n : ZMod r) := by
  have : NeZero r := ⟨by omega⟩
  have hpos : 0 < orderOf (n : ZMod r) := by
    rw [← ZMod.coe_unitOfCoprime n hcop, orderOf_units]
    exact orderOf_pos _
  by_contra! hle
  have h1 : ((n ^ orderOf (n : ZMod r) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
    rw [Nat.cast_pow, Nat.cast_one, pow_orderOf_eq_one]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < r)] at h1
  exact hg _ (mem_Icc.mpr ⟨hpos, hle⟩) h1

end Cslib.Algorithms.Lean.AKS
