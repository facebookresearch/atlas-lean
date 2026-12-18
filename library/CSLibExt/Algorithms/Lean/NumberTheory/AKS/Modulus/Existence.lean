/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Spec

import Mathlib.NumberTheory.Chebyshev

/-!
# Existence of a small AKS modulus

For $n \ge 2$, write $L = \operatorname{size}(n)$ for the number of binary digits of $n$, so
that $n < 2^L$ and $L \ge 2$. Some $r$ with $2 \le r \le L^5$ is an AKS modulus for $n$: that is,
$n^k \bmod r \ne 1$ for $1 \le k \le L^2$.

Suppose not, and put $B = L^5$. Every maximal prime power $p^e \le B$ is then not an AKS
modulus, so it divides $n^k - 1$ for some $k \le L^2$, and hence divides
$Q = \prod_{k=1}^{L^2} (n^k - 1)$. So $\operatorname{lcm}(1, \dots, B)$ divides $Q$, while
$Q < n^{L^2 (L^2 + 1) / 2} \le 2^{L^3 (L^2 + 1) / 2} < 2^B \le \operatorname{lcm}(1, \dots, B)$,
a contradiction.

The argument follows the proof of `exists_small_modulus_large_order` in
`CSLibExt/Algorithms/Lean/NumberTheory/AKSOrder.lean`, which states the bound with the real
logarithm; here every quantity is a natural number.

## References

* Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, "PRIMES is in P", *Annals of Mathematics*
  **160** (2004), 781–793, Lemma 4.3 (p. 785), with Lemma 3.1 (p. 784) for the lcm bound.
-/

public section

namespace Cslib.Algorithms.Lean.AKS.Modulus

open Cslib.Algorithms.Lean.AKS Finset

/-- **Twice a sum of consecutive numbers.** For every natural number `k`,
$2 \sum_{i < k} (i + 1) = k (k + 1)$. -/
theorem sum_range_succ_mul_two (k : ℕ) :
    (∑ i ∈ range k, (i + 1)) * 2 = k * (k + 1) := by
  rw [← Nat.add_zero (∑ i ∈ range k, (i + 1)), ← sum_range_succ' (fun i : ℕ => i),
    sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

/-- **Numbers from two have at least two binary digits.** If `2 ≤ n`, then
`2 ≤ Nat.size n`. -/
theorem two_le_size {n : ℕ} (hn : 2 ≤ n) : 2 ≤ Nat.size n := by
  by_contra h
  have h1 : 2 ^ Nat.size n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := Nat.lt_size_self n
  omega

/-- **Existence of a small AKS modulus.** For every natural number `n ≥ 2` there is an AKS
modulus `r` for `n` with $2 \le r \le L^5$, where $L = \operatorname{size}(n)$.

Source: Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, "PRIMES is in P", Lemma 4.3
(p. 785). -/
theorem exists_isGoodModulus {n : ℕ} (hn : 2 ≤ n) :
    ∃ r ∈ Icc 2 (Nat.size n ^ 5), IsGoodModulus n r := by
  set L := Nat.size n
  set K := L ^ 2
  set B := L ^ 5
  set Q := ∏ i ∈ range K, (n ^ (i + 1) - 1)
  have hL2 : 2 ≤ L := two_le_size hn
  have hB7 : 7 ≤ B := by
    have : 2 ^ 5 ≤ L ^ 5 := Nat.pow_le_pow_left hL2 5
    omega
  have hQ : 0 < Q := Finset.prod_pos fun i _ =>
    Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))
  by_contra! h
  -- Every maximal prime power `p ^ e ≤ B` divides one of the factors `n ^ k - 1` of `Q`.
  have hlcm : Nat.lcmUpto B ∣ Q := by
    apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero B) hQ.ne').mp
    intro p hp
    rw [Nat.factorization_lcmUpto _ hp, ← hp.pow_dvd_iff_le_factorization hQ.ne']
    rcases Nat.eq_zero_or_pos (p.log B) with h0 | hpos
    · rw [h0, pow_zero]
      exact one_dvd _
    set r := p ^ p.log B
    have hr2 : 2 ≤ r := le_trans hp.two_le (Nat.le_self_pow hpos.ne' p)
    have hrB : r ≤ B := Nat.pow_log_le_self p (by omega)
    have hng := h r (mem_Icc.mpr ⟨hr2, hrB⟩)
    simp only [IsGoodModulus, not_forall, not_not, mem_Icc] at hng
    obtain ⟨k, ⟨hk1, hkK⟩, hk⟩ := hng
    have hcong : 1 ≡ n ^ k [MOD r] := by
      rw [Nat.ModEq, hk, Nat.mod_eq_of_lt (by omega)]
    have hdvd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp hcong
    have hkK' : k ≤ K := hkK
    have hi : k - 1 ∈ range K := mem_range.mpr (by omega)
    exact (by simpa only [Nat.sub_add_cancel hk1] using hdvd :
      r ∣ n ^ (k - 1 + 1) - 1).trans (dvd_prod_of_mem _ hi)
  -- On the other hand `Q < 2 ^ B`.
  set E := ∑ i ∈ range K, (i + 1)
  have hQE : Q ≤ n ^ E := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun _ _ => Nat.sub_le ..
  have hE2 : E * 2 = K * (K + 1) := sum_range_succ_mul_two K
  have hLE : L * E < B := by
    have h3 : L ^ 3 < L ^ 5 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    have : L * E * 2 = L ^ 5 + L ^ 3 := by
      rw [mul_assoc, hE2]
      ring
    omega
  have hnE : n ^ E ≤ 2 ^ (L * E) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_size_self n).le E
  have h2 : 2 ^ (L * E) < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) hLE
  have := (Chebyshev.two_pow_le_lcmUpto hB7).trans (Nat.le_of_dvd hQ hlcm)
  omega

end Cslib.Algorithms.Lean.AKS.Modulus
