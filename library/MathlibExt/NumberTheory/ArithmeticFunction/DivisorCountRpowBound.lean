/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Antidiag.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The divisor bound $d(n) \ll_\eta n^\eta$

For every $\eta > 0$ the number $d(n)$ of positive divisors of $n$ is at most $C_\eta n^\eta$.
The proof is the standard one through multiplicativity: writing $n = \prod p^{a_p}$, one has
$d(n) / n^\eta = \prod_p (a_p + 1) / p^{a_p \eta}$. A factor with $p^\eta \ge 2$ is at most $1$,
since $a + 1 \le 2^a$; a factor with $p^\eta < 2$ is at most
$(a + 1) / 2^{a \eta} \le \max(1, 1 / (\eta \log 2))$, by $e^x \ge 1 + x$. Only the primes
$p < 2^{1/\eta}$ have $p^\eta < 2$.

A $k$-tuple of natural numbers with product $n \ne 0$ is determined by its first $k - 1$ entries,
each of which divides $n$. So there are at most $d(n)^{k-1}$ such tuples, and hence at most
$C_{k,\eta} n^\eta$ of them. This $k$-fold form bounds the coefficients of the $k$-th power of
a Dirichlet polynomial with bounded coefficients, as in the treatment of the sum $S_2$ in
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§6, proof of Proposition 6.1)][guth2024largevalues].

## Main results

* `card_divisors_le_rpow`: $d(n) \le C n^\eta$.
* `card_finMulAntidiag_le_card_divisors_pow`: the number of $k$-tuples with product $n$ is at most
  $d(n)^{k-1}$.
* `card_finMulAntidiag_le_rpow`: the number of $k$-tuples with product $n \ne 0$ is at most
  $C n^\eta$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
  (§6, proof of Proposition 6.1)][guth2024largevalues], who use the divisor bound for the
  coefficients of powers of Dirichlet polynomials
-/

namespace MathlibExt.NumberTheory.ArithmeticFunction

open Finset

-- A prime-power factor of the divisor count, for any prime: $a + 1 \le K p^{a \eta}$ with
-- $K = \max(1, 1 / (\eta \log 2))$.
private lemma succ_le_mul_rpow {η : ℝ} (hη : 0 < η) {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    (a + 1 : ℝ) ≤ max 1 (η * Real.log 2)⁻¹ * ((p : ℝ) ^ a) ^ η := by
  set t := η * Real.log 2 with ht
  have htpos : 0 < t := mul_pos hη (Real.log_pos one_lt_two)
  have hK : 0 ≤ max 1 t⁻¹ := le_trans zero_le_one (le_max_left _ _)
  have hexp : (a : ℝ) * t + 1 ≤ ((p : ℝ) ^ a) ^ η := calc
    (a : ℝ) * t + 1 ≤ Real.exp (a * t) := Real.add_one_le_exp _
    _ = ((2 : ℝ) ^ a) ^ η := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, ht]
      ring_nf
    _ ≤ ((p : ℝ) ^ a) ^ η := by
      gcongr
      exact_mod_cast hp
  have hKt : 1 ≤ max 1 t⁻¹ * t := by
    calc (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ htpos.ne').symm
      _ ≤ max 1 t⁻¹ * t := mul_le_mul_of_nonneg_right (le_max_right _ _) htpos.le
  calc (a + 1 : ℝ) ≤ a * (max 1 t⁻¹ * t) + max 1 t⁻¹ := by
        gcongr
        · exact le_mul_of_one_le_right (Nat.cast_nonneg a) hKt
        · exact le_max_left _ _
    _ = max 1 t⁻¹ * (a * t + 1) := by ring
    _ ≤ max 1 t⁻¹ * ((p : ℝ) ^ a) ^ η := mul_le_mul_of_nonneg_left hexp hK

-- A prime-power factor of the divisor count, for a prime with $p^\eta \ge 2$:
-- $a + 1 \le p^{a\eta}$.
private lemma succ_le_rpow {η : ℝ} {p : ℕ} (hp : 2 ≤ (p : ℝ) ^ η) (a : ℕ) :
    (a + 1 : ℝ) ≤ ((p : ℝ) ^ a) ^ η := by
  have h2 : (a + 1 : ℝ) ≤ 2 ^ a := by exact_mod_cast Nat.lt_two_pow_self
  calc (a + 1 : ℝ) ≤ 2 ^ a := h2
    _ ≤ ((p : ℝ) ^ η) ^ a := pow_le_pow_left₀ zero_le_two hp a
    _ = ((p : ℝ) ^ a) ^ η := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), ← Real.rpow_natCast_mul (Nat.cast_nonneg _),
        mul_comm]

-- The divisor bound with a constant at least `1`.
private lemma exists_card_divisors_le {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η := by
  set K : ℝ := max 1 (η * Real.log 2)⁻¹ with hKdef
  have hK : 1 ≤ K := le_max_left _ _
  set N : ℕ := ⌊(2 : ℝ) ^ η⁻¹⌋₊ + 1 with hN
  -- The primes with $p^\eta < 2$ lie below `N`.
  have hsmall {p : ℕ} (hp : (p : ℝ) ^ η < 2) : p < N := by
    have hlt : (p : ℝ) < 2 ^ η⁻¹ :=
      (Real.lt_rpow_inv_iff_of_pos (Nat.cast_nonneg _) zero_le_two hη).mpr hp
    exact Nat.lt_succ_of_le (Nat.le_floor hlt.le)
  refine ⟨K ^ N, one_le_pow₀ hK, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hη.ne']
  set P := n.primeFactors
  have hprod : ∏ p ∈ P, ((p : ℝ) ^ n.factorization p) ^ η = (n : ℝ) ^ η := by
    rw [Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    congr 1
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rfl
  have hfilter : ∏ p ∈ P, (if p < N then K else 1) ≤ K ^ N := by
    rw [← prod_filter, prod_const]
    refine pow_le_pow_right₀ hK ?_
    calc #(P.filter (· < N)) ≤ #(range N) :=
          card_le_card fun p hp ↦ mem_range.mpr (mem_filter.mp hp).2
      _ = N := card_range N
  calc (n.divisors.card : ℝ) = ∏ p ∈ P, ((n.factorization p : ℝ) + 1) := by
        rw [Nat.card_divisors hn]
        push_cast
        rfl
    _ ≤ ∏ p ∈ P, ((if p < N then K else 1) * ((p : ℝ) ^ n.factorization p) ^ η) := by
        refine prod_le_prod₀ (fun p _ ↦ by positivity) fun p hp ↦ ?_
        have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
        split_ifs with h
        · exact succ_le_mul_rpow hη hp2 _
        · rw [one_mul]
          exact succ_le_rpow (not_lt.mp fun h' ↦ h (hsmall h')) _
    _ = (∏ p ∈ P, (if p < N then K else 1)) * (n : ℝ) ^ η := by
        rw [prod_mul_distrib, hprod]
    _ ≤ K ^ N * (n : ℝ) ^ η := mul_le_mul_of_nonneg_right hfilter (by positivity)

/-- **Divisor bound.** For every $\eta > 0$ there is a constant $C$ such that every natural
number $n$ has at most $C n^{\eta}$ positive divisors: $d(n) \le C n^{\eta}$. For $n = 0$ the set
of divisors is taken to be empty, so the bound holds trivially.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§6, proof of Proposition 6.1)][guth2024largevalues], who use it as the divisor bound. -/
public theorem card_divisors_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η :=
  let ⟨C, _, hC⟩ := exists_card_divisors_le hη
  ⟨C, hC⟩

/-- **Ordered factorizations into $k$ factors.** For natural numbers $k$ and $n$, the number of
$k$-tuples $(a_1, \dots, a_k)$ of natural numbers with $a_1 \cdots a_k = n$ is at most
$d(n)^{k-1}$, where $d(n)$ is the number of positive divisors of $n$ and $k - 1$ is read as $0$
when $k = 0$. For $n = 0$ the set of such tuples is taken to be empty. -/
public theorem card_finMulAntidiag_le_card_divisors_pow (k n : ℕ) :
    (Nat.finMulAntidiag k n).card ≤ n.divisors.card ^ (k - 1) := by
  cases k with
  | zero => simpa using card_le_one_of_subsingleton _
  | succ m =>
    rw [Nat.add_sub_cancel]
    calc (Nat.finMulAntidiag (m + 1) n).card
        ≤ (Fintype.piFinset fun _ : Fin m ↦ n.divisors).card := by
          refine card_le_card_of_injOn Fin.init (fun f hf ↦ ?_) fun f hf g hg hfg ↦ ?_
          · rw [mem_coe] at hf
            simp only [mem_coe, Fintype.mem_piFinset]
            exact fun i ↦ Nat.mem_divisors.mpr
              ⟨Nat.dvd_of_mem_finMulAntidiag hf _, (Nat.mem_finMulAntidiag.mp hf).2⟩
          · rw [mem_coe] at hf hg
            have hinit (i : Fin m) : f i.castSucc = g i.castSucc := congrFun hfg i
            have hf' := Nat.prod_eq_of_mem_finMulAntidiag hf
            have hg' := Nat.prod_eq_of_mem_finMulAntidiag hg
            rw [Fin.prod_univ_castSucc] at hf' hg'
            simp only [hinit] at hf'
            have hne : ∏ i : Fin m, g i.castSucc ≠ 0 :=
              left_ne_zero_of_mul (hg'.trans_ne (Nat.mem_finMulAntidiag.mp hg).2)
            have hlast : f (Fin.last m) = g (Fin.last m) :=
              Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) (hf'.trans hg'.symm)
            funext i
            induction i using Fin.lastCases with
            | last => exact hlast
            | cast j => exact hinit j
      _ = n.divisors.card ^ m := Fintype.card_piFinset_const _ _

/-- **Divisor bound for $k$-fold factorizations.** For every natural number $k$ and every
$\eta > 0$ there is a constant $C$ such that, for every positive integer $n$, the number of
$k$-tuples of natural numbers with product $n$ is at most $C n^{\eta}$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§6, proof of Proposition 6.1)][guth2024largevalues], who bound the coefficients of the $k$-th
power of a Dirichlet polynomial with bounded coefficients by the divisor bound. -/
public theorem card_finMulAntidiag_le_rpow (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ((Nat.finMulAntidiag k n).card : ℝ) ≤ C * (n : ℝ) ^ η := by
  set m := k - 1
  obtain ⟨C, hC1, hC⟩ := exists_card_divisors_le (η := η / (m + 1)) (by positivity)
  refine ⟨C ^ m, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hexp : η / (m + 1) * m ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hη.le
  calc ((Nat.finMulAntidiag k n).card : ℝ) ≤ (n.divisors.card : ℝ) ^ m := by
        exact_mod_cast card_finMulAntidiag_le_card_divisors_pow k n
    _ ≤ (C * (n : ℝ) ^ (η / (m + 1))) ^ m := pow_le_pow_left₀ (by positivity) (hC n) m
    _ = C ^ m * (n : ℝ) ^ (η / (m + 1) * m) := by
        rw [mul_pow, Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    _ ≤ C ^ m * (n : ℝ) ^ η :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp) (by positivity)

end MathlibExt.NumberTheory.ArithmeticFunction
