/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.QuadraticZetaQuotientCoefficients

/-!
# Domination of the Euler factors at split primes by `|μ| ⋆ χ_D`

Let `D` be a fundamental discriminant, `χ_D(n) = (D/n)`, and `ν_D = |μ| ⋆ χ_D`
(`MetaMathlibExt.absMoebius_mul_kroneckerSym_values_hasProd`). For a finite set `S` of primes
with `χ_D(p) = 1`, the product `∏_{p ∈ S} (1 + p^{-s})/(1 - p^{-s})` is the L-series of the
function `g_S` equal to `2^{ω(n)}` on the `n ≥ 1` whose prime factors all lie in `S` and `0`
elsewhere, and `0 ≤ g_S(n) ≤ ν_D(n)` for every `n`: in Oesterlé's notation
`∏_{p ∈ S} (1 + p^{-s})/(1 - p^{-s}) ≪ ∑ ν_D(n) n^{-s}`. For `D ≠ 1` and `K = ℚ(√D)` the right side
is `ζ_K(s)/ζ(2s)`, which this file does not prove.

## Proof

On the `n` with prime factors in `S`, `ν_D(n) = ∏_{p | n} ν_D(p^{v_p(n)}) = 2^{ω(n)}`, as
`ν_D(p^k) = 2` for split `p` and `k ≥ 1`. The function `n ↦ g_S(n) n^{-s}` is multiplicative,
summable along the powers of each prime for `Re s > 1`, and supported on the `S`-factored numbers,
so Mathlib's finite Euler product
`EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum` gives its sum as
`∏_{p ∈ S} (1 + x_p)/(1 - x_p)`, `x_p = p^{-s}`.

## Source

[J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires* (§3 (p. 314) and §3.5
(p. 318))][oesterle1985nombres], for the notation `A ≪ B` and the proof of Lemme 1, where the
source refers to §1.4 for the domination of the split-prime Euler factors.
-/

@[expose] public section

namespace MetaMathlibExt

open ArithmeticFunction Complex AbsMoebiusKronecker

namespace SplitPrimeEulerFactors

-- The coefficients `g_S` of `∏_{p ∈ S} (1 + p^{-s})/(1 - p^{-s})`: `2^{ω(n)}` when `n ≥ 1` has all
-- its prime factors in `S`, and `0` otherwise; it appears in the statement of
-- `MetaMathlibExt.splitPrime_eulerFactors_le_absMoebius_mul_kroneckerSym`.
noncomputable def splitCoeff (S : Finset ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ n.primeFactors ⊆ S then 2 ^ n.primeFactors.card else 0, by simp⟩

private theorem splitCoeff_apply (S : Finset ℕ) (n : ℕ) :
    splitCoeff S n = if n ≠ 0 ∧ n.primeFactors ⊆ S then 2 ^ n.primeFactors.card else 0 := rfl

private theorem splitCoeff_nonneg (S : Finset ℕ) (n : ℕ) : 0 ≤ splitCoeff S n := by
  rw [splitCoeff_apply]; split_ifs <;> positivity

private theorem isMultiplicative_splitCoeff (S : Finset ℕ) : (splitCoeff S).IsMultiplicative := by
  refine ⟨by simp [splitCoeff_apply], fun {m n} h => ?_⟩
  by_cases hm : m = 0
  · subst hm
    have : n = 1 := by simpa using h
    simp [splitCoeff_apply, this]
  by_cases hn : n = 0
  · subst hn
    have : m = 1 := by simpa using h
    simp [splitCoeff_apply, this]
  simp only [splitCoeff_apply, mul_ne_zero hm hn, hm, hn, ne_eq, not_false_eq_true, true_and,
    h.primeFactors_mul, Finset.union_subset_iff]
  by_cases hmS : m.primeFactors ⊆ S <;> by_cases hnS : n.primeFactors ⊆ S <;>
    simp [hmS, hnS, Finset.card_union_of_disjoint h.disjoint_primeFactors, pow_add]

private theorem splitCoeff_prime_pow {S : Finset ℕ} {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    splitCoeff S (p ^ k) = if p ∈ S then 2 else 0 := by
  rw [splitCoeff_apply, Nat.primeFactors_prime_pow (by omega) hp]
  simp [hp.ne_zero]

-- `ν_D(p^k) = 2` for a split prime `p` and `k ≥ 1`.
private theorem nu_split_prime_pow {D : ℤ} (hD : IsFundamentalDiscriminant D) {p : ℕ}
    (hp : p.Prime) (hχ : kroneckerSym D p = 1) {k : ℕ} (hk : 1 ≤ k) : nu D (p ^ k) = 2 := by
  rw [nu_prime_pow hD.ne_neg_one hp hk, hχ]
  norm_num

-- `g_S ≤ ν_D` when every prime of `S` splits.
private theorem splitCoeff_le_nu {D : ℤ} (hD : IsFundamentalDiscriminant D) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ kroneckerSym D p = 1) (n : ℕ) : splitCoeff S n ≤ nu D n := by
  have hmult := isMultiplicative_nu hD.ne_neg_one
  rw [splitCoeff_apply]
  split_ifs with h
  · obtain ⟨hn, hsub⟩ := h
    rw [hmult.multiplicative_factorization (nu D) hn, Finsupp.prod, Nat.support_factorization]
    rw [Finset.prod_congr rfl fun p hp => nu_split_prime_pow hD (hS p (hsub hp)).1
      (hS p (hsub hp)).2 (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
        hn (Nat.dvd_of_mem_primeFactors hp))]
    simp
  · exact nu_nonneg hD.ne_neg_one n

-- `n ↦ g_S(n) n^{-s}` as a complex arithmetic function.
private noncomputable def splitTerm (S : Finset ℕ) (s : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (splitCoeff S n : ℂ) * (n : ℂ) ^ (-s), by simp⟩

private theorem splitTerm_apply {S : Finset ℕ} {s : ℂ} {n : ℕ} (hn : n ≠ 0) :
    splitTerm S s n = (splitCoeff S n : ℂ) * (n : ℂ) ^ (-s) := by
  simp [splitTerm, hn]

private theorem isMultiplicative_splitTerm (S : Finset ℕ) (s : ℂ) :
    (splitTerm S s).IsMultiplicative := by
  refine ⟨by simp [splitTerm, (isMultiplicative_splitCoeff S).map_one], fun {m n} h => ?_⟩
  by_cases hm : m = 0
  · simp [splitTerm, hm]
  by_cases hn : n = 0
  · simp [splitTerm, hn]
  rw [splitTerm_apply (mul_ne_zero hm hn), splitTerm_apply hm, splitTerm_apply hn,
    (isMultiplicative_splitCoeff S).map_mul_of_coprime h, Nat.cast_mul,
    natCast_mul_natCast_cpow, Int.cast_mul]
  ring

private theorem term_eq_splitTerm (S : Finset ℕ) (s : ℂ) (n : ℕ) :
    LSeries.term (fun n => (splitCoeff S n : ℂ)) s n = splitTerm S s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [splitTerm]
  rw [LSeries.term_of_ne_zero hn, splitTerm_apply hn, cpow_neg, div_eq_mul_inv]

end SplitPrimeEulerFactors

open SplitPrimeEulerFactors

/-- **Domination of the Euler factors at split primes by `|μ| ⋆ χ_D`.** Let `D` be a
fundamental discriminant, let `χ_D(n) = (D/n)` be the Kronecker symbol, let `ν_D = |μ| ⋆ χ_D` be
the Dirichlet convolution of the absolute value of the Möbius function with `χ_D`, and let `S` be a
finite set of primes `p` with `χ_D(p) = 1`.
Write `g_S(n)` for the coefficients of
$$\prod_{p \in S} \frac{1 + p^{-s}}{1 - p^{-s}} = \sum_{n \ge 1} g_S(n)\, n^{-s}
  \qquad (\operatorname{Re} s > 1),$$
namely `g_S(n) = 2^{ω(n)}` when all prime factors of `n ≥ 1` lie in `S` and `g_S(n) = 0`
otherwise. Then `|g_S(n)| ≤ ν_D(n)` for every `n ≥ 1`: in the notation `A ≪ B` for `|a_n| ≤ b_n`,
$$\prod_{p \in S} \frac{1 + p^{-s}}{1 - p^{-s}} \ll \sum_{n \ge 1} \nu_D(n)\, n^{-s}.$$

Here `ν_D` is `MetaMathlibExt.AbsMoebiusKronecker.nu D`, whose L-series is the Euler product
`∏_p (1 + p^{-s})/(1 - χ_D(p) p^{-s})` by
`MetaMathlibExt.absMoebius_mul_kroneckerSym_values_hasProd`;
`g_S` is `MetaMathlibExt.SplitPrimeEulerFactors.splitCoeff S`, and `χ_D` is the Kronecker symbol
`MetaMathlibExt.kroneckerSym D`. For `D ≠ 1` and `K = ℚ(√D)`, the factorization
`ζ_K = ζ · L(s, χ_D)` makes the right side `ζ_K(s)/ζ(2s)` (Oesterlé's (1.3.2), stated there for
imaginary `K`); that identification is not part of this statement.

Source: [J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires* (§3 (p. 314) and
§3.5 (p. 318))][oesterle1985nombres], for the notation `A ≪ B` and, for two split primes, the
proof of Lemme 1, where the source refers to §1.4 for this domination. -/
theorem splitPrime_eulerFactors_le_absMoebius_mul_kroneckerSym {D : ℤ}
    (hD : IsFundamentalDiscriminant D) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ kroneckerSym D p = 1) :
    (∀ s : ℂ, 1 < s.re →
      LSeries (fun n => (splitCoeff S n : ℂ)) s =
        ∏ p ∈ S, (1 + (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-s))) ∧
      ∀ n : ℕ, |splitCoeff S n| ≤ nu D n := by
  refine ⟨fun s hs => ?_, fun n => by
    rw [abs_of_nonneg (splitCoeff_nonneg S n)]; exact splitCoeff_le_nu hD hS n⟩
  have hx : ∀ {p : ℕ}, p.Prime → ‖(p : ℂ) ^ (-s)‖ < 1 := fun {p} hp => by
    rw [norm_natCast_cpow_of_pos hp.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hterm : ∀ {p : ℕ}, p.Prime → ∀ e : ℕ, splitTerm S s (p ^ e) =
      (if e = 0 then 1 else if p ∈ S then 2 else 0) * ((p : ℂ) ^ (-s)) ^ e := by
    intro p hp e
    rw [splitTerm_apply (pow_ne_zero _ hp.ne_zero), Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp [(isMultiplicative_splitCoeff S).map_one]
    simp only [splitCoeff_prime_pow hp he, he.ne', ↓reduceIte]
    split_ifs <;> simp
  -- Summability along the powers of each prime.
  have hpow : ∀ {p : ℕ}, p.Prime → Summable fun e : ℕ => ‖splitTerm S s (p ^ e)‖ := by
    intro p hp
    simp only [hterm hp]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => ?_)
      ((summable_geometric_of_lt_one (norm_nonneg _) (hx hp)).mul_left 2)
    rw [norm_mul, norm_pow]
    gcongr
    split_ifs <;> norm_num
  -- The local factor at `p ∈ S`.
  have hloc : ∀ p ∈ S, ∑' e : ℕ, splitTerm S s (p ^ e) =
      (1 + (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-s)) := by
    intro p hpS
    have hp := (hS p hpS).1
    simp only [hterm hp, hpS, ↓reduceIte]
    set x := (p : ℂ) ^ (-s)
    have hne : 1 - x ≠ 0 := fun h => by
      have : x = 1 := by linear_combination -h
      have := hx hp
      rw [show (p : ℂ) ^ (-s) = x from rfl, ‹x = 1›, norm_one] at this
      exact lt_irrefl _ this
    refine HasSum.tsum_eq ((hasSum_nat_add_iff' 1).1 ?_)
    rw [Finset.sum_range_one]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_zero, mul_one]
    have hg := (hasSum_geometric_of_norm_lt_one (hx hp)).mul_left (2 * x)
    convert hg using 1
    · funext e; rw [pow_succ]; ring
    · rw [div_eq_mul_inv]
      linear_combination (mul_inv_cancel₀ hne)
  -- Mathlib's Euler product over the `S`-factored numbers.
  have hmul := isMultiplicative_splitTerm S s
  obtain ⟨-, hprod⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := splitTerm S s) hmul.map_one (fun h => hmul.map_mul_of_coprime h) hpow S
  rw [Finset.filter_true_of_mem fun p hp => (hS p hp).1, Finset.prod_congr rfl hloc] at hprod
  have hsupp : Function.support (splitTerm S s) ⊆ Nat.factoredNumbers S := by
    intro n hn
    rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
    by_contra h
    apply hn
    rcases eq_or_ne n 0 with rfl | h0
    · simp [splitTerm]
    simp only [splitTerm_apply h0, splitCoeff_apply, h, ↓reduceIte, Int.cast_zero, zero_mul]
  rw [LSeries]
  simp only [term_eq_splitTerm]
  exact ((hasSum_subtype_iff_of_support_subset hsupp).1 hprod).tsum_eq

end MetaMathlibExt
