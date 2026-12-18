/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Tactic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Basic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.EulerAsymptotic

/-!
# Sums of `μ² / φ` and of `μ² g / φ²` over integers coprime to `M`

For `M ≥ 1` and `x ≥ 1` we prove, with explicit uniform constants,

* `∑_{u ≤ x, (u, M) = 1} μ(u)² / φ(u) = (φ(M) / M) log x + O((M / φ M) (1 + ∑_{p ∣ M} log p / p))`;
* if every prime `p ≤ D` divides `M` (with `D ≥ 2`) and `g(u) = ∏_{p ∣ u} (p - 2)`, then
  `∑_{u ≤ x, (u, M) = 1} μ(u)² g(u) / φ(u)² = (φ(M) / M) log x + O((φ M / M) log x / D)
    + O((M / φ M) (1 + ∑_{p ∣ M} log p / p))`.

Both follow from `abs_sum_div_sub_eulerProduct_mul_log_le`. The local factors of the main term are
`(1 - 1 / p) (1 + 1 / (p - 1)) = 1` and
`(1 - 1 / p) (1 + (p - 2) / (p - 1) ^ 2) = 1 - 1 / (p (p - 1))`
for `p ∤ M`, and `1 - 1 / p` for `p ∣ M`.

## References

* J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), arXiv:1311.4600, Section 6
  (Lemma 6.1 and its applications in the proofs of Lemmas 6.2 and 6.3).
* D. A. Goldston, S. W. Graham, J. Pintz and C. Y. Yıldırım, *Small gaps between products of two
  primes*, Proc. Lond. Math. Soc. (3) 98 (2009), 741–774, Lemma 4 (Maynard's Lemma 6.1 is its
  case `κ = 1`).
-/

@[expose] public section

open Finset ArithmeticFunction

namespace MathlibExt.NumberTheory.MaynardSieve

/-- The weight `u ↦ u / φ(u)` on squarefree `u` coprime to `M`, and `0` otherwise. -/
private noncomputable def coprimeTotientWeight (M : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun u ↦ if Squarefree u ∧ u.Coprime M then (u : ℝ) / u.totient else 0, by simp⟩

/-- The weight `u ↦ u ∏_{p ∣ u} (p - 2) / φ(u) ^ 2` on squarefree `u` coprime to `M`, and `0`
otherwise. -/
private noncomputable def coprimeTotientSqWeight (M : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun u ↦ if Squarefree u ∧ u.Coprime M then
    (u : ℝ) * (∏ p ∈ u.primeFactors, ((p : ℝ) - 2)) / (u.totient : ℝ) ^ 2 else 0, by simp⟩

/-- Unfolding `coprimeTotientWeight`. -/
private theorem coprimeTotientWeight_apply (M u : ℕ) : coprimeTotientWeight M u =
    if Squarefree u ∧ u.Coprime M then (u : ℝ) / u.totient else 0 := rfl

/-- Unfolding `coprimeTotientSqWeight`. -/
private theorem coprimeTotientSqWeight_apply (M u : ℕ) : coprimeTotientSqWeight M u =
    if Squarefree u ∧ u.Coprime M then
      (u : ℝ) * (∏ p ∈ u.primeFactors, ((p : ℝ) - 2)) / (u.totient : ℝ) ^ 2 else 0 := rfl

private theorem squarefree_coprime_mul_iff {M m n : ℕ} (hmn : m.Coprime n) :
    (Squarefree (m * n) ∧ (m * n).Coprime M) ↔
      (Squarefree m ∧ m.Coprime M) ∧ (Squarefree n ∧ n.Coprime M) := by
  rw [Nat.squarefree_mul hmn, Nat.coprime_mul_iff_left]
  tauto

/-- `coprimeTotientWeight M` is multiplicative. -/
private theorem isMultiplicative_coprimeTotientWeight (M : ℕ) :
    (coprimeTotientWeight M).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [coprimeTotientWeight_apply], ?_⟩
  intro m n _ _ hmn
  by_cases h1 : Squarefree m ∧ m.Coprime M
  · by_cases h2 : Squarefree n ∧ n.Coprime M
    · have h12 := (squarefree_coprime_mul_iff hmn).mpr ⟨h1, h2⟩
      rw [coprimeTotientWeight_apply, coprimeTotientWeight_apply, coprimeTotientWeight_apply,
        ite_eq_left h12, ite_eq_left h1, ite_eq_left h2]
      rw [Nat.totient_mul hmn, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
    · have h12 : ¬ (Squarefree (m * n) ∧ (m * n).Coprime M) :=
        fun h ↦ h2 ((squarefree_coprime_mul_iff hmn).mp h).2
      rw [coprimeTotientWeight_apply M (m * n), coprimeTotientWeight_apply M n, ite_eq_right h12,
        ite_eq_right h2, mul_zero]
  · have h12 : ¬ (Squarefree (m * n) ∧ (m * n).Coprime M) :=
      fun h ↦ h1 ((squarefree_coprime_mul_iff hmn).mp h).1
    rw [coprimeTotientWeight_apply M (m * n), coprimeTotientWeight_apply M m, ite_eq_right h12,
      ite_eq_right h1, zero_mul]

private theorem prod_primeFactors_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) (f : ℕ → ℝ) :
    ∏ p ∈ (m * n).primeFactors, f p =
      (∏ p ∈ m.primeFactors, f p) * ∏ p ∈ n.primeFactors, f p := by
  rw [Nat.Coprime.primeFactors_mul hmn, prod_union (Nat.Coprime.disjoint_primeFactors hmn)]

/-- `coprimeTotientSqWeight M` is multiplicative. -/
private theorem isMultiplicative_coprimeTotientSqWeight (M : ℕ) :
    (coprimeTotientSqWeight M).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [coprimeTotientSqWeight_apply], ?_⟩
  intro m n _ _ hmn
  by_cases h1 : Squarefree m ∧ m.Coprime M
  · by_cases h2 : Squarefree n ∧ n.Coprime M
    · have h12 := (squarefree_coprime_mul_iff hmn).mpr ⟨h1, h2⟩
      rw [coprimeTotientSqWeight_apply, coprimeTotientSqWeight_apply, coprimeTotientSqWeight_apply,
        ite_eq_left h12, ite_eq_left h1, ite_eq_left h2]
      rw [prod_primeFactors_mul_of_coprime hmn, Nat.totient_mul hmn, div_mul_div_comm]
      push_cast
      congr 1 <;> ring
    · have h12 : ¬ (Squarefree (m * n) ∧ (m * n).Coprime M) :=
        fun h ↦ h2 ((squarefree_coprime_mul_iff hmn).mp h).2
      rw [coprimeTotientSqWeight_apply M (m * n), coprimeTotientSqWeight_apply M n,
        ite_eq_right h12, ite_eq_right h2, mul_zero]
  · have h12 : ¬ (Squarefree (m * n) ∧ (m * n).Coprime M) :=
      fun h ↦ h1 ((squarefree_coprime_mul_iff hmn).mp h).1
    rw [coprimeTotientSqWeight_apply M (m * n), coprimeTotientSqWeight_apply M m, ite_eq_right h12,
      ite_eq_right h1, zero_mul]

private theorem not_squarefree_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    ¬ Squarefree (p ^ k) := by
  rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
  omega

private theorem prime_coprime_iff {p M : ℕ} (hp : p.Prime) : p.Coprime M ↔ ¬ p ∣ M :=
  Nat.Prime.coprime_iff_not_dvd hp

private theorem sub_one_pos_of_prime {p : ℕ} (hp : p.Prime) : (0 : ℝ) < p - 1 := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  linarith

private theorem coprimeTotientWeight_prime {M p : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) :
    coprimeTotientWeight M p = p / (p - 1) := by
  have hc : Squarefree p ∧ p.Coprime M := ⟨hp.prime.squarefree, (prime_coprime_iff hp).mpr hpM⟩
  rw [coprimeTotientWeight_apply, ite_eq_left hc]
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]

private theorem coprimeTotientSqWeight_prime {M p : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) :
    coprimeTotientSqWeight M p = p * (p - 2) / (p - 1) ^ 2 := by
  have hc : Squarefree p ∧ p.Coprime M := ⟨hp.prime.squarefree, (prime_coprime_iff hp).mpr hpM⟩
  rw [coprimeTotientSqWeight_apply, ite_eq_left hc]
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one, hp.primeFactors, prod_singleton]

private theorem sum_filter_coprime_eq {M : ℕ} (N : ℕ) (F : ℕ → ℝ) (W : ArithmeticFunction ℝ)
    (hW : ∀ u, 1 ≤ u → u.Coprime M → F u = W u / u)
    (hW0 : ∀ u, ¬ u.Coprime M → W u = 0) :
    ∑ u ∈ Icc 1 N with u.Coprime M, F u = ∑ u ∈ Icc 1 N, W u / u := by
  rw [sum_filter]
  refine sum_congr rfl fun u hu ↦ ?_
  split_ifs with hc
  · exact hW u (mem_Icc.mp hu).1 hc
  · rw [hW0 u hc, zero_div]

/-- The comparison of the truncated product `∏_{p ≤ x, p ∣ M} (1 - 1 / p)` with `φ M / M`. -/
private theorem truncated_totient_product {M : ℕ} (hM0 : M ≠ 0) {x : ℝ} (hx : 1 ≤ x) :
    (M.totient : ℝ) / M ≤ ∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (· ∣ M), (1 - 1 / (p : ℝ)) ∧
    ∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (· ∣ M), (1 - 1 / (p : ℝ)) ≤ 1 ∧
    (∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (· ∣ M), (1 - 1 / (p : ℝ)) - (M.totient : ℝ) / M) *
        Real.log x ≤ ∑ p ∈ M.primeFactors, Real.log p / p := by
  set N := ⌊x⌋₊
  have hset : (Nat.primesLE N).filter (· ∣ M) = M.primeFactors.filter (· ≤ N) := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    tauto
  have hfac : ∀ p ∈ M.primeFactors, 0 ≤ 1 / (p : ℝ) ∧ 1 / (p : ℝ) ≤ 1 := by
    intro p hp
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩
  rw [hset]
  set a := ∏ p ∈ M.primeFactors.filter (· ≤ N), (1 - 1 / (p : ℝ))
  set B := M.primeFactors.filter (fun p ↦ ¬ p ≤ N)
  set c := ∏ p ∈ B, (1 - 1 / (p : ℝ))
  have he : (M.totient : ℝ) / M = a * c := by
    have h : (M.totient : ℝ) = M * ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ)) := by
      simpa [one_div] using congrArg (fun q : ℚ ↦ (q : ℝ)) (Nat.totient_eq_mul_prod_factors M)
    rw [h, mul_div_cancel_left₀ _ (by exact_mod_cast hM0),
      ← prod_filter_mul_prod_filter_not M.primeFactors (· ≤ N)]
  have ha0 : 0 ≤ a := prod_nonneg fun p hp ↦ by linarith [(hfac p (mem_filter.mp hp).1).2]
  have ha1 : a ≤ 1 := prod_le_one₀ (fun p hp ↦ by linarith [(hfac p (mem_filter.mp hp).1).2])
    fun p hp ↦ by linarith [(hfac p (mem_filter.mp hp).1).1]
  have hc1 : c ≤ 1 := prod_le_one₀ (fun p hp ↦ by linarith [(hfac p (mem_filter.mp hp).1).2])
    fun p hp ↦ by linarith [(hfac p (mem_filter.mp hp).1).1]
  have hc : 1 - ∑ p ∈ B, 1 / (p : ℝ) ≤ c :=
    one_sub_sum_le_prod_one_sub B fun p hp ↦ hfac p (mem_filter.mp hp).1
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  refine ⟨?_, ha1, ?_⟩
  · rw [he]
    exact mul_le_of_le_one_right ha0 hc1
  · rw [he]
    have hB : (∑ p ∈ B, 1 / (p : ℝ)) * Real.log x ≤ ∑ p ∈ M.primeFactors, Real.log p / p := by
      rw [sum_mul]
      refine (sum_le_sum fun p hp ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun p _ _ ↦ div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
      obtain ⟨hpM, hpN⟩ := mem_filter.mp hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpM).pos
      have hxp : x < p := by
        have h1 := Nat.lt_floor_add_one x
        have h2 : ((N + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast (not_le.mp hpN)
        push_cast at h2
        linarith
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hxp.le) hp0.le
    calc (a - a * c) * Real.log x = a * ((1 - c) * Real.log x) := by ring
      _ ≤ 1 * ((∑ p ∈ B, 1 / (p : ℝ)) * Real.log x) := by
          refine mul_le_mul ha1 (mul_le_mul_of_nonneg_right (by linarith) hlx)
            (mul_nonneg (by linarith) hlx) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact hB

/-- **The sum of `μ² / φ` over integers coprime to `M`**, with an explicit constant: for
`M ≥ 1` and real `x ≥ 1`,
`|∑_{u ≤ x, (u, M) = 1} μ(u)² / φ(u) - (φ M / M) log x|
  ≤ (17 e² + 1) (M / φ M) (1 + ∑_{p ∣ M} log p / p)`,
where `u` runs over the integers `1 ≤ u ≤ x` coprime to `M`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), Lemma 6.1 with `G = 1` and `γ(p) = 1` for `p ∤ M`, `γ(p) = 0` for `p ∣ M`
(the choice (6.7), with `M` in place of `W`), whose main term is `(φ M / M) log x`; Maynard
takes Lemma 6.1 from D. A. Goldston, S. W. Graham, J. Pintz and C. Y. Yıldırım, *Small gaps
between products of two primes*, Proc. Lond. Math. Soc. (3) 98 (2009), Lemma 4, with `κ = 1`.
The explicit constant and the form of the error term are derived here. -/
theorem abs_sum_moebius_sq_div_totient_sub_le' {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 1 ≤ x) :
    |∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime M, ((moebius u : ℤ) : ℝ) ^ 2 / u.totient -
        ((M.totient : ℝ) / M) * Real.log x| ≤
      (17 * Real.exp 2 + 1) * ((M : ℝ) / M.totient) *
        (1 + ∑ p ∈ M.primeFactors, Real.log p / p) := by
  have hM0 : M ≠ 0 := by omega
  set W := coprimeTotientWeight M
  have hS : ∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime M, ((moebius u : ℤ) : ℝ) ^ 2 / u.totient =
      ∑ u ∈ Icc 1 ⌊x⌋₊, W u / u := by
    refine sum_filter_coprime_eq _ _ W (fun u hu hc ↦ ?_) fun u hc ↦ ?_
    · have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
      have ht0 : (0 : ℝ) < u.totient := by exact_mod_cast Nat.totient_pos.mpr hu
      by_cases hsq : Squarefree u
      · have : ((moebius u : ℤ) : ℝ) ^ 2 = 1 := by
          exact_mod_cast moebius_sq_eq_one_of_squarefree hsq
        rw [coprimeTotientWeight_apply, ite_eq_left ⟨hsq, hc⟩, this]
        field_simp
      · simp [W, coprimeTotientWeight_apply, hsq, moebius_eq_zero_of_not_squarefree hsq]
    · simp [W, coprimeTotientWeight_apply, hc]
  have hmain := abs_sum_div_sub_eulerProduct_mul_log_le hM0
    (isMultiplicative_coprimeTotientWeight M)
    (fun p k hp hk ↦ by simp [coprimeTotientWeight_apply, not_squarefree_prime_pow hp hk])
    (fun p hp hpM ↦ by
      simp [coprimeTotientWeight_apply, (prime_coprime_iff hp).not_left.mpr hpM])
    (fun p hp hpM ↦ by
      rw [coprimeTotientWeight_prime hp hpM]
      have h1 := sub_one_pos_of_prime hp
      refine ⟨by positivity, le_rfl, le_of_eq ?_⟩
      rw [show (p : ℝ) / (p - 1) - 1 = 1 / (p - 1) by field_simp; ring]
      exact abs_of_pos (by positivity))
    hx
  have hE : ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) * (1 + coprimeTotientWeight M p / p) =
      ∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (· ∣ M), (1 - 1 / (p : ℝ)) := by
    rw [prod_filter]
    refine prod_congr rfl fun p hp ↦ ?_
    have hpp := (Nat.mem_primesLE.mp hp).2
    split_ifs with hpM
    · simp [coprimeTotientWeight_apply, (prime_coprime_iff hpp).not_left.mpr hpM]
    · rw [coprimeTotientWeight_prime hpp hpM]
      have h1 := sub_one_pos_of_prime hpp
      have h0 : (0 : ℝ) < p := by linarith
      field_simp
      ring
  rw [hS]
  rw [hE] at hmain
  obtain ⟨hlo, -, hdiff⟩ := truncated_totient_product hM0 hx
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hR1 : 1 ≤ (M : ℝ) / M.totient :=
    (one_le_div₀ (by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM0))).mpr
      (by exact_mod_cast Nat.totient_le M)
  set σ := ∑ p ∈ M.primeFactors, Real.log p / p
  have hσ0 : 0 ≤ σ := sum_nonneg fun p _ ↦ div_nonneg (Real.log_natCast_nonneg p)
    (Nat.cast_nonneg p)
  have hσR : σ ≤ (M : ℝ) / M.totient * (1 + σ) := by nlinarith
  have h0 : 0 ≤ (∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (· ∣ M), (1 - 1 / (p : ℝ)) -
      (M.totient : ℝ) / M) * Real.log x := mul_nonneg (by linarith) hlx
  have a1 := abs_le.mp hmain
  rw [abs_le]
  constructor <;> nlinarith

/-- **The sum of `μ² / φ` over integers coprime to `M`**: there is an absolute constant `C` such
that for all `M ≥ 1` and real `x ≥ 1`,
`|∑_{u ≤ x, (u, M) = 1} μ(u)² / φ(u) - (φ M / M) log x| ≤ C (M / φ M) (1 + ∑_{p ∣ M} log p / p)`,
where `u` runs over the integers `1 ≤ u ≤ x` coprime to `M`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), Lemma 6.1 with `G = 1` and `γ` as in (6.7), with `M` in place of `W`. The
form of the error term is derived here (see `abs_sum_moebius_sq_div_totient_sub_le'`). -/
theorem abs_sum_moebius_sq_div_totient_sub_le : ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∀ x : ℝ, 1 ≤ x →
    |∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime M, ((moebius u : ℤ) : ℝ) ^ 2 / u.totient -
        ((M.totient : ℝ) / M) * Real.log x| ≤
      C * ((M : ℝ) / M.totient) * (1 + ∑ p ∈ M.primeFactors, Real.log p / p) :=
  ⟨17 * Real.exp 2 + 1, fun _ hM _ hx ↦ abs_sum_moebius_sq_div_totient_sub_le' hM hx⟩

/-- **The sum of `μ² g / φ²` over integers coprime to `M`**, with explicit constants. Let
`g u = ∏_{p ∣ u} (p - 2)`, let `M ≥ 1`, let `D ≥ 2` be such that every prime `p ≤ D` divides `M`,
and let `x ≥ 1`. Then
`|∑_{u ≤ x, (u, M) = 1} μ(u)² g(u) / φ(u)² - (φ M / M) log x|
  ≤ 2 (φ M / M) log x / D + (17 e² + 1) (M / φ M) (1 + ∑_{p ∣ M} log p / p)`.
The local factor of the main term at `p ∤ M` is `(1 + (p - 2) / (p - 1) ^ 2) (1 - 1 / p) =
1 - 1 / (p (p - 1))`, and all such `p` exceed `D`. Derived here from
`abs_sum_div_sub_eulerProduct_mul_log_le`. -/
private theorem abs_sum_moebius_sq_mul_prod_div_totient_sq_sub_le' {M : ℕ} (hM : 1 ≤ M) {D : ℝ}
    (hD : 2 ≤ D) (hMD : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ D → p ∣ M) {x : ℝ} (hx : 1 ≤ x) :
    |∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime M, ((moebius u : ℤ) : ℝ) ^ 2 *
          (∏ p ∈ u.primeFactors, ((p : ℝ) - 2)) / (u.totient : ℝ) ^ 2 -
        ((M.totient : ℝ) / M) * Real.log x| ≤
      2 * ((M.totient : ℝ) / M) * Real.log x / D +
        (17 * Real.exp 2 + 1) * ((M : ℝ) / M.totient) *
          (1 + ∑ p ∈ M.primeFactors, Real.log p / p) := by
  have hM0 : M ≠ 0 := by omega
  set W := coprimeTotientSqWeight M
  have hS : ∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime M, ((moebius u : ℤ) : ℝ) ^ 2 *
        (∏ p ∈ u.primeFactors, ((p : ℝ) - 2)) / (u.totient : ℝ) ^ 2 =
      ∑ u ∈ Icc 1 ⌊x⌋₊, W u / u := by
    refine sum_filter_coprime_eq _ _ W (fun u hu hc ↦ ?_) fun u hc ↦ ?_
    · have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
      by_cases hsq : Squarefree u
      · have : ((moebius u : ℤ) : ℝ) ^ 2 = 1 := by
          exact_mod_cast moebius_sq_eq_one_of_squarefree hsq
        rw [coprimeTotientSqWeight_apply, ite_eq_left ⟨hsq, hc⟩, this]
        field_simp
      · simp [W, coprimeTotientSqWeight_apply, hsq, moebius_eq_zero_of_not_squarefree hsq]
    · simp [W, coprimeTotientSqWeight_apply, hc]
  have hmain := abs_sum_div_sub_eulerProduct_mul_log_le hM0
    (isMultiplicative_coprimeTotientSqWeight M)
    (fun p k hp hk ↦ by simp [coprimeTotientSqWeight_apply, not_squarefree_prime_pow hp hk])
    (fun p hp hpM ↦ by
      simp [coprimeTotientSqWeight_apply, (prime_coprime_iff hp).not_left.mpr hpM])
    (fun p hp hpM ↦ by
      rw [coprimeTotientSqWeight_prime hp hpM]
      have h1 := sub_one_pos_of_prime hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity), ?_, ?_⟩
      · rw [div_le_div_iff₀ (by positivity) h1]
        nlinarith
      · rw [show (p : ℝ) * (p - 2) / (p - 1) ^ 2 - 1 = -(1 / (p - 1) ^ 2) by field_simp; ring,
          abs_neg, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) h1]
        nlinarith)
    hx
  set N := ⌊x⌋₊
  set P := Nat.primesLE N
  have hE : ∏ p ∈ P, (1 - 1 / (p : ℝ)) * (1 + coprimeTotientSqWeight M p / p) =
      (∏ p ∈ P.filter (· ∣ M), (1 - 1 / (p : ℝ))) *
        ∏ p ∈ P.filter (fun p ↦ ¬ p ∣ M), (1 - 1 / ((p : ℝ) * (p - 1))) := by
    rw [← prod_ite]
    refine prod_congr rfl fun p hp ↦ ?_
    have hpp := (Nat.mem_primesLE.mp hp).2
    split_ifs with hpM
    · simp [coprimeTotientSqWeight_apply, (prime_coprime_iff hpp).not_left.mpr hpM]
    · rw [coprimeTotientSqWeight_prime hpp hpM]
      have h1 := sub_one_pos_of_prime hpp
      have h0 : (0 : ℝ) < p := by linarith
      field_simp
      ring
  rw [hS]
  rw [hE] at hmain
  obtain ⟨hlo, ha1, hdiff⟩ := truncated_totient_product hM0 hx
  set a := ∏ p ∈ P.filter (· ∣ M), (1 - 1 / (p : ℝ))
  set c := ∏ p ∈ P.filter (fun p ↦ ¬ p ∣ M), (1 - 1 / ((p : ℝ) * (p - 1)))
  set a' := (M.totient : ℝ) / M
  have ha'0 : 0 ≤ a' := by positivity
  have hterm : ∀ p ∈ P.filter (fun p ↦ ¬ p ∣ M),
      0 ≤ 1 / ((p : ℝ) * (p - 1)) ∧ 1 / ((p : ℝ) * (p - 1)) ≤ 1 := by
    intro p hp
    have hpp := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have h1 := sub_one_pos_of_prime hpp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    nlinarith
  have hc1 : c ≤ 1 := prod_le_one₀ (fun p hp ↦ by linarith [(hterm p hp).2])
    fun p hp ↦ by linarith [(hterm p hp).1]
  have hc0 : 0 ≤ c := prod_nonneg fun p hp ↦ by linarith [(hterm p hp).2]
  have hDf : 1 ≤ ⌊D⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hcD : 1 - c ≤ 2 / D := by
    have hW := one_sub_sum_le_prod_one_sub _ hterm
    have hsum : ∑ p ∈ P.filter (fun p ↦ ¬ p ∣ M), 1 / ((p : ℝ) * (p - 1)) ≤ 1 / ⌊D⌋₊ := by
      refine (sum_le_sum_of_subset_of_nonneg (t := Ioc ⌊D⌋₊ N) (fun p hp ↦ ?_)
        fun n hn _ ↦ ?_).trans (sum_Ioc_one_div_mul_pred_le hDf N)
      · obtain ⟨hpP, hpM⟩ := mem_filter.mp hp
        obtain ⟨hpN, hpp⟩ := Nat.mem_primesLE.mp hpP
        have hpD : D < p := lt_of_not_ge fun h ↦ hpM (hMD p hpp h)
        exact mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr hpD, hpN⟩
      · have : (1 : ℝ) < n := by
          have := (mem_Ioc.mp hn).1
          exact_mod_cast (show 1 < n by omega)
        have : (0 : ℝ) < n - 1 := by linarith
        positivity
    have hfl : D ≤ 2 * ⌊D⌋₊ := by
      have h1 := Nat.lt_floor_add_one D
      have h2 : (1 : ℝ) ≤ ⌊D⌋₊ := by exact_mod_cast hDf
      linarith
    have : 1 / (⌊D⌋₊ : ℝ) ≤ 2 / D := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      linarith
    linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hR1 : 1 ≤ (M : ℝ) / M.totient :=
    (one_le_div₀ (by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM0))).mpr
      (by exact_mod_cast Nat.totient_le M)
  set σ := ∑ p ∈ M.primeFactors, Real.log p / p
  have hσ0 : 0 ≤ σ := sum_nonneg fun p _ ↦ div_nonneg (Real.log_natCast_nonneg p)
    (Nat.cast_nonneg p)
  have hσR : σ ≤ (M : ℝ) / M.totient * (1 + σ) := by nlinarith
  -- `a c - a' = a' (c - 1) + (a - a') c`
  have hD0 : 0 < D := by linarith
  have k1 : a' * (1 - c) * Real.log x ≤ 2 * a' * Real.log x / D := by
    have := mul_le_mul_of_nonneg_left hcD ha'0
    calc a' * (1 - c) * Real.log x ≤ a' * (2 / D) * Real.log x :=
          mul_le_mul_of_nonneg_right this hlx
      _ = 2 * a' * Real.log x / D := by ring
  have k2 : 0 ≤ a' * (1 - c) * Real.log x := mul_nonneg (mul_nonneg ha'0 (by linarith)) hlx
  have k3 : 0 ≤ (a - a') * c * Real.log x := mul_nonneg (mul_nonneg (by linarith) hc0) hlx
  have k4 : (a - a') * c * Real.log x ≤ σ := by
    calc (a - a') * c * Real.log x ≤ (a - a') * 1 * Real.log x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 (by linarith)) hlx
      _ = (a - a') * Real.log x := by ring
      _ ≤ σ := hdiff
  have e : a * c * Real.log x - a' * Real.log x =
      (a - a') * c * Real.log x - a' * (1 - c) * Real.log x := by ring
  have a1 := abs_le.mp hmain
  rw [abs_le]
  constructor <;> nlinarith

/-- **The sum of `μ² g / φ²` over integers coprime to `M`**: there is an absolute constant `C`
such that, with `g u = ∏_{p ∣ u} (p - 2)`, for all `M ≥ 1`, all real `D ≥ 2` such that every
prime `p ≤ D` divides `M`, and all real `x ≥ 1`,
`|∑_{u ≤ x, (u, M) = 1} μ(u)² g(u) / φ(u)² - (φ M / M) log x|
  ≤ C (φ M / M) log x / D + C (M / φ M) (1 + ∑_{p ∣ M} log p / p)`,
where `u` runs over the integers `1 ≤ u ≤ x` coprime to `M`.

Source: derived here from `abs_sum_div_sub_eulerProduct_mul_log_le`, an explicit form of
J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413 (arXiv:1311.4600v3),
Lemma 6.1 with `G = 1`; on squarefree `u`, `g` is Maynard's function with `g(p) = p - 2`
(Lemma 5.2). Maynard does not state this estimate. -/
theorem abs_sum_moebius_sq_mul_prod_div_totient_sq_sub_le : ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M →
    ∀ D : ℝ, 2 ≤ D → (∀ p : ℕ, p.Prime → (p : ℝ) ≤ D → p ∣ M) → ∀ x : ℝ, 1 ≤ x →
    |∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime M, ((moebius u : ℤ) : ℝ) ^ 2 *
          (∏ p ∈ u.primeFactors, ((p : ℝ) - 2)) / (u.totient : ℝ) ^ 2 -
        ((M.totient : ℝ) / M) * Real.log x| ≤
      C * ((M.totient : ℝ) / M) * Real.log x / D +
        C * ((M : ℝ) / M.totient) * (1 + ∑ p ∈ M.primeFactors, Real.log p / p) := by
  refine ⟨17 * Real.exp 2 + 2, fun M hM D hD hMD x hx ↦ ?_⟩
  refine (abs_sum_moebius_sq_mul_prod_div_totient_sq_sub_le' hM hD hMD hx).trans ?_
  have hM0 : M ≠ 0 := by omega
  have ha : 0 ≤ (M.totient : ℝ) / M := by positivity
  have hR : 0 ≤ (M : ℝ) / M.totient := by positivity
  have hσ : 0 ≤ 1 + ∑ p ∈ M.primeFactors, Real.log p / p := by
    have := sum_nonneg fun p (_ : p ∈ M.primeFactors) ↦
      div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg (α := ℝ) p)
    linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have he : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
  have hD0 : 0 < D := by linarith
  refine add_le_add ?_ ?_
  · rw [mul_div_assoc, mul_div_assoc, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hR) hσ

end MathlibExt.NumberTheory.MaynardSieve
