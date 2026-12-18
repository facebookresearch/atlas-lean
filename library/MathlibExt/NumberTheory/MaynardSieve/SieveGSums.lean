/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Arith
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Basic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.EulerAsymptotic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Tails
import Mathlib.Tactic

/-!
# Maynard's sieve: bounds for the sums of `1 / g`

The function `g(n) = ∏_{p ∣ n} (p - 2)` (`sieveG`), which agrees with Maynard's completely
multiplicative function `g` (with `g(p) = p - 2`) on squarefree `n` and may differ elsewhere,
replaces `φ` in the diagonalisation of the quadratic form `S₂`. This file bounds
the sums of `1 / g` appearing in the error terms there:

* `sieveG_le_totient`, `sieveG_mul_le_totient_sq`: `g(n) ≤ φ(n)` and `g(n) n ≤ φ(n)²` for squarefree
  `n`;
* `sumInvGSq_le`: `∑_{s ≤ M} μ(s)² / g(s)² ≤ e⁶` (the even `s` contribute `0`, since `g(s) = 0`
  and Lean's division gives `x / 0 = 0`);
* `sumInvGSqTail_le`: the part of that sum over `s ≥ 2` with all prime factors above `D ≥ 1` is at
  most `6 e⁶ / D`;
* `sumInvGCoprime_le`: for even `W`, `∑_{u ≤ M, (u, W) = 1} μ(u)² / g(u)` is at most `e³` times
  `∑_{u ≤ M, (u, W) = 1} μ(u)² / φ(u)`.

The explicit constants and their Euler-product proofs are derived here.

## References

* [J. Maynard, *Small gaps between primes* (proofs of Lemmas 5.2 and 5.3)][maynard2015smallgaps]
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

/-- `g(n) ≤ φ(n)` for squarefree `n`, where `g(n) = ∏_{p ∣ n} (p - 2)` (`sieveG`).

Source: [J. Maynard, *Small gaps between primes* (proof of Lemma 5.2,
(5.21))][maynard2015smallgaps], which for `dᵢ = eᵢ = n` gives `∑_{u ∣ n} g(u) = φ(n)`; the
inequality is derived here. -/
theorem sieveG_le_totient {n : ℕ} (hn : Squarefree n) : sieveG n ≤ (n.totient : ℝ) := by
  rw [← sum_divisors_sieveG hn]
  exact single_le_sum (fun d _ => sieveG_nonneg d) (Nat.mem_divisors_self n hn.ne_zero)

/-- `g(n) n ≤ φ(n)²` for squarefree `n`, where `g(n) = ∏_{p ∣ n} (p - 2)` (`sieveG`): prime by
prime, `(p - 2) p ≤ (p - 1)²`.

Source: [J. Maynard, *Small gaps between primes* (proof of Lemma 5.3, after
(5.32))][maynard2015smallgaps], which uses `g(p) p / φ(p)² = 1 + O(p⁻²)`; the inequality is derived
here. -/
theorem sieveG_mul_le_totient_sq {n : ℕ} (hn : Squarefree n) :
    sieveG n * n ≤ (n.totient : ℝ) ^ 2 := by
  have hn' : ((n : ℕ) : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]
  rw [totient_eq_prod_of_squarefree hn, sieveG, hn', ← prod_mul_distrib, ← prod_pow]
  refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
  · have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    nlinarith
  · nlinarith

/-- `g(n) > 0` when `n` is coprime to an even number `W`, where `g(n) = ∏_{p ∣ n} (p - 2)`
(`sieveG`).

Source: derived here. -/
theorem sieveG_pos_of_coprime {n W : ℕ} (h2W : 2 ∣ W) (hn : Nat.Coprime n W) : 0 < sieveG n :=
  sieveG_pos fun h2 => by
    have := Nat.Coprime.coprime_dvd_left h2 hn
    exact absurd (Nat.Coprime.eq_one_of_dvd this h2W) (by norm_num)

/-- **Multiplicativity of `g(n) / φ(n)²`.** For coprime `a` and `b`,
`g(ab) / φ(ab)² = (g(a) / φ(a)²) (g(b) / φ(b)²)`, where `g(n) = ∏_{p ∣ n} (p - 2)` (`sieveG`).

Source: derived here. -/
theorem sieveG_div_totient_sq_mul {a b : ℕ} (h : Nat.Coprime a b) :
    sieveG (a * b) / ((a * b).totient : ℝ) ^ 2 =
      sieveG a / (a.totient : ℝ) ^ 2 * (sieveG b / (b.totient : ℝ) ^ 2) := by
  rw [sieveG_mul h, Nat.totient_mul h, Nat.cast_mul, div_mul_div_comm, mul_pow]

/-- `g(p) = p - 2` for a prime `p`, where `g(n) = ∏_{q ∣ n} (q - 2)` (`sieveG`).

Source: derived here. -/
theorem sieveG_prime {p : ℕ} (hp : p.Prime) : sieveG p = (p : ℝ) - 2 := by
  rw [sieveG, Nat.Prime.primeFactors hp, prod_singleton]

private theorem exp_sub_one_le' {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    Real.exp t - 1 ≤ t * Real.exp T := by
  have h := Real.add_one_le_exp (-t)
  have hmul : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h1 : Real.exp t - 1 ≤ t * Real.exp t := by
    have := mul_le_mul_of_nonneg_right h (Real.exp_pos t).le
    nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htT) ht)

/-- The weight `s ↦ μ(s)² / g(s)²`. -/
private noncomputable def invGSq : ArithmeticFunction ℝ :=
  ⟨fun s => if Squarefree s then 1 / sieveG s ^ 2 else 0, by simp⟩

private theorem invGSq_apply (s : ℕ) :
    invGSq s = if Squarefree s then 1 / sieveG s ^ 2 else 0 := rfl

private theorem moebius_sq_div_sieveG_sq_eq (s : ℕ) :
    ((ArithmeticFunction.moebius s : ℤ) : ℝ) ^ 2 / sieveG s ^ 2 = invGSq s := by
  rw [invGSq_apply]
  by_cases hs : Squarefree s
  · rw [ite_eq_left hs, (by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs :
      ((ArithmeticFunction.moebius _ : ℤ) : ℝ) ^ 2 = 1)]
  · rw [ite_eq_right hs, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp

private theorem isMultiplicative_invGSq : invGSq.IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨by simp [invGSq_apply, sieveG], ?_⟩
  intro m n _ _ hmn
  by_cases h1 : Squarefree m
  · by_cases h2 : Squarefree n
    · rw [invGSq_apply, invGSq_apply, invGSq_apply,
        ite_eq_left ((Nat.squarefree_mul hmn).mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2,
        sieveG_mul hmn, mul_pow, one_div_mul_one_div]
    · rw [invGSq_apply (m * n), invGSq_apply n,
        ite_eq_right fun h => h2 ((Nat.squarefree_mul hmn).mp h).2, ite_eq_right h2, mul_zero]
  · rw [invGSq_apply (m * n), invGSq_apply m,
      ite_eq_right fun h => h1 ((Nat.squarefree_mul hmn).mp h).1, ite_eq_right h1, zero_mul]

private theorem invGSq_nonneg (n : ℕ) : 0 ≤ invGSq n := by
  rw [invGSq_apply]
  split_ifs <;> positivity

private theorem invGSq_prime_le {p : ℕ} (hp : p.Prime) :
    invGSq p ≤ 6 * (1 / ((p : ℝ) * (p - 1))) := by
  rw [invGSq_apply, ite_eq_left hp.prime.squarefree, sieveG_prime hp]
  have h2 : 2 ≤ p := hp.two_le
  rcases Nat.lt_or_ge 2 p with h | h
  · have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h
    rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith
  · have : p = 2 := le_antisymm h h2
    subst this
    norm_num

/-- **`∑ μ² / g²` is bounded**: `∑_{s ≤ M} μ(s)² / g(s)² ≤ e⁶`, where `g(s) = ∏_{p ∣ s} (p - 2)`
(the terms with `2 ∣ s` are `0`: there `g(s) = 0`, and Lean's division gives `x / 0 = 0`).

Source: [J. Maynard, *Small gaps between primes* (proof of Lemma 5.2,
(5.25))][maynard2015smallgaps], where this sum is bounded by a constant; the bound `e⁶` and its
Euler-product proof are derived here. -/
theorem sumInvGSq_le (M : ℕ) : sumInvGSq M ≤ Real.exp 6 := by
  rw [sumInvGSq]
  simp_rw [moebius_sq_div_sieveG_sq_eq]
  set P := Nat.primesLE M
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.mp hp).2
  have hSP : ∀ s ∈ Icc 1 M, s.primeFactors ⊆ P := by
    intro s hs p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hs).2,
      Nat.prime_of_mem_primeFactors hp⟩
  refine (sum_le_prod_one_add isMultiplicative_invGSq invGSq_nonneg
    (fun n hn => by simp [invGSq_apply, hn]) hP hSP).trans
    ((Real.prod_one_add_le_exp_sum P invGSq_nonneg).trans (Real.exp_le_exp.mpr ?_))
  calc ∑ p ∈ P, invGSq p ≤ ∑ p ∈ P, 6 * (1 / ((p : ℝ) * (p - 1))) :=
        sum_le_sum fun p hp => invGSq_prime_le (hP p hp)
    _ ≤ ∑ n ∈ Ioc 1 M, 6 * (1 / ((n : ℝ) * (n - 1))) := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun n hn _ => ?_
        · obtain ⟨hpM, hpp⟩ := Nat.mem_primesLE.mp hp
          exact mem_Ioc.mpr ⟨hpp.one_lt, hpM⟩
        · have : (1 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
          have : (0 : ℝ) < n - 1 := by linarith
          positivity
    _ = 6 * ∑ n ∈ Ioc 1 M, 1 / ((n : ℝ) * (n - 1)) := (mul_sum _ _ _).symm
    _ ≤ 6 * (1 / ((1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_one_div_mul_pred_le le_rfl M) (by norm_num)
    _ = 6 := by norm_num

/-- **Tail of `∑ μ² / g²`**: for `D ≥ 1`, the sum of `μ(s)² / g(s)²` over `2 ≤ s ≤ M` with all
prime factors above `D` is at most `6 e⁶ / D`, where `g(s) = ∏_{p ∣ s} (p - 2)` (with
`x / 0 = 0`, as in `sumInvGSq_le`).

Source: [J. Maynard, *Small gaps between primes* (proof of Lemma 5.2,
(5.25))][maynard2015smallgaps], the sum over `s_{i,j} > D₀`; the explicit bound is derived here. -/
theorem sumInvGSqTail_le {D : ℕ} (hD : 1 ≤ D) (M : ℕ) :
    sumInvGSqTail M D ≤ 6 * Real.exp 6 / D := by
  rw [sumInvGSqTail]
  simp_rw [moebius_sq_div_sieveG_sq_eq]
  set S := (Icc 2 M).filter fun s => ∀ p ∈ s.primeFactors, D < p
  set P := (Nat.primesLE M).filter fun p => D < p
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hSP : ∀ s ∈ S, s.primeFactors ⊆ P := by
    intro s hs p hp
    obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans
      (mem_Icc.mp hs1).2, Nat.prime_of_mem_primeFactors hp⟩, hs2 p hp⟩
  have h1 : 1 ∉ S := fun h => by have := (mem_Icc.mp (mem_filter.mp h).1).1; omega
  have hmain := sum_le_prod_one_add_sub_one isMultiplicative_invGSq invGSq_nonneg
    (fun n hn => by simp [invGSq_apply, hn]) hP hSP h1
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hsum : ∑ p ∈ P, invGSq p ≤ 6 / D := by
    calc ∑ p ∈ P, invGSq p ≤ ∑ p ∈ P, 6 * (1 / ((p : ℝ) * (p - 1))) :=
          sum_le_sum fun p hp => invGSq_prime_le (hP p hp)
      _ ≤ ∑ n ∈ Ioc D M, 6 * (1 / ((n : ℝ) * (n - 1))) := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun n hn _ => ?_
          · obtain ⟨hpM, hpD⟩ := mem_filter.mp hp
            exact mem_Ioc.mpr ⟨hpD, (Nat.mem_primesLE.mp hpM).1⟩
          · have : (1 : ℝ) < n := by
              have := (mem_Ioc.mp hn).1
              exact_mod_cast (show 1 < n by omega)
            have : (0 : ℝ) < n - 1 := by linarith
            positivity
      _ = 6 * ∑ n ∈ Ioc D M, 1 / ((n : ℝ) * (n - 1)) := (mul_sum _ _ _).symm
      _ ≤ 6 * (1 / (D : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Ioc_one_div_mul_pred_le hD M) (by norm_num)
      _ = 6 / D := by ring
  have hsum0 : 0 ≤ ∑ p ∈ P, invGSq p := sum_nonneg fun p _ => invGSq_nonneg p
  have h6D : 6 / (D : ℝ) ≤ 6 := by
    rw [div_le_iff₀ hDpos]
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  calc ∑ s ∈ S, invGSq s ≤ ∏ p ∈ P, (1 + invGSq p) - 1 := hmain
    _ ≤ Real.exp (∑ p ∈ P, invGSq p) - 1 := by
        linarith [Real.prod_one_add_le_exp_sum P invGSq_nonneg]
    _ ≤ (∑ p ∈ P, invGSq p) * Real.exp 6 := exp_sub_one_le' hsum0 (hsum.trans h6D)
    _ ≤ 6 / D * Real.exp 6 := mul_le_mul_of_nonneg_right hsum (Real.exp_pos 6).le
    _ = 6 * Real.exp 6 / D := by ring

/-- The weight `d ↦ μ(d)² 1_{(d, W) = 1} / (g(d) φ(d))`. -/
private noncomputable def invGTot (W : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if Squarefree d ∧ d.Coprime W then 1 / (sieveG d * d.totient) else 0, by simp⟩

private theorem invGTot_apply (W d : ℕ) : invGTot W d =
    if Squarefree d ∧ d.Coprime W then 1 / (sieveG d * d.totient) else 0 := rfl

private theorem squarefree_coprime_mul_iff' {W m n : ℕ} (hmn : m.Coprime n) :
    (Squarefree (m * n) ∧ (m * n).Coprime W) ↔
      (Squarefree m ∧ m.Coprime W) ∧ (Squarefree n ∧ n.Coprime W) := by
  rw [Nat.squarefree_mul hmn, Nat.coprime_mul_iff_left]
  tauto

private theorem isMultiplicative_invGTot (W : ℕ) : (invGTot W).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    ⟨by simp [invGTot_apply, sieveG], ?_⟩
  intro m n _ _ hmn
  rw [invGTot_apply, invGTot_apply, invGTot_apply]
  by_cases h1 : Squarefree m ∧ m.Coprime W
  · by_cases h2 : Squarefree n ∧ n.Coprime W
    · rw [ite_eq_left ((squarefree_coprime_mul_iff' hmn).mpr ⟨h1, h2⟩), ite_eq_left h1,
        ite_eq_left h2,
        sieveG_mul hmn, Nat.totient_mul hmn, Nat.cast_mul, one_div_mul_one_div]
      ring_nf
    · rw [ite_eq_right fun h => h2 ((squarefree_coprime_mul_iff' hmn).mp h).2, ite_eq_right h2,
        mul_zero]
  · rw [ite_eq_right fun h => h1 ((squarefree_coprime_mul_iff' hmn).mp h).1, ite_eq_right h1,
      zero_mul]

private theorem invGTot_nonneg (W n : ℕ) : 0 ≤ invGTot W n := by
  rw [invGTot_apply]
  split_ifs
  · exact div_nonneg zero_le_one (mul_nonneg (sieveG_nonneg n) (Nat.cast_nonneg _))
  · exact le_rfl

private theorem invGTot_prime_le {W p : ℕ} (h2W : 2 ∣ W) (hp : p.Prime) :
    invGTot W p ≤ 3 * (1 / ((p : ℝ) * (p - 1))) := by
  rw [invGTot_apply]
  split_ifs with h
  · rw [sieveG_prime hp, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact absurd (Nat.Coprime.eq_one_of_dvd h.2 h2W) (by norm_num)
    have h3 : (3 : ℝ) ≤ p := by
      have := hp.two_le
      exact_mod_cast (show 3 ≤ p by omega)
    rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith
  · have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have : (0 : ℝ) < p - 1 := by linarith
    positivity

private theorem sum_invGTot_le {W : ℕ} (h2W : 2 ∣ W) (M : ℕ) :
    ∑ d ∈ Icc 1 M, invGTot W d ≤ Real.exp 3 := by
  set P := (Nat.primesLE M).filter fun p => ¬ p ∣ W
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hfilt : ∑ d ∈ Icc 1 M, invGTot W d =
      ∑ d ∈ (Icc 1 M).filter fun d => d.Coprime W, invGTot W d := by
    refine (sum_filter_of_ne fun d _ hd => ?_).symm
    by_contra hc
    exact hd (by rw [invGTot_apply, ite_eq_right fun h => hc h.2])
  have hSP : ∀ s ∈ (Icc 1 M).filter fun d => d.Coprime W, s.primeFactors ⊆ P := by
    intro s hs p hp
    obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans
      (mem_Icc.mp hs1).2, Nat.prime_of_mem_primeFactors hp⟩, fun hpW => ?_⟩
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left
      (Nat.dvd_of_mem_primeFactors hp) hs2) hpW
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' this
  rw [hfilt]
  refine (sum_le_prod_one_add (isMultiplicative_invGTot W) (invGTot_nonneg W)
    (fun n hn => by simp [invGTot_apply, hn]) hP hSP).trans
    ((Real.prod_one_add_le_exp_sum P (invGTot_nonneg W)).trans (Real.exp_le_exp.mpr ?_))
  calc ∑ p ∈ P, invGTot W p ≤ ∑ p ∈ P, 3 * (1 / ((p : ℝ) * (p - 1))) :=
        sum_le_sum fun p hp => invGTot_prime_le h2W (hP p hp)
    _ ≤ ∑ n ∈ Ioc 1 M, 3 * (1 / ((n : ℝ) * (n - 1))) := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun n hn _ => ?_
        · obtain ⟨hpM, hpp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
          exact mem_Ioc.mpr ⟨hpp.one_lt, hpM⟩
        · have : (1 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
          have : (0 : ℝ) < n - 1 := by linarith
          positivity
    _ = 3 * ∑ n ∈ Ioc 1 M, 1 / ((n : ℝ) * (n - 1)) := (mul_sum _ _ _).symm
    _ ≤ 3 * (1 / ((1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_one_div_mul_pred_le le_rfl M) (by norm_num)
    _ = 3 := by norm_num

/-- For squarefree `u` coprime to the even number `W`,
`1 / g(u) = ∑_{d ∣ u} (1 / (g(d) φ(d))) (1 / φ(u / d))`. -/
private theorem one_div_sieveG_eq_sum {W u : ℕ} (h2W : 2 ∣ W) (hs : Squarefree u)
    (hc : u.Coprime W) :
    1 / sieveG u = ∑ d ∈ u.divisors, invGTot W d *
      (if Squarefree (u / d) ∧ (u / d).Coprime W then 1 / ((u / d).totient : ℝ) else 0) := by
  have hu0 : u ≠ 0 := hs.ne_zero
  have hgu : 0 < sieveG u := sieveG_pos_of_coprime h2W hc
  have hφu : (0 : ℝ) < u.totient := Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero hu0))
  have hterm : ∀ d ∈ u.divisors, invGTot W d *
      (if Squarefree (u / d) ∧ (u / d).Coprime W then 1 / ((u / d).totient : ℝ) else 0) =
        sieveG (u / d) / (sieveG u * u.totient) := by
    intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hed : u / d ∣ u := Nat.div_dvd_of_dvd hdvd
    have hcop : Nat.Coprime d (u / d) := by
      apply Nat.coprime_of_squarefree_mul
      rwa [Nat.mul_div_cancel' hdvd]
    have hdsq : Squarefree d := hs.squarefree_of_dvd hdvd
    have hdc : d.Coprime W := Nat.Coprime.coprime_dvd_left hdvd hc
    have hesq : Squarefree (u / d) := hs.squarefree_of_dvd hed
    have hec : (u / d).Coprime W := Nat.Coprime.coprime_dvd_left hed hc
    have hmul : d * (u / d) = u := Nat.mul_div_cancel' hdvd
    have hg : sieveG u = sieveG d * sieveG (u / d) := by rw [← sieveG_mul hcop, hmul]
    have hφ : (u.totient : ℝ) = d.totient * (u / d).totient := by
      rw [← Nat.cast_mul, ← Nat.totient_mul hcop, hmul]
    have hgd : 0 < sieveG d := sieveG_pos_of_coprime h2W hdc
    have hge : 0 < sieveG (u / d) := sieveG_pos_of_coprime h2W hec
    have hφd : (0 : ℝ) < d.totient := Nat.cast_pos.2 (Nat.totient_pos.2 hdsq.ne_zero.bot_lt)
    have hφe : (0 : ℝ) < (u / d).totient := Nat.cast_pos.2 (Nat.totient_pos.2 hesq.ne_zero.bot_lt)
    rw [invGTot_apply, ite_eq_left ⟨hdsq, hdc⟩, ite_eq_left ⟨hesq, hec⟩, hg, hφ]
    field_simp
  rw [sum_congr rfl hterm, ← sum_div, Nat.sum_div_divisors u (fun e => sieveG e),
    sum_divisors_sieveG hs]
  field_simp

/-- **`∑ μ² / g` against `∑ μ² / φ`.** For even `W`,
`∑_{u ≤ M, (u, W) = 1} μ(u)² / g(u) ≤ e³ ∑_{u ≤ M, (u, W) = 1} μ(u)² / φ(u)`, where
`g(u) = ∏_{p ∣ u} (p - 2)`: write `1 / g = (1 / (g φ)) ∗ (1 / φ)` on squarefree `u` coprime to `W`
and bound `∑_d μ(d)² / (g(d) φ(d)) ≤ e³` by its Euler product.

Source: [J. Maynard, *Small gaps between primes* (proof of Lemma 5.2, (5.25),
(5.27))][maynard2015smallgaps], which bound this sum; the comparison with `∑ μ(u)² / φ(u)` is
derived here. -/
theorem sumInvGCoprime_le {W : ℕ} (h2W : 2 ∣ W) (M : ℕ) :
    sumInvGCoprime M W ≤ Real.exp 3 * sumInvTotientCoprime M W := by
  set f : ℕ → ℝ := fun v =>
    if Squarefree v ∧ v.Coprime W then 1 / (v.totient : ℝ) else 0 with hfdef
  have hf0 : ∀ v, 0 ≤ f v := fun v => by
    simp only [hfdef]
    split_ifs <;> positivity
  have hT : sumInvTotientCoprime M W = ∑ v ∈ Icc 1 M, f v := by
    rw [sumInvTotientCoprime, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    simp only [hfdef]
    by_cases hv : v.Coprime W
    · by_cases hs : Squarefree v
      · rw [ite_eq_left hv, ite_eq_left ⟨hs, hv⟩,
          (by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs :
            ((ArithmeticFunction.moebius _ : ℤ) : ℝ) ^ 2 = 1)]
      · rw [ite_eq_left hv, ite_eq_right fun h => hs h.1,
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
        simp
    · rw [ite_eq_right hv, ite_eq_right fun h => hv h.2]
  have hT0 : 0 ≤ sumInvTotientCoprime M W := by rw [hT]; exact sum_nonneg fun v _ => hf0 v
  have hpt : ∀ u ∈ Icc 1 M, (if u.Coprime W then
      ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 / sieveG u else 0) ≤
        ∑ d ∈ u.divisors, invGTot W d * f (u / d) := by
    intro u _
    have hR : 0 ≤ ∑ d ∈ u.divisors, invGTot W d * f (u / d) :=
      sum_nonneg fun d _ => mul_nonneg (invGTot_nonneg W d) (hf0 _)
    by_cases hc : u.Coprime W
    · by_cases hs : Squarefree u
      · rw [ite_eq_left hc,
          (by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs :
            ((ArithmeticFunction.moebius _ : ℤ) : ℝ) ^ 2 = 1),
          one_div_sieveG_eq_sum h2W hs hc]
      · rw [ite_eq_left hc, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
        simpa using hR
    · rw [ite_eq_right hc]
      exact hR
  calc sumInvGCoprime M W = ∑ u ∈ Icc 1 M, (if u.Coprime W then
        ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 / sieveG u else 0) := by
        rw [sumInvGCoprime, sum_filter]
    _ ≤ ∑ u ∈ Icc 1 M, ∑ d ∈ u.divisors, invGTot W d * f (u / d) := sum_le_sum hpt
    _ = ∑ d ∈ Icc 1 M, ∑ v ∈ Icc 1 (M / d), invGTot W d * f v :=
        sum_Icc_sum_divisors_eq M fun d v => invGTot W d * f v
    _ ≤ ∑ d ∈ Icc 1 M, invGTot W d * ∑ v ∈ Icc 1 M, f v := by
        refine sum_le_sum fun d _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
          (Icc_subset_Icc le_rfl (Nat.div_le_self M d)) fun v _ _ => hf0 v)
          (invGTot_nonneg W d)
    _ = (∑ d ∈ Icc 1 M, invGTot W d) * sumInvTotientCoprime M W := by rw [← sum_mul, hT]
    _ ≤ Real.exp 3 * sumInvTotientCoprime M W :=
        mul_le_mul_of_nonneg_right (sum_invGTot_le h2W M) hT0

end MathlibExt.NumberTheory.MaynardSieve
