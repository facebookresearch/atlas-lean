/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Basic

/-!
# Logarithmic averages of multiplicative functions supported on squarefree numbers

Let `h` be a multiplicative function supported on squarefree numbers, with `h p = 0` for the
primes `p ∣ M` and `h p = 1 + O(1 / p)` for the other primes. We prove the uniform estimate

`∑_{u ≤ x} h u / u = (∏_{p ≤ x} (1 - 1 / p) (1 + h p / p)) log x
  + O((M / φ M) (1 + ∑_{p ∣ M} log p / p))`

with the explicit constant `17 e²`, valid for every `x ≥ 1`.

The proof is the elementary Dirichlet-convolution method: write `h = b * 1` with `b = h * μ`, so
that `∑_{u ≤ x} h u / u = ∑_{d ≤ x} (b d / d) H(x / d)`, where `H` is the harmonic sum, and use
`H(t) = log t + O(1)`. The function `b` is supported on cube-free numbers, and the sums
`∑_d b d / d`, `∑_d |b d| / d` and `∑_d |b d| log d / d` over the divisors of
`∏_{p ≤ x} p ^ 2` are finite Euler products.

## References

* J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), arXiv:1311.4600, Lemma 6.1.
* D. A. Goldston, S. W. Graham, J. Pintz and C. Y. Yıldırım, *Small gaps between products of two
  primes*, Proc. Lond. Math. Soc. (3) 98 (2009), 741–774, Lemma 4 (Maynard's Lemma 6.1 is its
  case `κ = 1`).
-/

@[expose] public section

open Finset ArithmeticFunction

namespace MathlibExt.NumberTheory.MaynardSieve

/-- Exchanging the order of a divisor sum: for `N : ℕ` and `G : ℕ → ℕ → A`,
`∑_{1 ≤ u ≤ N} ∑_{d ∣ u} G d (u / d) = ∑_{1 ≤ d ≤ N} ∑_{1 ≤ m ≤ N / d} G d m`, where `N / d` is
natural-number division.

Source: derived here. -/
theorem sum_Icc_sum_divisors_eq {A : Type*} [AddCommMonoid A] (N : ℕ) (G : ℕ → ℕ → A) :
    ∑ u ∈ Icc 1 N, ∑ d ∈ u.divisors, G d (u / d) =
      ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), G d m := by
  have hin : ∀ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), G d m =
      ∑ u ∈ (Icc 1 N).filter (d ∣ ·), G d (u / d) := by
    intro d hd
    have hd1 : 0 < d := (mem_Icc.mp hd).1
    refine sum_nbij' (fun m ↦ d * m) (fun u ↦ u / d) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [mem_Icc, mem_filter] at hm ⊢
      refine ⟨⟨Nat.mul_pos hd1 hm.1, ?_⟩, dvd_mul_right d m⟩
      have := (Nat.le_div_iff_mul_le hd1).mp hm.2
      linarith
    · intro u hu
      simp only [mem_Icc, mem_filter] at hu ⊢
      exact ⟨Nat.div_pos (Nat.le_of_dvd hu.1.1 hu.2) hd1, Nat.div_le_div_right hu.1.2⟩
    · intro m _
      exact Nat.mul_div_cancel_left m hd1
    · intro u hu
      exact Nat.mul_div_cancel' (mem_filter.mp hu).2
    · intro m _
      simp only [Nat.mul_div_cancel_left m hd1]
  rw [sum_congr rfl hin]
  refine sum_comm' fun u d ↦ ?_
  simp only [mem_Icc, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hu1, huN⟩, hdu, -⟩
    exact ⟨⟨⟨hu1, huN⟩, hdu⟩, Nat.pos_of_dvd_of_pos hdu hu1, (Nat.le_of_dvd hu1 hdu).trans huN⟩
  · rintro ⟨⟨⟨hu1, huN⟩, hdu⟩, -⟩
    exact ⟨⟨hu1, huN⟩, hdu, by omega⟩

/-- For `1 ≤ d ≤ ⌊x⌋`, the harmonic sum up to `⌊x⌋ / d` is within `1` of `log x - log d`. -/
private theorem abs_harmonic_floor_div_sub_log_le {x : ℝ} (hx : 1 ≤ x) {d : ℕ}
    (hd : d ∈ Icc 1 ⌊x⌋₊) :
    |(harmonic (⌊x⌋₊ / d) : ℝ) - (Real.log x - Real.log d)| ≤ 1 := by
  obtain ⟨hd1, hdN⟩ := mem_Icc.mp hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hn : ⌊x⌋₊ / d = ⌊x / d⌋₊ := (Nat.floor_div_natCast x d).symm
  have hn1 : 0 < ⌊x⌋₊ / d := Nat.div_pos hdN hd1
  have hxd : ((⌊x⌋₊ / d : ℕ) : ℝ) ≤ x / d := hn ▸ Nat.floor_le (by positivity)
  have hxd' : x / d < ((⌊x⌋₊ / d : ℕ) : ℝ) + 1 := hn ▸ Nat.lt_floor_add_one _
  have hn1' : (1 : ℝ) ≤ ((⌊x⌋₊ / d : ℕ) : ℝ) := by exact_mod_cast hn1
  rw [← Real.log_div (by positivity) hd0.ne', abs_le]
  constructor
  · have h1 := log_add_one_le_harmonic (⌊x⌋₊ / d)
    have h2 : Real.log (x / d) ≤ Real.log (((⌊x⌋₊ / d : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) hxd'.le
    push_cast at h1
    linarith
  · have h1 := harmonic_le_one_add_log (⌊x⌋₊ / d)
    have h2 : Real.log ((⌊x⌋₊ / d : ℕ) : ℝ) ≤ Real.log (x / d) :=
      Real.log_le_log (by positivity) hxd
    linarith

/-- The Möbius transform `h * μ` of an arithmetic function `h`; it satisfies `h = (h * μ) * 1`. -/
private noncomputable def moebiusTransform (h : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  h * (moebius : ArithmeticFunction ℝ)

/-- `(h * μ) * 1 = h`. -/
private theorem moebiusTransform_mul_zeta (h : ArithmeticFunction ℝ) :
    moebiusTransform h * (zeta : ArithmeticFunction ℝ) = h := by
  rw [moebiusTransform, mul_assoc, coe_moebius_mul_coe_zeta, mul_one]

/-- `h u = ∑_{d ∣ u} (h * μ) d`. -/
private theorem sum_divisors_moebiusTransform (h : ArithmeticFunction ℝ) (u : ℕ) :
    ∑ d ∈ u.divisors, moebiusTransform h d = h u := by
  rw [← coe_mul_zeta_apply, moebiusTransform_mul_zeta]

/-- The Möbius transform of a multiplicative function is multiplicative. -/
private theorem isMultiplicative_moebiusTransform {h : ArithmeticFunction ℝ}
    (hh : h.IsMultiplicative) :
    (moebiusTransform h).IsMultiplicative :=
  hh.mul isMultiplicative_moebius.intCast

private theorem moebiusTransform_prime_pow_succ (h : ArithmeticFunction ℝ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    moebiusTransform h (p ^ (k + 1)) = h (p ^ (k + 1)) - h (p ^ k) := by
  have e : ∀ j, ∑ i ∈ range (j + 1), moebiusTransform h (p ^ i) = h (p ^ j) := fun j ↦ by
    rw [← Nat.sum_divisors_prime_pow hp, sum_divisors_moebiusTransform]
  have := e (k + 1)
  rw [sum_range_succ, e k] at this
  linarith

/-- `(h * μ) p = h p - 1` for a multiplicative `h` and a prime `p`. -/
private theorem moebiusTransform_apply_prime {h : ArithmeticFunction ℝ} (hh : h.IsMultiplicative)
    {p : ℕ} (hp : p.Prime) : moebiusTransform h p = h p - 1 := by
  have := moebiusTransform_prime_pow_succ h hp 0
  rwa [zero_add, pow_one, pow_zero, hh.map_one] at this

/-- `(h * μ) (p ^ 2) = - h p` when `h (p ^ 2) = 0`. -/
private theorem moebiusTransform_apply_prime_sq {h : ArithmeticFunction ℝ} {p : ℕ} (hp : p.Prime)
    (h2 : h (p ^ 2) = 0) : moebiusTransform h (p ^ 2) = - h p := by
  have := moebiusTransform_prime_pow_succ h hp 1
  rw [pow_one, h2] at this
  rw [this]
  ring

/-- `(h * μ) (p ^ k) = 0` for `k ≥ 3` when `h` vanishes on `p ^ j` for all `j ≥ 2`. -/
private theorem moebiusTransform_apply_prime_pow_of_three_le {h : ArithmeticFunction ℝ} {p k : ℕ}
    (hp : p.Prime) (hsq : ∀ j, 2 ≤ j → h (p ^ j) = 0) (hk : 3 ≤ k) :
    moebiusTransform h (p ^ k) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [moebiusTransform_prime_pow_succ h hp, hsq _ (by omega), hsq _ (by omega), sub_zero]

/-- If `h` is multiplicative and vanishes on `p ^ j` for every prime `p` and `j ≥ 2`, then
`(h * μ) d ≠ 0` forces every prime exponent of `d` to be at most `2`. -/
private theorem factorization_le_two_of_moebiusTransform_ne_zero {h : ArithmeticFunction ℝ}
    (hh : h.IsMultiplicative) (hsq : ∀ p k : ℕ, p.Prime → 2 ≤ k → h (p ^ k) = 0) {d : ℕ}
    (hd : moebiusTransform h d ≠ 0) (p : ℕ) : d.factorization p ≤ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd ArithmeticFunction.map_zero
  have hmem : p ∈ d.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization d ▸ hmem)
  apply hd
  rw [(isMultiplicative_moebiusTransform hh).multiplicative_factorization _ hd0, Finsupp.prod]
  exact prod_eq_zero hmem
    (moebiusTransform_apply_prime_pow_of_three_le hp (fun j hj ↦ hsq p j hp hj) hlt)

private theorem mem_divisors_of_moebiusTransform_ne_zero {h : ArithmeticFunction ℝ}
    (hh : h.IsMultiplicative) (hsq : ∀ p k : ℕ, p.Prime → 2 ≤ k → h (p ^ k) = 0) {N d : ℕ}
    (hd : d ∈ Icc 1 N) (hb : moebiusTransform h d ≠ 0) :
    d ∈ (∏ p ∈ Nat.primesLE N, p ^ 2).divisors := by
  obtain ⟨hd1, hdN⟩ := mem_Icc.mp hd
  rw [Nat.mem_divisors]
  refine ⟨dvd_prod_pow_of_factorization_le (by omega) (fun p hp ↦ ?_)
    (factorization_le_two_of_moebiusTransform_ne_zero hh hsq hb), ?_⟩
  · exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors hp).trans hdN, Nat.prime_of_mem_primeFactors hp⟩
  · exact prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (Nat.mem_primesLE.mp hp).2.ne_zero

/-- The arithmetic function `d ↦ f d / d`. -/
private noncomputable def divSelf (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d ↦ f d / d, by simp⟩

/-- The arithmetic function `d ↦ |f d| / d`. -/
private noncomputable def absDivSelf (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d ↦ |f d| / d, by simp⟩

/-- `divSelf f d = f d / d`. -/
@[simp] private theorem divSelf_apply (f : ArithmeticFunction ℝ)
    (d : ℕ) : divSelf f d = f d / d := rfl

/-- `absDivSelf f d = |f d| / d`. -/
@[simp] private theorem absDivSelf_apply (f : ArithmeticFunction ℝ) (d : ℕ) :
    absDivSelf f d = |f d| / d := rfl

/-- `d ↦ f d / d` is multiplicative when `f` is. -/
private theorem isMultiplicative_divSelf {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) :
    (divSelf f).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [hf.map_one], fun {m n} _ _ hmn ↦ ?_⟩
  simp only [divSelf_apply, hf.map_mul_of_coprime hmn, Nat.cast_mul, mul_div_mul_comm]

/-- `d ↦ |f d| / d` is multiplicative when `f` is. -/
private theorem isMultiplicative_absDivSelf {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) :
    (absDivSelf f).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [hf.map_one], fun {m n} _ _ hmn ↦ ?_⟩
  simp only [absDivSelf_apply, hf.map_mul_of_coprime hmn, Nat.cast_mul, abs_mul,
    mul_div_mul_comm]

private theorem sum_divisors_prod_sq {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ d ∈ (∏ p ∈ P, p ^ 2).divisors, f d = ∏ p ∈ P, (1 + f p + f (p ^ 2)) := by
  rw [sum_divisors_prod_pow hf P hP 2]
  refine prod_congr rfl fun p _ ↦ ?_
  simp [sum_range_succ, hf.map_one]

private theorem sum_div_eq_sum_mul_harmonic (h : ArithmeticFunction ℝ) (N : ℕ) :
    ∑ u ∈ Icc 1 N, h u / u =
      ∑ d ∈ Icc 1 N, moebiusTransform h d / d * (harmonic (N / d) : ℝ) := by
  have h1 : ∀ u ∈ Icc 1 N, h u / u =
      ∑ d ∈ u.divisors, moebiusTransform h d / d * (1 / ((u / d : ℕ) : ℝ)) := by
    intro u hu
    have hu0 : u ≠ 0 := by have := (mem_Icc.mp hu).1; omega
    rw [← sum_divisors_moebiusTransform h u, sum_div]
    refine sum_congr rfl fun d hd ↦ ?_
    have hdu := Nat.dvd_of_mem_divisors hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hud : (0 : ℝ) < ((u / d : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hdu)
        (Nat.pos_of_mem_divisors hd)
    have e : (u : ℝ) = d * ((u / d : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdu]
    rw [e]
    field_simp
  rw [sum_congr rfl h1,
    sum_Icc_sum_divisors_eq N (fun d m ↦ moebiusTransform h d / d * (1 / (m : ℝ)))]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← mul_sum, harmonic_eq_sum_Icc]
  push_cast
  simp only [one_div]

/-- **Logarithmic average of a multiplicative function supported on squarefree numbers.**
Let `M ≠ 0` and let `h` be multiplicative with `h (p ^ k) = 0` for primes `p` and `k ≥ 2`,
`h p = 0` for primes `p ∣ M`, and `0 ≤ h p ≤ p / (p - 1)`, `|h p - 1| ≤ 1 / (p - 1)` for the other
primes. Then for every real `x ≥ 1`,
`|∑_{1 ≤ u ≤ x} h u / u - (∏_{p ≤ x} (1 - 1 / p) (1 + h p / p)) log x|
  ≤ 17 e² (M / φ M) (1 + ∑_{p ∣ M} log p / p)`.

Source: a variant of J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), Lemma 6.1 with `G = 1` (with `h(u) / u` in the role of his `μ(u)² g(u)`),
which Maynard takes from D. A. Goldston, S. W. Graham, J. Pintz and C. Y. Yıldırım, *Small gaps
between products of two primes*, Proc. Lond. Math. Soc. (3) 98 (2009), Lemma 4, with `κ = 1`.
The hypotheses, the main term with the Euler product truncated at `x`, the explicit constant and
the proof are derived here. -/
theorem abs_sum_div_sub_eulerProduct_mul_log_le {M : ℕ} (hM0 : M ≠ 0)
    {h : ArithmeticFunction ℝ} (hh : h.IsMultiplicative)
    (hsq : ∀ p k : ℕ, p.Prime → 2 ≤ k → h (p ^ k) = 0)
    (hdvd : ∀ p : ℕ, p.Prime → p ∣ M → h p = 0)
    (hbd : ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      0 ≤ h p ∧ h p ≤ p / (p - 1) ∧ |h p - 1| ≤ 1 / (p - 1))
    {x : ℝ} (hx : 1 ≤ x) :
    |∑ u ∈ Icc 1 ⌊x⌋₊, h u / u -
        (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) * (1 + h p / p)) * Real.log x| ≤
      17 * Real.exp 2 * ((M : ℝ) / M.totient) *
        (1 + ∑ p ∈ M.primeFactors, Real.log p / p) := by
  set N := ⌊x⌋₊ with hNdef
  set P := Nat.primesLE N with hPdef
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  set Q := ∏ p ∈ P, p ^ 2 with hQdef
  have hQ0 : Q ≠ 0 := prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hP p hp).ne_zero
  have hb : (moebiusTransform h).IsMultiplicative := isMultiplicative_moebiusTransform hh
  set w := divSelf (moebiusTransform h)
  set aw := absDivSelf (moebiusTransform h)
  have hw : w.IsMultiplicative := isMultiplicative_divSelf hb
  have haw : aw.IsMultiplicative := isMultiplicative_absDivSelf hb
  set R := (M : ℝ) / M.totient with hRdef
  set σ := ∑ p ∈ M.primeFactors, Real.log p / p with hσdef
  have hR1 : 1 ≤ R :=
    (one_le_div₀ (by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM0))).mpr
      (by exact_mod_cast Nat.totient_le M)
  have hσ0 : 0 ≤ σ := sum_nonneg fun p _ ↦ div_nonneg (Real.log_natCast_nonneg p)
    (Nat.cast_nonneg p)
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  -- values at primes
  have hp1 : ∀ p ∈ P, (1 : ℝ) < p := fun p hp ↦ by exact_mod_cast (hP p hp).one_lt
  have hwp : ∀ p ∈ P, 1 + w p + w (p ^ 2) = (1 - 1 / (p : ℝ)) * (1 + h p / p) := by
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by linarith [hp1 p hp]
    simp only [w, divSelf_apply, moebiusTransform_apply_prime hh (hP p hp),
      moebiusTransform_apply_prime_sq (hP p hp) (hsq p 2 (hP p hp) le_rfl), Nat.cast_pow]
    field_simp
    ring
  have haw0 : ∀ d, 0 ≤ aw d := fun d ↦ div_nonneg (abs_nonneg _) (Nat.cast_nonneg d)
  set c : ℕ → ℝ := fun p ↦ if p ∣ M then 1 / (p : ℝ) else 2 / ((p : ℝ) * (p - 1)) with hcdef
  have hawp : ∀ p ∈ P, aw p + aw (p ^ 2) ≤ c p := by
    intro p hp
    have hpp := hP p hp
    have hp1' := hp1 p hp
    simp only [aw, absDivSelf_apply, moebiusTransform_apply_prime hh hpp,
      moebiusTransform_apply_prime_sq hpp (hsq p 2 hpp le_rfl), Nat.cast_pow, abs_neg, hcdef]
    split_ifs with hpM
    · rw [hdvd p hpp hpM]
      simp
    · obtain ⟨h0, hle, habs⟩ := hbd p hpp hpM
      rw [abs_of_nonneg h0]
      have hpm : (0 : ℝ) < p - 1 := by linarith
      have e1 : |h p - 1| / p ≤ 1 / ((p : ℝ) * (p - 1)) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        have := mul_le_mul_of_nonneg_right habs (show (0 : ℝ) ≤ p * (p - 1) by positivity)
        calc |h p - 1| * (p * (p - 1)) ≤ 1 / (p - 1) * (p * (p - 1)) := this
          _ = 1 * p := by field_simp
      have e2 : h p / (p : ℝ) ^ 2 ≤ 1 / ((p : ℝ) * (p - 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ p * (p - 1) by positivity)
        calc h p * (p * (p - 1)) ≤ p / (p - 1) * (p * (p - 1)) := this
          _ = 1 * (p : ℝ) ^ 2 := by field_simp
      calc |h p - 1| / p + h p / (p : ℝ) ^ 2
          ≤ 1 / ((p : ℝ) * (p - 1)) + 1 / ((p : ℝ) * (p - 1)) := add_le_add e1 e2
        _ = 2 / ((p : ℝ) * (p - 1)) := by ring
  have hc0 : ∀ p ∈ P, 0 ≤ c p := by
    intro p hp
    have := hp1 p hp
    simp only [hcdef]
    split_ifs
    · positivity
    · have : (0 : ℝ) < p - 1 := by linarith
      positivity
  set a : ℕ → ℝ := fun p ↦ 1 + aw p + aw (p ^ 2) with hadef
  have ha1 : ∀ p, 1 ≤ a p := fun p ↦ by simp only [hadef]; linarith [haw0 p, haw0 (p ^ 2)]
  set A := ∏ p ∈ P, a p with hAdef
  have hA : ∑ d ∈ Q.divisors, aw d = A := sum_divisors_prod_sq haw P hP
  have hA0 : 0 ≤ A := prod_nonneg fun p _ ↦ by linarith [ha1 p]
  -- the bound on `A`
  have hAbd : A ≤ Real.exp 2 * R := by
    calc A ≤ ∏ p ∈ P, (if p ∣ M then 1 + 1 / (p : ℝ) else 1 + 2 / ((p : ℝ) * (p - 1))) := by
          refine prod_le_prod₀ (fun p _ ↦ by linarith [ha1 p]) fun p hp ↦ ?_
          have := hawp p hp
          simp only [hadef, hcdef] at this ⊢
          split_ifs at this ⊢ <;> linarith
      _ = (∏ p ∈ P.filter (· ∣ M), (1 + 1 / (p : ℝ))) *
            ∏ p ∈ P.filter (fun p ↦ ¬ p ∣ M), (1 + 2 / ((p : ℝ) * (p - 1))) := prod_ite _ _
      _ ≤ R * Real.exp 2 := by
          refine mul_le_mul ?_ ?_ (prod_nonneg fun p hp ↦ ?_) (by linarith)
          · refine (prod_le_prod_of_subset_of_one_le₀ (fun p hp ↦ ?_) (fun p _ ↦ by positivity)
              fun p _ _ ↦ ?_).trans (prod_one_add_inv_le_self_div_totient hM0)
            · obtain ⟨hpP, hpM⟩ := mem_filter.mp hp
              exact Nat.mem_primeFactors.mpr ⟨hP p hpP, hpM, hM0⟩
            · have : (0 : ℝ) ≤ 1 / p := by positivity
              linarith
          · refine (prod_one_add_le_exp_sum_of_nonneg_on _ fun p hp ↦ ?_).trans
              (Real.exp_le_exp.mpr ?_)
            · have := hp1 p (mem_filter.mp hp).1
              have : (0 : ℝ) < p - 1 := by linarith
              positivity
            · calc ∑ p ∈ P.filter (fun p ↦ ¬ p ∣ M), 2 / ((p : ℝ) * (p - 1))
                  ≤ ∑ n ∈ Ioc 1 N, 2 / ((n : ℝ) * (n - 1)) := by
                    refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun n hn _ ↦ ?_
                    · obtain ⟨hpN, hpp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
                      exact mem_Ioc.mpr ⟨hpp.one_lt, hpN⟩
                    · have : (1 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
                      have : (0 : ℝ) < n - 1 := by linarith
                      positivity
                _ = 2 * ∑ n ∈ Ioc 1 N, 1 / ((n : ℝ) * (n - 1)) := by
                    rw [mul_sum]
                    exact sum_congr rfl fun n _ ↦ by ring
                _ ≤ 2 * (1 / ((1 : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_left (sum_Ioc_one_div_mul_pred_le le_rfl N) (by norm_num)
                _ = 2 := by norm_num
          · have := hp1 p (mem_filter.mp hp).1
            have : (0 : ℝ) < p - 1 := by linarith
            positivity
      _ = Real.exp 2 * R := mul_comm _ _
  -- the logarithmic sum `L`
  set L := ∑ d ∈ Q.divisors, aw d * Real.log d with hLdef
  have hL : L ≤ 2 * A * (4 + σ) := by
    have hfac : ∀ d ∈ Q.divisors, d.primeFactors = P.filter (· ∣ d) := by
      intro d hd
      have hdQ := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors hd)
      ext p
      simp only [Nat.mem_primeFactors, mem_filter]
      constructor
      · rintro ⟨hpp, hpd, -⟩
        refine ⟨?_, hpd⟩
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp (hpd.trans hdQ)
        rwa [(Nat.prime_dvd_prime_iff_eq hpp (hP q hq)).mp (hpp.dvd_of_dvd_pow hpq)]
      · rintro ⟨hpP, hpd⟩
        exact ⟨hP p hpP, hpd, hd0⟩
    have step1 : L ≤ ∑ d ∈ Q.divisors, aw d * (2 * ∑ p ∈ P.filter (· ∣ d), Real.log p) := by
      refine sum_le_sum fun d hd ↦ ?_
      by_cases hbd0 : moebiusTransform h d = 0
      · simp [aw, hbd0]
      · rw [← hfac d hd]
        refine mul_le_mul_of_nonneg_left ?_ (haw0 d)
        have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors hd)
        have := log_natCast_le_mul_sum_log hd0
          (factorization_le_two_of_moebiusTransform_ne_zero hh hsq hbd0)
        simpa using this
    have step2 : ∑ d ∈ Q.divisors, aw d * (2 * ∑ p ∈ P.filter (· ∣ d), Real.log p) =
        2 * ∑ p ∈ P, Real.log p * ∑ d ∈ Q.divisors.filter (p ∣ ·), aw d := by
      simp_rw [mul_sum, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun p _ ↦ ?_
      refine sum_congr rfl fun d _ ↦ ?_
      split_ifs <;> ring
    have step3 : ∀ p ∈ P, ∑ d ∈ Q.divisors.filter (p ∣ ·), aw d ≤ (a p - 1) * A := by
      intro p hp
      have hsplit := sum_filter_add_sum_filter_not Q.divisors (p ∣ ·) aw
      rw [hA, filter_not_dvd_divisors_prod_pow hP hp, sum_divisors_prod_sq haw _
        (fun q hq ↦ hP q (mem_of_mem_erase hq))] at hsplit
      have hAe : A = a p * ∏ q ∈ P.erase p, a q := (mul_prod_erase P a hp).symm
      have hA'0 : 0 ≤ ∏ q ∈ P.erase p, a q := prod_nonneg fun q _ ↦ by linarith [ha1 q]
      have hA'le : ∏ q ∈ P.erase p, a q ≤ A := by
        rw [hAe]
        nlinarith [ha1 p]
      have e : ∑ d ∈ Q.divisors.filter (p ∣ ·), aw d = (a p - 1) * ∏ q ∈ P.erase p, a q := by
        have : ∏ q ∈ P.erase p, (1 + aw q + aw (q ^ 2)) = ∏ q ∈ P.erase p, a q := rfl
        rw [this] at hsplit
        linarith
      rw [e]
      exact mul_le_mul_of_nonneg_left hA'le (by linarith [ha1 p])
    have step4 : ∑ p ∈ P, Real.log p * (a p - 1) ≤ 4 + σ := by
      calc ∑ p ∈ P, Real.log p * (a p - 1) ≤ ∑ p ∈ P, Real.log p * c p :=
            sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
              (by have := hawp p hp; simp only [hadef]; linarith) (Real.log_natCast_nonneg p)
        _ = ∑ p ∈ P, (if p ∣ M then Real.log p / p else
              2 * (Real.log p / ((p : ℝ) * (p - 1)))) := by
            refine sum_congr rfl fun p _ ↦ ?_
            simp only [hcdef]
            split_ifs <;> ring
        _ = ∑ p ∈ P.filter (· ∣ M), Real.log p / p +
              ∑ p ∈ P.filter (fun p ↦ ¬ p ∣ M), 2 * (Real.log p / ((p : ℝ) * (p - 1))) :=
            sum_ite _ _
        _ ≤ σ + 2 * 2 := by
            refine add_le_add ?_ ?_
            · refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p _ _ ↦
                div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
              obtain ⟨hpP, hpM⟩ := mem_filter.mp hp
              exact Nat.mem_primeFactors.mpr ⟨hP p hpP, hpM, hM0⟩
            · rw [← mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              refine (sum_le_sum_of_subset_of_nonneg (t := Icc 2 N) (fun p hp ↦ ?_)
                fun n hn _ ↦ ?_).trans (sum_Icc_log_div_mul_pred_le N)
              · obtain ⟨hpN, hpp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
                exact mem_Icc.mpr ⟨hpp.two_le, hpN⟩
              · have : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
                have : (0 : ℝ) < n - 1 := by linarith
                exact div_nonneg (Real.log_natCast_nonneg n) (by positivity)
        _ = 4 + σ := by ring
    calc L ≤ 2 * ∑ p ∈ P, Real.log p * ∑ d ∈ Q.divisors.filter (p ∣ ·), aw d := step1.trans
          step2.le
      _ ≤ 2 * ∑ p ∈ P, Real.log p * ((a p - 1) * A) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp ↦ ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left (step3 p hp) (Real.log_natCast_nonneg p)
      _ = 2 * A * ∑ p ∈ P, Real.log p * (a p - 1) := by
          simp only [mul_sum]
          exact sum_congr rfl fun p _ ↦ by ring
      _ ≤ 2 * A * (4 + σ) := mul_le_mul_of_nonneg_left step4 (by positivity)
  -- restriction of sums over `Icc 1 N` to divisors of `Q`
  have hrestrict : ∀ F : ℕ → ℝ, (∀ d, moebiusTransform h d = 0 → F d = 0) →
      ∑ d ∈ Icc 1 N, F d = ∑ d ∈ Q.divisors.filter (· ≤ N), F d := by
    intro F hF
    refine (sum_subset (fun d hd ↦ ?_) fun d hd hdn ↦ ?_).symm
    · obtain ⟨hdQ, hdN⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdQ, hdN⟩
    · refine hF d ?_
      by_contra hbd0
      exact hdn (mem_filter.mpr
        ⟨mem_divisors_of_moebiusTransform_ne_zero hh hsq hd hbd0, (mem_Icc.mp hd).2⟩)
  have hE : ∑ d ∈ Q.divisors, w d = ∏ p ∈ P, (1 - 1 / (p : ℝ)) * (1 + h p / p) := by
    rw [sum_divisors_prod_sq hw P hP]
    exact prod_congr rfl hwp
  -- assembling
  set S := ∑ u ∈ Icc 1 N, h u / u
  set T1 := ∑ d ∈ Icc 1 N, w d
  set T2 := ∑ d ∈ Icc 1 N, w d * Real.log d
  have hS : |S - (Real.log x * T1 - T2)| ≤ A := by
    have e : S - (Real.log x * T1 - T2) =
        ∑ d ∈ Icc 1 N, w d * ((harmonic (N / d) : ℝ) - (Real.log x - Real.log d)) := by
      simp only [S, T1, T2, sum_div_eq_sum_mul_harmonic, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun d _ ↦ ?_
      simp only [w, divSelf_apply]
      ring
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Icc 1 N, |w d * ((harmonic (N / d) : ℝ) - (Real.log x - Real.log d))|
        ≤ ∑ d ∈ Icc 1 N, aw d := by
          refine sum_le_sum fun d hd ↦ ?_
          rw [abs_mul]
          have h1 : |w d| = aw d := by simp [w, aw, abs_div]
          rw [h1]
          exact mul_le_of_le_one_right (haw0 d) (abs_harmonic_floor_div_sub_log_le hx hd)
      _ = ∑ d ∈ Q.divisors.filter (· ≤ N), aw d := hrestrict _ fun d hd ↦ by simp [aw, hd]
      _ ≤ ∑ d ∈ Q.divisors, aw d := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun d _ _ ↦ haw0 d
      _ = A := hA
  have hT2 : |T2| ≤ L := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Icc 1 N, |w d * Real.log d| = ∑ d ∈ Icc 1 N, aw d * Real.log d := by
          refine sum_congr rfl fun d _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg d)]
          simp [w, aw, abs_div]
      _ = ∑ d ∈ Q.divisors.filter (· ≤ N), aw d * Real.log d :=
          hrestrict _ fun d hd ↦ by simp [aw, hd]
      _ ≤ L := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun d _ _ ↦ mul_nonneg (haw0 d) (Real.log_natCast_nonneg d)
  set Thi := ∑ d ∈ Q.divisors.filter (fun d ↦ ¬ d ≤ N), w d
  have hT1 : T1 + Thi = ∏ p ∈ P, (1 - 1 / (p : ℝ)) * (1 + h p / p) := by
    rw [← hE, ← sum_filter_add_sum_filter_not Q.divisors (· ≤ N)]
    congr 1
    exact hrestrict _ fun d hd ↦ by simp [w, hd]
  have hThi : |Thi| * Real.log x ≤ L := by
    calc |Thi| * Real.log x ≤ (∑ d ∈ Q.divisors.filter (fun d ↦ ¬ d ≤ N), aw d) * Real.log x :=
          mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
            (le_of_eq (sum_congr rfl fun d _ ↦ by simp [w, aw, abs_div]))) hlx
      _ = ∑ d ∈ Q.divisors.filter (fun d ↦ ¬ d ≤ N), aw d * Real.log x := sum_mul _ _ _
      _ ≤ ∑ d ∈ Q.divisors.filter (fun d ↦ ¬ d ≤ N), aw d * Real.log d := by
          refine sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left ?_ (haw0 d)
          have hdN : N < d := not_le.mp (mem_filter.mp hd).2
          have hxd : x < d := by
            have := Nat.lt_floor_add_one x
            have : ((N + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hdN
            push_cast at this
            linarith
          exact Real.log_le_log (by linarith) hxd.le
      _ ≤ L := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun d _ _ ↦ mul_nonneg (haw0 d) (Real.log_natCast_nonneg d)
  rw [← hT1]
  have e : S - (T1 + Thi) * Real.log x = (S - (Real.log x * T1 - T2)) - T2 - Thi * Real.log x := by
    ring
  rw [e]
  have hThi' : |Thi * Real.log x| ≤ L := by rw [abs_mul, abs_of_nonneg hlx]; exact hThi
  have hfin : A + L + L ≤ 17 * Real.exp 2 * R * (1 + σ) := by
    calc A + L + L ≤ A + 2 * (2 * A * (4 + σ)) := by linarith
      _ = A * (17 + 4 * σ) := by ring
      _ ≤ (Real.exp 2 * R) * (17 * (1 + σ)) :=
          mul_le_mul hAbd (by linarith) (by linarith) (by positivity)
      _ = 17 * Real.exp 2 * R * (1 + σ) := by ring
  have a1 := abs_le.mp hS
  have a2 := abs_le.mp hT2
  have a3 := abs_le.mp hThi'
  rw [abs_le]
  constructor <;> linarith

end MathlibExt.NumberTheory.MaynardSieve
