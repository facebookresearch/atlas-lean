/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.ArithmeticFunction.TotientSqrtLowerBound
public import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomicPrimeMul
public import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomicPrimitiveDivisor
public import MathlibExt.NumberTheory.PrimitiveDivisor
public import MathlibExt.NumberTheory.LargeZsigmondyPrimesHomogenizedCyclotomicMemIcc
public import MathlibExt.NumberTheory.LargeZsigmondyPrimesEqSubOneOfNotIsLargeZsigmondyPrime
public import MathlibExt.NumberTheory.LargeZsigmondyPrimesHomogenizedCyclotomicPrimePowMul
public import MathlibExt.NumberTheory.LargeZsigmondyPrimesPrimeDvdHomogenizedCyclotomicCases
public import MathlibExt.NumberTheory.LargeZsigmondyPrimesPadicValIntHomogenizedCyclotomicOdd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.Complex
import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomicProduct

/-!
# Large Zsigmondy primes for exponents outside six values

This file proves `MetaMathlibExt.exists_isLargeZsigmondyPrime_of_not_mem`: for coprime integers
`a > b > 0` and `n > 1` with `n ∉ {2, 4, 6, 10, 12, 18}` there is a large Zsigmondy prime for
`(a, b, n)` (Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 8).

If there were none, every prime `p` dividing `Φ_n(a, b)` would divide it exactly once, and `p`
would be `n + 1`, or `2` with `n` a power of two, or an odd prime with `n = p ^ β * k`,
`β ≥ 1` and `k < p`. Hence `Φ_n(a, b)` divides `n (n + 1)`. On the other hand the product of
`|a - ζ b|²` over primitive `n`-th roots of unity `ζ` gives `Φ_n(a, b)² ≥ 3 ^ φ(n)`, and
`2 n² ≤ 9 φ(n)³`. These bounds are incompatible once `φ(n) ≥ 21`. The remaining `n < 190` are
checked by computation, and `n = 3` and `n = 22` by explicit identities for `Φ_n(a, b)`.
-/

namespace MetaMathlibExt

section Helpers

open Polynomial

/-- The squared norm of `x - ζ y` for `|ζ| = 1`. -/
private theorem norm_sub_mul_sq (x y : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖(x : ℂ) - ζ * (y : ℂ)‖ ^ 2 = (x - y) ^ 2 + x * y * ‖(1 : ℂ) - ζ‖ ^ 2 := by
  have hnorm : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    have h2 : ‖ζ‖ ^ 2 = 1 := by rw [hζ, one_pow]
    rwa [Complex.sq_norm, Complex.normSq_apply] at h2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  linear_combination (y ^ 2 - x * y) * hnorm

/-- The square of `Φ_n(a, b)` as a product over the primitive `n`-th roots of unity. -/
private theorem sq_homogenizedCyclotomic_eq_prod {n a b : ℕ} (hn : 0 < n) (hb : 0 < b) :
    ((homogenizedCyclotomic n a b : ℤ) : ℝ) ^ 2 =
      ∏ ζ ∈ primitiveRoots n ℂ, (((a : ℝ) - b) ^ 2 + (a : ℝ) * b * ‖(1 : ℂ) - ζ‖ ^ 2) := by
  have hbC : ((b : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hζ : IsPrimitiveRoot (Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)) n :=
    Complex.isPrimitiveRoot_exp n hn.ne'
  have hcast := homogenizedCyclotomic_cast (K := ℂ) n (a : ℤ) (b : ℤ) hbC
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod] at hcast
  simp only [eval_sub, eval_X, eval_C] at hcast
  have hprod : ((b : ℤ) : ℂ) ^ Nat.totient n *
        ∏ μ ∈ primitiveRoots n ℂ, (((a : ℤ) : ℂ) / ((b : ℤ) : ℂ) - μ) =
      ∏ μ ∈ primitiveRoots n ℂ, (((a : ℝ) : ℂ) - μ * ((b : ℝ) : ℂ)) := by
    rw [← Complex.card_primitiveRoots n, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun μ _ => ?_
    push_cast
    rw [mul_sub, mul_div_cancel₀ _ hb', mul_comm (b : ℂ) μ]
  rw [hprod] at hcast
  have hμ1 : ∀ μ ∈ primitiveRoots n ℂ, ‖μ‖ = 1 := fun μ hμ =>
    ((mem_primitiveRoots hn).mp hμ).norm'_eq_one hn.ne'
  have hnorm : ‖((homogenizedCyclotomic n a b : ℤ) : ℂ)‖ ^ 2 =
      ∏ μ ∈ primitiveRoots n ℂ, ‖((a : ℝ) : ℂ) - μ * ((b : ℝ) : ℂ)‖ ^ 2 := by
    rw [hcast, norm_prod, ← Finset.prod_pow]
  have hLHS : ‖((homogenizedCyclotomic n a b : ℤ) : ℂ)‖ ^ 2 =
      ((homogenizedCyclotomic n a b : ℤ) : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_intCast]
    ring
  rw [← hLHS, hnorm]
  exact Finset.prod_congr rfl fun μ hμ => norm_sub_mul_sq _ _ (hμ1 μ hμ)

/-- The elementary inequality `27 s² ≤ (d + c s)³` for `s ≥ 0`, `d ≥ 1` and `c ≥ 2`. -/
private theorem twenty_seven_mul_sq_le_cube {s d c : ℝ} (hs : 0 ≤ s) (hd : 1 ≤ d)
    (hc : 2 ≤ c) : 27 * s ^ 2 ≤ (d + c * s) ^ 3 := by
  have hge : 1 + 2 * s ≤ d + c * s := by nlinarith
  have h1 : 27 * s ^ 2 ≤ (1 + 2 * s) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (s - 1)) (by linarith : (0 : ℝ) ≤ 8 * s + 1)]
  exact h1.trans (pow_le_pow_left₀ (by linarith) hge 3)

/-- `3 ^ φ(n) ≤ Φ_n(a, b) ^ 2` for `n > 2` and `0 < b < a`. -/
private theorem three_pow_totient_le_sq {n a b : ℕ} (hn : 2 < n) (hb : 0 < b) (hba : b < a) :
    (3 : ℤ) ^ n.totient ≤ homogenizedCyclotomic n a b ^ 2 := by
  have hn0 : 0 < n := by omega
  have hsq := sq_homogenizedCyclotomic_eq_prod (a := a) (b := b) hn0 hb
  have hone := sq_homogenizedCyclotomic_eq_prod (a := 1) (b := 1) hn0 one_pos
  have h11 : homogenizedCyclotomic n ((1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) = eval 1 (cyclotomic n ℤ) := by
    rw [Nat.cast_one, homogenizedCyclotomic_one_right]
  have hpos : 0 < homogenizedCyclotomic n ((1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) :=
    h11 ▸ cyclotomic_pos hn 1
  generalize homogenizedCyclotomic n ((1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) = E at hone hpos
  have hS : ∏ μ ∈ primitiveRoots n ℂ, ‖(1 : ℂ) - μ‖ ^ 2 = ((E : ℤ) : ℝ) ^ 2 := by
    rw [hone]
    simp
  have hD : (1 : ℝ) ≤ ((a : ℝ) - b) ^ 2 := by
    have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hba
    nlinarith
  have hab : (2 : ℝ) ≤ (a : ℝ) * b := by
    have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have hprod := Finset.prod_le_prod₀ (s := primitiveRoots n ℂ)
    (f := fun μ => (27 : ℝ) * (‖(1 : ℂ) - μ‖ ^ 2) ^ 2)
    (g := fun μ => (((a : ℝ) - b) ^ 2 + (a : ℝ) * b * ‖(1 : ℂ) - μ‖ ^ 2) ^ 3)
    (fun μ _ => by positivity)
    (fun μ _ => twenty_seven_mul_sq_le_cube (sq_nonneg _) hD hab)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Complex.card_primitiveRoots,
    Finset.prod_pow _ 2 (fun μ => ‖(1 : ℂ) - μ‖ ^ 2), Finset.prod_pow _ 3, ← hsq, hS] at hprod
  have hE : (1 : ℝ) ≤ ((E : ℤ) : ℝ) := by
    have : (1 : ℤ) ≤ E := by omega
    exact_mod_cast this
  have hE4 : (1 : ℝ) ≤ (((E : ℤ) : ℝ) ^ 2) ^ 2 := one_le_pow₀ (one_le_pow₀ hE)
  have h27pos : (0 : ℝ) ≤ 27 ^ n.totient := by positivity
  have h27 : ((3 : ℝ) ^ n.totient) ^ 3 ≤ (((homogenizedCyclotomic n a b : ℤ) : ℝ) ^ 2) ^ 3 := by
    have e : ((3 : ℝ) ^ n.totient) ^ 3 = 27 ^ n.totient := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e]
    calc (27 : ℝ) ^ n.totient = 27 ^ n.totient * 1 := (mul_one _).symm
      _ ≤ 27 ^ n.totient * (((E : ℤ) : ℝ) ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hE4 h27pos
      _ ≤ _ := hprod
  have h := le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) h27
  exact_mod_cast h

/-- `m ^ 2 ≤ φ(m) ^ 3` for `m` coprime to `6`. -/
private theorem sq_le_totient_cube_of_coprime_six :
    ∀ m : ℕ, Nat.Coprime m 6 → m ^ 2 ≤ m.totient ^ 3 := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hcop
    have hndvd : ∀ q, q ∣ 6 → q ∣ p → q = 1 := by
      intro q hq6 hqp
      have : q ∣ Nat.gcd (p ^ k) 6 := Nat.dvd_gcd (hqp.trans (dvd_pow_self p hk.ne')) hq6
      rw [hcop] at this
      exact Nat.dvd_one.mp this
    have hp2 : p ≠ 2 := fun h => by
      have := hndvd 2 (by norm_num) (h ▸ dvd_refl p)
      omega
    have hp3 : p ≠ 3 := fun h => by
      have := hndvd 3 (by norm_num) (h ▸ dvd_refl p)
      omega
    have hp4 : p ≠ 4 := fun h => by
      have := hndvd 2 (by norm_num) (h ▸ (by norm_num : (2 : ℕ) ∣ 4))
      omega
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      omega
    rw [Nat.totient_prime_pow hp hk]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hq : 4 ≤ q := by omega
    simp only [Nat.add_sub_cancel]
    calc ((q + 1) ^ (j + 1)) ^ 2 = ((q + 1) ^ j) ^ 2 * (q + 1) ^ 2 := by ring
      _ ≤ ((q + 1) ^ j) ^ 3 * q ^ 3 := by
        apply Nat.mul_le_mul
        · exact Nat.pow_le_pow_right (by positivity) (by norm_num)
        · nlinarith
      _ = ((q + 1) ^ j * q) ^ 3 := by ring
  | zero =>
    intro h
    simp at h
  | one =>
    intro _
    simp
  | coprime a b _ _ hab iha ihb =>
    intro hcop
    obtain ⟨ha6, hb6⟩ := Nat.coprime_mul_iff_left.mp hcop
    rw [Nat.totient_mul hab]
    calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := mul_pow a b 2
      _ ≤ a.totient ^ 3 * b.totient ^ 3 := Nat.mul_le_mul (iha ha6) (ihb hb6)
      _ = (a.totient * b.totient) ^ 3 := (mul_pow _ _ 3).symm

/-- `2 n² ≤ 9 φ(n)³` for every natural number `n`. -/
private theorem two_mul_sq_le_nine_mul_totient_cube (n : ℕ) :
    2 * n ^ 2 ≤ 9 * n.totient ^ 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨e, n₁, h2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by norm_num)
  have hn₁ : n₁ ≠ 0 := by
    rintro rfl
    simp at hn
  obtain ⟨f, m, h3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn₁ 3 (by norm_num)
  have h2m : ¬ 2 ∣ m := fun h => h2 (dvd_mul_of_dvd_right h _)
  have hcop2 : Nat.Coprime (2 ^ e) (3 ^ f * m) :=
    Nat.Coprime.pow_left _ ((Nat.prime_two.coprime_iff_not_dvd).mpr h2)
  have hcop3 : Nat.Coprime (3 ^ f) m :=
    Nat.Coprime.pow_left _ ((Nat.prime_three.coprime_iff_not_dvd).mpr h3)
  have hm6 : Nat.Coprime m 6 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.coprime_mul_iff_right]
    exact ⟨((Nat.prime_two.coprime_iff_not_dvd).mpr h2m).symm,
      ((Nat.prime_three.coprime_iff_not_dvd).mpr h3).symm⟩
  rw [Nat.totient_mul hcop2, Nat.totient_mul hcop3]
  have hA : 4 ^ e ≤ 4 * (2 ^ e).totient ^ 3 := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    rw [Nat.totient_prime_pow Nat.prime_two he]
    obtain ⟨i, rfl⟩ : ∃ i, e = i + 1 := ⟨e - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    calc 4 ^ (i + 1) = 4 * 4 ^ i := by ring
      _ ≤ 4 * 8 ^ i := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by norm_num) i)
      _ = 4 * (2 ^ i * (2 - 1)) ^ 3 := by
        rw [show (2 : ℕ) - 1 = 1 by norm_num, mul_one, ← pow_mul, mul_comm i 3, pow_mul]
        norm_num
  have hB : 8 * 9 ^ f ≤ 9 * (3 ^ f).totient ^ 3 := by
    rcases Nat.eq_zero_or_pos f with rfl | hf
    · simp
    rw [Nat.totient_prime_pow Nat.prime_three hf]
    obtain ⟨i, rfl⟩ : ∃ i, f = i + 1 := ⟨f - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    calc 8 * 9 ^ (i + 1) = 72 * 9 ^ i := by ring
      _ ≤ 72 * 27 ^ i := Nat.mul_le_mul_left 72 (Nat.pow_le_pow_left (by norm_num) i)
      _ = 9 * (3 ^ i * (3 - 1)) ^ 3 := by
        rw [show (3 : ℕ) - 1 = 2 by norm_num, mul_pow, ← pow_mul, mul_comm i 3, pow_mul]
        norm_num
        ring
  have hC := sq_le_totient_cube_of_coprime_six m hm6
  have key : 4 ^ e * (8 * 9 ^ f) * m ^ 2 ≤
      4 * (2 ^ e).totient ^ 3 * (9 * (3 ^ f).totient ^ 3) * m.totient ^ 3 :=
    Nat.mul_le_mul (Nat.mul_le_mul hA hB) hC
  have e1 : 4 ^ e * (8 * 9 ^ f) * m ^ 2 = 8 * (2 ^ e * (3 ^ f * m)) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul,
      ← pow_mul]
    ring
  have e2 : 4 * (2 ^ e).totient ^ 3 * (9 * (3 ^ f).totient ^ 3) * m.totient ^ 3 =
      4 * (9 * ((2 ^ e).totient * ((3 ^ f).totient * m.totient)) ^ 3) := by ring
  rw [e1, e2] at key
  omega

/-- `81 m⁶ < 3 ^ m` for `m ≥ 21`. -/
private theorem eighty_one_mul_pow_six_lt {m : ℕ} (hm : 21 ≤ m) : 81 * m ^ 6 < 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 10 * (m + 1) ^ 2 ≤ 11 * m ^ 2 := by nlinarith
    have h2 : (10 * (m + 1) ^ 2) ^ 3 ≤ (11 * m ^ 2) ^ 3 := Nat.pow_le_pow_left h1 3
    have h3 : (m + 1) ^ 6 ≤ 3 * m ^ 6 := by
      have e1 : (10 * (m + 1) ^ 2) ^ 3 = 1000 * (m + 1) ^ 6 := by ring
      have e2 : (11 * m ^ 2) ^ 3 = 1331 * m ^ 6 := by ring
      rw [e1, e2] at h2
      omega
    calc 81 * (m + 1) ^ 6 ≤ 3 * (81 * m ^ 6) := by omega
      _ < 3 * 3 ^ m := by omega
      _ = 3 ^ (m + 1) := by ring

/-- The admissible shapes of a prime dividing `Φ_n(a, b)` when no large Zsigmondy prime
exists, with bounded quantifiers. -/
private abbrev Admissible (n p : ℕ) : Prop :=
  p = n + 1 ∨ (p = 2 ∧ ∃ β ∈ Finset.range (n + 1), n = 2 ^ β) ∨
    (2 < p ∧ ∃ β ∈ Finset.range (n + 1), ∃ k ∈ Finset.range p, 1 ≤ β ∧ n = p ^ β * k)

/-- A primality test by trial division, suited to kernel computation. -/
private abbrev TrialPrime (p : ℕ) : Prop :=
  2 ≤ p ∧ ∀ d ∈ Finset.range p, 2 ≤ d → ¬ d ∣ p

private theorem trialPrime_of_prime {p : ℕ} (hp : p.Prime) : TrialPrime p := by
  refine ⟨hp.two_le, fun d hd hd2 hdp => ?_⟩
  rw [Finset.mem_range] at hd
  rcases hp.eq_one_or_self_of_dvd d hdp with h | h <;> omega

private theorem dvd_mul_succ_of_admissible {n p : ℕ} (hn : 3 ≤ n) (h : Admissible n p) :
    p ∣ n * (n + 1) := by
  rcases h with rfl | ⟨rfl, β, -, hβ⟩ | ⟨-, β, -, k, -, hβ, hnk⟩
  · exact dvd_mul_left _ _
  · have hβ1 : β ≠ 0 := by
      rintro rfl
      simp at hβ
      omega
    exact dvd_mul_of_dvd_left (hβ ▸ dvd_pow_self 2 hβ1) _
  · exact dvd_mul_of_dvd_left (hnk ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) k) _

private theorem le_succ_of_admissible {n p : ℕ} (hn : 3 ≤ n) (h : Admissible n p) :
    p ≤ n + 1 := by
  rcases h with rfl | ⟨rfl, -⟩ | ⟨-, β, -, k, -, hβ, hnk⟩
  · exact le_rfl
  · omega
  · have : p ∣ n := hnk ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) k
    have := Nat.le_of_dvd (by omega) this
    omega

/-- Without large Zsigmondy primes, each prime factor of `Φ_n(a, b)` divides it exactly once
and has an admissible shape. -/
private theorem padicValInt_eq_one_and_admissible {a b n p : ℕ} (hb : 0 < b) (hba : b < a)
    (hcop : a.Coprime b) (hn3 : 3 ≤ n)
    (hno : ∀ q, ¬ IsLargeZsigmondyPrime a b n q) (hp : p.Prime)
    (hpΦ : (p : ℤ) ∣ homogenizedCyclotomic n a b) :
    padicValInt p (homogenizedCyclotomic n a b) = 1 ∧ Admissible n p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : 0 < n := by omega
  have hΦdvd : homogenizedCyclotomic n a b ∣ (a : ℤ) ^ n - (b : ℤ) ^ n := by
    rw [← prod_divisors_homogenizedCyclotomic hn0]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n hn0.ne')
  have hpn : (p : ℤ) ∣ (a : ℤ) ^ n - (b : ℤ) ^ n := hpΦ.trans hΦdvd
  have hΦpos : 0 < homogenizedCyclotomic n a b := by
    have h := (homogenizedCyclotomic_mem_Icc hb hba hn0).1
    have h1 : (1 : ℤ) ≤ (a : ℤ) - b := by omega
    have := one_le_pow₀ (n := n.totient) h1
    linarith
  have hex : ∃ k, 0 < k ∧ (p : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k := ⟨n, hn0, hpn⟩
  obtain ⟨k, hk, hkmin⟩ : ∃ k, (0 < k ∧ (p : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k) ∧
      ∀ m < k, ¬ (0 < m ∧ (p : ℤ) ∣ (a : ℤ) ^ m - (b : ℤ) ^ m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hpb : ¬ p ∣ b := not_dvd_right_of_prime_dvd_pow_sub_pow hp hcop hpn (by omega)
  have hpa : ¬ p ∣ a := not_dvd_left_of_prime_dvd_pow_sub_pow hp hpn (by omega) hpb
  have hfermat : ∀ x : ℕ, ¬ p ∣ x → (x : ℤ) ^ (p - 1) ≡ 1 [ZMOD p] := fun x hx =>
    Int.ModEq.pow_card_sub_one_eq_one hp
      (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hx)).isCoprime
  have hpm1 : (p : ℤ) ∣ (a : ℤ) ^ (p - 1) - (b : ℤ) ^ (p - 1) :=
    ((hfermat b hpb).trans (hfermat a hpa).symm).dvd
  have hp2 := hp.two_le
  have hklt : k < p := by
    by_contra h
    exact hkmin (p - 1) (by omega) ⟨by omega, hpm1⟩
  rcases prime_dvd_homogenizedCyclotomic_cases hb hba hcop (by omega) hp hpΦ hk.1 hk.2
      (fun m hm hmk h => hkmin m hmk ⟨hm, h⟩) with
    ⟨rfl, β, -, hnβ⟩ | ⟨-, -, hprim⟩ | ⟨-, -, hp2', ⟨β, hβ, hnβ⟩, hval⟩
  · have hβ2 : 2 ≤ β := by
      by_contra h
      interval_cases β <;> simp at hnβ <;> omega
    have ha : Odd a := by
      rcases Nat.even_or_odd a with h | h
      · exact absurd (even_iff_two_dvd.mp h) hpa
      · exact h
    have hb' : Odd b := by
      rcases Nat.even_or_odd b with h | h
      · exact absurd (even_iff_two_dvd.mp h) hpb
      · exact h
    refine ⟨(padicValInt_two_homogenizedCyclotomic hba ha hb' hn0).2.2.1 ⟨β, hβ2, hnβ⟩,
      Or.inr (Or.inl ⟨rfl, β, ?_, hnβ⟩)⟩
    rw [Finset.mem_range]
    have := Nat.lt_two_pow_self (n := β)
    omega
  · have hnot : ¬ IsLargeZsigmondyPrime a b n p := hno p
    have hnp : n = p - 1 :=
      eq_sub_one_of_not_isLargeZsigmondyPrime hb hba hcop (by omega) hprim hnot
    have hsq : ¬ (p : ℤ) ^ 2 ∣ (a : ℤ) ^ n - (b : ℤ) ^ n := fun h => hnot ⟨hprim, Or.inl h⟩
    refine ⟨?_, Or.inl (by omega)⟩
    have h1 : 1 ≤ padicValInt p (homogenizedCyclotomic n a b) :=
      ((padicValInt_dvd_iff 1 _).mp (by simpa using hpΦ)).resolve_left hΦpos.ne'
    have h2 : padicValInt p (homogenizedCyclotomic n a b) < 2 := by
      by_contra h
      exact hsq (((padicValInt_dvd_iff 2 _).mpr (Or.inr (by omega))).trans hΦdvd)
    omega
  · refine ⟨hval, Or.inr (Or.inr ⟨hp2', β, ?_, k, Finset.mem_range.mpr hklt, hβ, hnβ⟩)⟩
    rw [Finset.mem_range]
    have h1 : β < p ^ β := Nat.lt_pow_self (by omega)
    have h2 : p ^ β ≤ n := Nat.le_of_dvd hn0 ⟨k, hnβ⟩
    omega

/-- A nonzero integer whose prime factors all divide it exactly once and divide `L` has
absolute value dividing `L`. -/
private theorem natAbs_dvd_of_forall {Φ : ℤ} (hΦ : Φ ≠ 0) {L : ℕ} (hL : L ≠ 0)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ Φ → padicValInt p Φ = 1 ∧ p ∣ L) : Φ.natAbs ∣ L := by
  have hN : Φ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΦ
  rw [← Nat.factorization_le_iff_dvd hN hL, Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ Φ.natAbs
    · obtain ⟨h1, h2⟩ := h p hp (Int.natCast_dvd.mpr hpd)
      have e : Φ.natAbs.factorization p = 1 := by
        rw [Nat.factorization_def _ hp]
        exact h1
      rw [e]
      exact hp.factorization_pos_of_dvd hL h2
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

/-- The exponents below `190` for which `(n (n + 1))² < 3 ^ φ(n)` fails. -/
private theorem small_crude : ∀ n ∈ Finset.range 190,
    n ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 22, 24, 28, 30, 36, 42} :
      Finset ℕ) ∨ (n * (n + 1)) ^ 2 < 3 ^ n.totient := by
  decide +kernel

/-- Sharper bounds for the remaining small exponents. -/
private theorem small_special : ∀ n ∈ ({5, 7, 8, 9, 14, 15, 16, 20, 24, 28, 30, 36, 42} :
    Finset ℕ), ∃ L ∈ ({1, 2, 3, 5, 7, 31, 34, 37, 203, 301} : Finset ℕ),
      L ^ 2 < 3 ^ n.totient ∧
        ∀ p ∈ Finset.range (n + 2), TrialPrime p → Admissible n p → p ∣ L := by
  decide +kernel

end Helpers

@[expose] public section


/-- **Large Zsigmondy primes for exponents $n > 1$ outside six values.** Let $a > b$ be coprime
positive integers and let $n > 1$ with $n \notin \{2, 4, 6, 10, 12, 18\}$. Then there is a
large Zsigmondy prime for $(a, b, n)$.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 8. -/
public theorem exists_isLargeZsigmondyPrime_of_not_mem {a b n : ℕ} (hb : 0 < b) (hba : b < a)
    (hcop : a.Coprime b) (hn : 1 < n) (hn' : n ∉ ({2, 4, 6, 10, 12, 18} : Finset ℕ)) :
    ∃ p, IsLargeZsigmondyPrime a b n p
    := by
  by_contra hcon
  have hno : ∀ q, ¬ IsLargeZsigmondyPrime a b n q := fun q hq => hcon ⟨q, hq⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn'
  obtain ⟨h2, h4, h6, h10, h12, h18⟩ := hn'
  have hn3 : 3 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hΦpos : 0 < homogenizedCyclotomic n a b := by
    have h := (homogenizedCyclotomic_mem_Icc hb hba hn0).1
    have h1 : (1 : ℤ) ≤ (a : ℤ) - b := by omega
    have := one_le_pow₀ (n := n.totient) h1
    linarith
  have hcastN : ((homogenizedCyclotomic n a b).natAbs : ℤ) = homogenizedCyclotomic n a b :=
    Int.natAbs_of_nonneg hΦpos.le
  have hdvd : ∀ L, L ≠ 0 → (∀ p, p.Prime → Admissible n p → p ∣ L) →
      (homogenizedCyclotomic n a b).natAbs ∣ L := fun L hL hLp =>
    natAbs_dvd_of_forall hΦpos.ne' hL fun p hp hpΦ =>
      let h := padicValInt_eq_one_and_admissible hb hba hcop hn3 hno hp hpΦ
      ⟨h.1, hLp p hp h.2⟩
  have hle : ∀ L, L ≠ 0 →
      (∀ p ∈ Finset.range (n + 2), TrialPrime p → Admissible n p → p ∣ L) →
      homogenizedCyclotomic n a b ≤ L := fun L hL hLp => by
    have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hL) (hdvd L hL fun p hp hadm =>
      hLp p (Finset.mem_range.mpr (by have := le_succ_of_admissible hn3 hadm; omega))
        (trialPrime_of_prime hp) hadm)
    have : ((homogenizedCyclotomic n a b).natAbs : ℤ) ≤ L := by exact_mod_cast h
    linarith
  have hlow := three_pow_totient_le_sq (by omega) hb hba (n := n)
  have hcrude : homogenizedCyclotomic n a b ≤ ((n * (n + 1) : ℕ) : ℤ) := by
    have h := Nat.le_of_dvd (by positivity) (hdvd _ (by positivity) fun p _ hadm =>
      dvd_mul_succ_of_admissible hn3 hadm)
    have : ((homogenizedCyclotomic n a b).natAbs : ℤ) ≤ ((n * (n + 1) : ℕ) : ℤ) := by
      exact_mod_cast h
    linarith
  have hcrude_sq : (3 : ℤ) ^ n.totient ≤ ((n * (n + 1) : ℕ) : ℤ) ^ 2 :=
    hlow.trans (pow_le_pow_left₀ hΦpos.le hcrude 2)
  have hba' : (b : ℤ) < a := by exact_mod_cast hba
  have hb1 : (1 : ℤ) ≤ b := by exact_mod_cast hb
  rcases eq_or_ne n 3 with rfl | hn3'
  · have hΦ3 : homogenizedCyclotomic 3 a b ≤ 3 := by
      have := hle 3 (by norm_num) (by decide +kernel)
      exact_mod_cast this
    have hid := (homogenizedCyclotomic_prime_mul (n := 1) Nat.prime_three one_pos
      (a : ℤ) (b : ℤ)).2 (by norm_num)
    simp only [mul_one, homogenizedCyclotomic_one] at hid
    have hpos : (0 : ℤ) < (a : ℤ) ^ 2 + a * b + b ^ 2 - 3 := by nlinarith
    nlinarith [mul_pos (sub_pos.mpr hba') hpos,
      mul_nonneg (sub_nonneg.mpr hΦ3) (sub_nonneg.mpr hba'.le)]
  rcases eq_or_ne n 22 with rfl | hn22
  · have hΦ22 : homogenizedCyclotomic 22 a b ≤ 253 := by
      have := hle 253 (by norm_num) (by decide +kernel)
      exact_mod_cast this
    have h1 := (homogenizedCyclotomic_prime_mul (n := 11) Nat.prime_two (by norm_num)
      (a : ℤ) (b : ℤ)).2 (by norm_num)
    have h2 := (homogenizedCyclotomic_prime_mul (n := 1) (by norm_num : Nat.Prime 11) one_pos
      (a : ℤ) (b : ℤ)).2 (by norm_num)
    have h3 := (homogenizedCyclotomic_prime_mul (n := 1) (by norm_num : Nat.Prime 11) one_pos
      ((a : ℤ) ^ 2) ((b : ℤ) ^ 2)).2 (by norm_num)
    simp only [mul_one, homogenizedCyclotomic_one] at h2 h3
    rw [show 2 * 11 = 22 by norm_num] at h1
    have hX : homogenizedCyclotomic 11 (a : ℤ) (b : ℤ) * ((a : ℤ) - b) ≠ 0 := by
      rw [h2]
      have : (b : ℤ) ^ 11 < (a : ℤ) ^ 11 := pow_lt_pow_left₀ hba' (by positivity) (by norm_num)
      linarith
    have hmul : homogenizedCyclotomic 22 (a : ℤ) (b : ℤ) * ((a : ℤ) + b) *
        (homogenizedCyclotomic 11 (a : ℤ) (b : ℤ) * ((a : ℤ) - b)) =
        ((a : ℤ) ^ 11 + (b : ℤ) ^ 11) *
          (homogenizedCyclotomic 11 (a : ℤ) (b : ℤ) * ((a : ℤ) - b)) := by
      calc homogenizedCyclotomic 22 (a : ℤ) (b : ℤ) * ((a : ℤ) + b) *
            (homogenizedCyclotomic 11 (a : ℤ) (b : ℤ) * ((a : ℤ) - b)) =
            homogenizedCyclotomic 22 (a : ℤ) (b : ℤ) * homogenizedCyclotomic 11 (a : ℤ) (b : ℤ) *
              ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) := by ring
        _ = ((a : ℤ) ^ 2) ^ 11 - ((b : ℤ) ^ 2) ^ 11 := by rw [h1, h3]
        _ = ((a : ℤ) ^ 11 + (b : ℤ) ^ 11) * ((a : ℤ) ^ 11 - (b : ℤ) ^ 11) := by ring
        _ = _ := by rw [h2]
    have hid := mul_right_cancel₀ hX hmul
    have ha2 : (2 : ℤ) ≤ a := by linarith
    have ha10 : (2 : ℤ) ^ 10 ≤ (a : ℤ) ^ 10 := pow_le_pow_left₀ (by norm_num) ha2 10
    have ha11 : (1024 : ℤ) * a ≤ (a : ℤ) ^ 11 := by
      have e : (a : ℤ) ^ 11 = a * a ^ 10 := by ring
      rw [e]
      nlinarith
    have hb11 : (0 : ℤ) ≤ (b : ℤ) ^ 11 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hΦ22 (by positivity : (0 : ℤ) ≤ (a : ℤ) + b)]
  have hcube := two_mul_sq_le_nine_mul_totient_cube n
  by_cases hφ : 21 ≤ n.totient
  · have h81 := eighty_one_mul_pow_six_lt hφ
    have h1 : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
    have h2 : (n * (n + 1)) ^ 2 ≤ (9 * n.totient ^ 3) ^ 2 :=
      Nat.pow_le_pow_left (h1.trans hcube) 2
    have e : (9 * n.totient ^ 3) ^ 2 = 81 * n.totient ^ 6 := by ring
    rw [e] at h2
    have h3 : 3 ^ n.totient ≤ (n * (n + 1)) ^ 2 := by exact_mod_cast hcrude_sq
    omega
  · have hn190 : n < 190 := by
      by_contra h
      have h1 : n.totient ^ 3 ≤ 20 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h2 : 190 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    rcases small_crude n (Finset.mem_range.mpr hn190) with hE | hlt
    · have hmem : n ∈ ({5, 7, 8, 9, 14, 15, 16, 20, 24, 28, 30, 36, 42} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hE ⊢
        omega
      obtain ⟨L, hLmem, hL2, hLdvd⟩ := small_special n hmem
      have hL0 : L ≠ 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hLmem
        omega
      have hΦL := hle L hL0 hLdvd
      have hL2' : ((L ^ 2 : ℕ) : ℤ) < ((3 ^ n.totient : ℕ) : ℤ) := by exact_mod_cast hL2
      push_cast at hL2'
      nlinarith
    · have h3 : 3 ^ n.totient ≤ (n * (n + 1)) ^ 2 := by exact_mod_cast hcrude_sq
      omega

end

end MetaMathlibExt
