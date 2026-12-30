/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.Combinatorics.Enumerative.WardGeneralizedBinomial
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Data.Nat.Factorization.Basic

private theorem divisors_eq_filter_Icc (i t : Nat) (h1i : 1 ≤ i) (hit : i ≤ t) :
    Nat.divisors i = (Finset.Icc 1 t).filter (fun d => d ∣ i) := by
  ext d
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro hd
    exact ⟨⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans hit⟩, (Nat.mem_divisors.mp hd).1⟩
  · exact fun hd => Nat.mem_divisors.mpr ⟨hd.2, Nat.one_le_iff_ne_zero.mp h1i⟩

private theorem ffact_eq (s f : Nat → Int)
    (hf : ∀ k, 0 < k → f k = ∏ d ∈ Nat.divisors k, s d) (t : Nat) :
    (∏ i ∈ Finset.Icc 1 t, f i) = ∏ b ∈ Finset.Icc 1 t, s b ^ (t / b) := by
  have step1 : (∏ i ∈ Finset.Icc 1 t, f i)
      = ∏ i ∈ Finset.Icc 1 t, ∏ b ∈ Finset.Icc 1 t, (if b ∣ i then s b else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_Icc] at hi
    rw [hf i (by omega)]
    rw [divisors_eq_filter_Icc i t hi.1 hi.2]
    rw [Finset.prod_filter]
  rw [step1]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro b _
  rw [← Finset.prod_filter, Finset.prod_const,
    show Finset.Icc 1 t = Finset.Ioc 0 t from Finset.Icc_add_one_left_eq_Ioc 0 t,
    Nat.Ioc_filter_dvd_card_eq_div]

private theorem carry_eq (n m b : Nat) (hb : 0 < b) :
    (n + m) / b = n / b + m / b + (n % b + m % b) / b := by
  have hn : b * (n / b) + n % b = n := Nat.div_add_mod n b
  have hm : b * (m / b) + m % b = m := Nat.div_add_mod m b
  have h : n + m = b * (n / b + m / b) + (n % b + m % b) := by
    calc n + m = (b * (n / b) + n % b) + (b * (m / b) + m % b) := by rw [hn, hm]
    _ = b * (n / b + m / b) + (n % b + m % b) := by ring
  conv_lhs => rw [h]
  rw [Nat.mul_add_div hb]

private theorem ffact_eq_extend (s f : Nat → Int)
    (hf : ∀ k, 0 < k → f k = ∏ d ∈ Nat.divisors k, s d) (t N : Nat) (h : t ≤ N) :
    (∏ i ∈ Finset.Icc 1 t, f i) = ∏ b ∈ Finset.Icc 1 N, s b ^ (t / b) := by
  rw [ffact_eq s f hf t]
  apply Finset.prod_subset (Finset.Icc_subset_Icc_right h)
  intro b hb1 hb2
  simp only [Finset.mem_Icc] at hb1 hb2
  have hbt : t < b := by omega
  have h0 : t / b = 0 := Nat.div_eq_of_lt hbt
  rw [h0, pow_zero]

/-- For `f k = ∏ d ∣ k, s d` at every `k > 0` and `t ≤ N`, the product `∏_{i=1}^{t} f i`,
cast to `ℚ`, equals `∏_{b=1}^{N} (s b : ℚ) ^ (t / b)`. -/
private theorem ffact_cast_extend (s f : Nat → Int)
    (hf : ∀ k, 0 < k → f k = ∏ d ∈ Nat.divisors k, s d) (t N : Nat) (h : t ≤ N) :
    ((∏ i ∈ Finset.Icc 1 t, f i : Int) : ℚ) = ∏ b ∈ Finset.Icc 1 N, (s b : ℚ) ^ (t / b) := by
  rw [ffact_eq_extend s f hf t N h]; push_cast; rfl

@[expose] public section
namespace MetaMathlibExt

/-- **Ward's identity with hypotheses at positive indices.** Let
$s, f : \mathbb{N} \to \mathbb{Z}$ satisfy $s(b) \ne 0$ for every $b \ge 1$ and
$f(k) = \prod_{d \mid k} s(d)$ for every $k \ge 1$, the product running over the positive
divisors of $k$. Write $f!(t) = \prod_{i=1}^{t} f(i)$. Let $n$ and $m$ be natural numbers, and
let $\binom{n+m}{n}_s$ be the Ward generalized binomial coefficient of $s$ at $n$ and $m$. Then
the identity

$$\frac{f!(n+m)}{f!(n) \, f!(m)} = \binom{n+m}{n}_s$$

holds in $\mathbb{Q}$. -/
theorem ward_sbinomial_carry_product_general
    (s : ℕ → ℤ) (hs : ∀ b, 0 < b → s b ≠ 0)
    (f : ℕ → ℤ) (hf : ∀ k, 0 < k → f k = ∏ d ∈ Nat.divisors k, s d)
    (n m : ℕ) :
    ((∏ i ∈ Finset.Icc 1 (n + m), f i : ℤ) : ℚ) /
        (((∏ i ∈ Finset.Icc 1 n, f i : ℤ) : ℚ) * ((∏ i ∈ Finset.Icc 1 m, f i : ℤ) : ℚ)) =
      ((wardGeneralizedBinomialCoefficient s n m : ℤ) : ℚ) := by
  have cN := ffact_cast_extend s f hf (n + m) (n + m) le_rfl
  have c1 := ffact_cast_extend s f hf n (n + m) (Nat.le_add_right n m)
  have c2 := ffact_cast_extend s f hf m (n + m) (Nat.le_add_left m n)
  rw [cN, c1, c2, wardGeneralizedBinomialCoefficient_eq_prod_Icc, Int.cast_prod]
  simp only [Int.cast_pow]
  have hstep : (∏ b ∈ Finset.Icc 1 (n + m), (s b : ℚ) ^ ((n + m) / b)) /
      ((∏ b ∈ Finset.Icc 1 (n + m), (s b : ℚ) ^ (n / b)) *
       (∏ b ∈ Finset.Icc 1 (n + m), (s b : ℚ) ^ (m / b))) =
      ∏ b ∈ Finset.Icc 1 (n + m), (s b : ℚ) ^ ((n % b + m % b) / b) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro b hb
    simp only [Finset.mem_Icc] at hb
    have hbpos : 0 < b := by omega
    have hsQ : (s b : ℚ) ≠ 0 := by exact_mod_cast hs b hbpos
    have hcarry : (n + m) / b = n / b + m / b + (n % b + m % b) / b := carry_eq n m b hbpos
    have hne1 : (s b : ℚ) ^ (n / b) ≠ 0 := pow_ne_zero _ hsQ
    have hne2 : (s b : ℚ) ^ (m / b) ≠ 0 := pow_ne_zero _ hsQ
    have hne : (s b : ℚ) ^ (n / b) * (s b : ℚ) ^ (m / b) ≠ 0 := mul_ne_zero hne1 hne2
    have h1 : (s b : ℚ) ^ ((n + m) / b) / ((s b : ℚ) ^ (n / b) * (s b : ℚ) ^ (m / b))
        = (s b : ℚ) ^ ((n % b + m % b) / b) := by
      rw [hcarry, pow_add, pow_add, mul_div_cancel_left₀ _ hne]
    exact h1
  rw [hstep]
  symm
  apply Finset.prod_subset (Finset.Icc_subset_Icc_left (by omega : 1 ≤ 2))
  intro b hb1 hb2
  simp only [Finset.mem_Icc] at hb1 hb2
  have hb1' : b = 1 := by omega
  subst hb1'
  simp [Nat.mod_one]

/-- **Ward's identity for generalized binomial coefficients.** Let
$s, f : \mathbb{N} \to \mathbb{Z}$ satisfy $s(b) \ne 0$ for every natural number $b$ and
$f(k) = \prod_{d \mid k} s(d)$ for every natural number $k$, the product running over the
positive divisors of $k$ (empty for $k = 0$). Write $f!(t) = \prod_{i=1}^{t} f(i)$. Then for all
natural numbers $n$ and $m$, the identity

$$\frac{f!(n+m)}{f!(n) \, f!(m)} =
\prod_{b=2}^{n+m} s(b)^{\lfloor ((n \bmod b) + (m \bmod b)) / b \rfloor}$$

holds in $\mathbb{Q}$.

The exponent $\lfloor ((n \bmod b) + (m \bmod b)) / b \rfloor$ is the carry in the ones position
when adding $n$ and $m$ in base $b$; for the classical case this recovers Kummer's carry-count
theorem.

Source: Tom Edgar and Michael Z. Spivey,
"Multiplicative Functions, Generalized Binomial Coefficients, and Generalized Catalan Numbers,"
Journal of Integer Sequences 19 (2016), Article 16.1.6,
Theorem [Ward] `thmward` (equation `wardeqn`), lines 475–482,
<https://cs.uwaterloo.ca/journals/JIS/VOL19/Edgar/edgar3.tex>;
attributed there to M. Ward.
-/
theorem ward_sbinomial_carry_product
    (s : Nat → Int) (hs : ∀ b, s b ≠ 0)
    (f : Nat → Int) (hf : ∀ k, f k = ∏ d ∈ Nat.divisors k, s d)
    (n m : Nat) :
    let fFactorial : Nat → Int := fun t => ∏ i ∈ Finset.Icc 1 t, f i;
    (fFactorial (n + m) : ℚ) / ((fFactorial n : ℚ) * (fFactorial m : ℚ)) =
      ∏ b ∈ Finset.Icc 2 (n + m), (s b : ℚ) ^ ((n % b + m % b) / b) := by
  intro fFactorial
  have h := ward_sbinomial_carry_product_general s (fun b _ => hs b) f (fun k _ => hf k) n m
  rw [wardGeneralizedBinomialCoefficient_eq_prod_Icc] at h
  simpa only [fFactorial, Int.cast_prod, Int.cast_pow] using h

end MetaMathlibExt
