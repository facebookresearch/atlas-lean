/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RankDistances
public import MathlibExt.Combinatorics.Enumerative.PermutationInversions
public import MathlibExt.Probability.Statistics.PermutationMoments
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic

/-!
# The rank correlations of a random ranking: Kendall's and Spearman's means and variances

A judge ranks $n$ answers that people have ranked too. How much agreement can the judge reach by
chance? Compare a ranking $\pi$ drawn uniformly among the $n!$ orders of $n$ items with the fixed
order. Kendall's distance $D$ counts the pairs of items in opposite orders, and Kendall's
coefficient is $\tau = 1 - 4D/(n(n - 1))$ for $n \ge 2$. Spearman's sum $S = \sum_i (\pi(i) - i)^2$
adds the squared displacements, and Spearman's coefficient is $\rho = 1 - 6S/(n(n^2 - 1))$ for
$n \ge 2$. For $n \ge 2$ both coefficients have mean $0$. For $10$ items the standard deviation of
$\tau$ is about $0.25$ and that of $\rho$ is $1/3$, so a threshold of $0.5$ is about $2$ standard
deviations above the mean for $\tau$ and $1.5$ for $\rho$ (tests). The variance of a statistic is
the mean of its square minus the square of its mean, under the uniform law on the $n!$ orders.

* `expect_kendallTau`: for a ranking drawn uniformly among the $n!$ orders of $n$ items, Kendall's
  distance to the fixed order has mean $n(n - 1)/4$, and for $n \ge 2$ Kendall's coefficient has
  mean $0$.
* `variance_kendallTau`: for such a ranking, Kendall's distance has variance $n(n - 1)(2n + 5)/72$,
  and for $n \ge 2$ Kendall's coefficient has variance $2(2n + 5)/(9n(n - 1))$.
* `expect_sum_sq`: for such a ranking, Spearman's sum $S$ has mean $n(n^2 - 1)/6$, and for $n \ge 2$
  Spearman's coefficient has mean $0$.
* `variance_sum_sq`: for such a ranking, $S$ has variance $n^2 (n - 1)(n + 1)^2/36$, and for
  $n \ge 2$ Spearman's coefficient has variance $1/(n - 1)$.

**Reading.** For $3$ items Kendall's distance has variance $11/12$. For $10$ items Kendall's
coefficient has variance $5/81$, with a standard deviation between $0.24$ and $0.25$, and Spearman's
coefficient has variance $1/9$, with standard deviation $1/3$ (tests).

## References

* M. G. Kendall, *A new measure of rank correlation*, Biometrika 30 (1938).
* H. Hotelling and M. R. Pabst, *Rank correlation and tests of significance involving no assumption
  of normality*, Annals of Mathematical Statistics 7 (1936).
-/

@[expose] public section

namespace MetaMathlibExt.RankCorrelationRandomRanking

open Finset MetaMathlibExt
open scoped BigOperators

-- The mean of an affine function of a statistic.
private lemma expect_affine {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ℝ) (f : ι → ℝ) :
    𝔼 i, (a + b * f i) = a + b * 𝔼 i, f i := by
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]

-- The variance of an affine function of a statistic.
private lemma var_affine {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ℝ) (f : ι → ℝ) :
    𝔼 i, (a + b * f i) ^ 2 - (𝔼 i, (a + b * f i)) ^ 2 =
      b ^ 2 * (𝔼 i, f i ^ 2 - (𝔼 i, f i) ^ 2) := by
  have h : ∀ i, (a + b * f i) ^ 2 = a ^ 2 + ((2 * a * b) * f i + b ^ 2 * f i ^ 2) :=
    fun i => by ring
  have h1 : 𝔼 i, (a + b * f i) ^ 2 = a ^ 2 + 2 * a * b * 𝔼 i, f i + b ^ 2 * 𝔼 i, f i ^ 2 := by
    simp_rw [h, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect, add_assoc]
  rw [h1, expect_affine]
  ring

open Polynomial in
-- The value, first and second derivative at `1` of a sum of powers of `X`.
private lemma eval_sum_X_pow {ι : Type*} (s : Finset ι) (m : ι → ℕ) :
    (∑ i ∈ s, (X : ℝ[X]) ^ m i).eval 1 = s.card ∧
    (derivative (∑ i ∈ s, (X : ℝ[X]) ^ m i)).eval 1 = ∑ i ∈ s, (m i : ℝ) ∧
    (derivative (derivative (∑ i ∈ s, (X : ℝ[X]) ^ m i))).eval 1 =
      ∑ i ∈ s, (m i : ℝ) * ((m i - 1 : ℕ) : ℝ) := by
  refine ⟨by simp [eval_finsetSum], by simp [eval_finsetSum, derivative_X_pow], ?_⟩
  simp [eval_finsetSum, derivative_X_pow]

open Polynomial in
-- The product rule at `1` for the value, first and second derivative.
private lemma eval_mul_derivs (f g : ℝ[X]) :
    (derivative (f * g)).eval 1 =
      (derivative f).eval 1 * g.eval 1 + f.eval 1 * (derivative g).eval 1 ∧
    (derivative (derivative (f * g))).eval 1 =
      (derivative (derivative f)).eval 1 * g.eval 1 +
        2 * ((derivative f).eval 1 * (derivative g).eval 1) +
        f.eval 1 * (derivative (derivative g)).eval 1 := by
  refine ⟨by simp [derivative_mul], ?_⟩
  simp only [derivative_mul, derivative_add, eval_add, eval_mul]
  ring

-- The sums of `i` and `i (i - 1)` over `i < k + 1`.
private lemma sum_range_id (k : ℕ) :
    ∑ i ∈ range (k + 1), (i : ℝ) = k * (k + 1) / 2 ∧
      ∑ i ∈ range (k + 1), (i : ℝ) * ((i - 1 : ℕ) : ℝ) = (k + 1) * k * (k - 1) / 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ (fun i => (i : ℝ) * _), ih.1, ih.2]
    simp only [Nat.add_sub_cancel]
    push_cast
    constructor <;> ring

open Polynomial in
-- The value and the derivatives at `1` of the product `∏_{k < n} (1 + X + ⋯ + X^k)`.
private lemma eval_prod (n : ℕ) :
    (∏ k ∈ range n, ∑ i ∈ range (k + 1), (X : ℝ[X]) ^ i).eval 1 = n.factorial ∧
    (derivative (∏ k ∈ range n, ∑ i ∈ range (k + 1), (X : ℝ[X]) ^ i)).eval 1 =
      n.factorial * ((n : ℝ) * (n - 1) / 4) ∧
    (derivative (derivative (∏ k ∈ range n, ∑ i ∈ range (k + 1), (X : ℝ[X]) ^ i))).eval 1 =
      n.factorial * (((n : ℝ) * (n - 1) / 4) ^ 2 + (n : ℝ) * (n - 1) * (2 * n + 5) / 72 -
        (n : ℝ) * (n - 1) / 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := eval_sum_X_pow (range (n + 1)) id
    simp only [id, card_range] at h0 h1 h2
    rw [(sum_range_id n).1] at h1
    rw [(sum_range_id n).2] at h2
    rw [prod_range_succ]
    obtain ⟨d1, d2⟩ := eval_mul_derivs (∏ k ∈ range n, ∑ i ∈ range (k + 1), (X : ℝ[X]) ^ i)
      (∑ i ∈ range (n + 1), (X : ℝ[X]) ^ i)
    refine ⟨?_, ?_, ?_⟩
    · rw [eval_mul, ih.1, h0, Nat.factorial_succ]
      push_cast
      ring
    · rw [d1, ih.1, ih.2.1, h0, h1, Nat.factorial_succ]
      push_cast
      ring
    · rw [d2, ih.1, ih.2.1, ih.2.2, h0, h1, h2, Nat.factorial_succ]
      push_cast
      ring

open Polynomial in
-- The sums over the permutations of the number of inversions and of its square.
private lemma sum_permInversionCount (n : ℕ) :
    ∑ π : Equiv.Perm (Fin n), (permInversionCount π : ℝ) =
      n.factorial * ((n : ℝ) * (n - 1) / 4) ∧
    ∑ π : Equiv.Perm (Fin n), (permInversionCount π : ℝ) ^ 2 =
      n.factorial * (((n : ℝ) * (n - 1) / 4) ^ 2 + (n : ℝ) * (n - 1) * (2 * n + 5) / 72) := by
  have hmap := congrArg (Polynomial.map (Nat.castRingHom ℝ)) (sum_X_pow_permInversionCount n)
  simp only [Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_X]
    at hmap
  obtain ⟨-, g1, g2⟩ := eval_sum_X_pow (univ : Finset (Equiv.Perm (Fin n))) permInversionCount
  obtain ⟨-, p1, p2⟩ := eval_prod n
  rw [hmap] at g1 g2
  refine ⟨by rw [← g1, p1], ?_⟩
  have hsq : ∀ π : Equiv.Perm (Fin n), (permInversionCount π : ℝ) ^ 2 =
      (permInversionCount π : ℝ) * ((permInversionCount π - 1 : ℕ) : ℝ) +
        (permInversionCount π : ℝ) := by
    intro π
    rcases Nat.eq_zero_or_pos (permInversionCount π) with h | h
    · simp [h]
    · rw [Nat.cast_sub h]
      push_cast
      ring
  rw [sum_congr rfl fun π _ => hsq π, sum_add_distrib, ← g2, ← g1, p1, p2]
  ring

-- The mean number of inversions, from `main`'s `expectENN_permInversionCount_toReal`.
private lemma expect_permInversionCount (n : ℕ) :
    𝔼 π : Equiv.Perm (Fin n), (permInversionCount π : ℝ) = (n : ℝ) * (n - 1) / 4 := by
  have h := expectENN_permInversionCount_toReal (n := n)
  rw [PMF.expectENN_uniformOfFintype, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum fun _ _ => ENNReal.natCast_ne_top _] at h
  simp only [ENNReal.toReal_natCast] at h
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  exact h

-- The mean and the second moment of Kendall's distance.
private lemma expect_kendallTau_sq (n : ℕ) :
    𝔼 π : Equiv.Perm (Fin n), (kendallTau π 1 : ℝ) = (n : ℝ) * (n - 1) / 4 ∧
    𝔼 π : Equiv.Perm (Fin n), (kendallTau π 1 : ℝ) ^ 2 =
      ((n : ℝ) * (n - 1) / 4) ^ 2 + (n : ℝ) * (n - 1) * (2 * n + 5) / 72 := by
  simp only [kendallTau_one_eq]
  refine ⟨expect_permInversionCount n, ?_⟩
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_perm, Fintype.card_fin,
    (sum_permInversionCount n).2]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- **For a ranking drawn uniformly among the $n!$ orders of $n$ items, Kendall's distance to the
fixed order has mean $n(n - 1)/4$, and for $n \ge 2$ Kendall's coefficient has mean $0$.** Let $\pi$
be drawn uniformly among the $n!$ orders of $n$ items, and let $D$ be the number of pairs of items
in opposite orders in $\pi$ and in the fixed order. Then the mean of $D$ is $n(n - 1)/4$, for every
$n$, and for $n \ge 2$ the mean of $1 - 4D/(n(n - 1))$ is $0$.

Source: in substance, M. G. Kendall, *A new measure of rank correlation*, Biometrika 30 (1938).
Derived here: the statement in this form. -/
theorem expect_kendallTau (n : ℕ) :
    𝔼 π : Equiv.Perm (Fin n), (kendallTau π 1 : ℝ) = (n : ℝ) * (n - 1) / 4 ∧
      (2 ≤ n → 𝔼 π : Equiv.Perm (Fin n), (1 - 4 * (kendallTau π 1 : ℝ) / (n * (n - 1))) = 0) := by
  refine ⟨(expect_kendallTau_sq n).1, fun hn => ?_⟩
  have hc : (n : ℝ) * (n - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_ne_zero (by linarith) (by linarith)
  have e : ∀ π : Equiv.Perm (Fin n), 1 - 4 * (kendallTau π 1 : ℝ) / (n * (n - 1)) =
      1 + (-4 / (n * (n - 1))) * (kendallTau π 1 : ℝ) := fun π => by ring
  simp_rw [e]
  rw [expect_affine, (expect_kendallTau_sq n).1]
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- **For a ranking drawn uniformly among the $n!$ orders of $n$ items, Kendall's distance to the
fixed order has variance $n(n - 1)(2n + 5)/72$, and for $n \ge 2$ Kendall's coefficient has variance
$2(2n + 5)/(9n(n - 1))$.** Let $\pi$ be drawn uniformly among the $n!$ orders of $n$ items, and let
$D$ be the number of pairs of items in opposite orders in $\pi$ and in the fixed order. Then the
mean of $D^2$ minus the square of the mean of $D$ is $n(n - 1)(2n + 5)/72$, for every $n$, and for
$n \ge 2$ the same holds for $1 - 4D/(n(n - 1))$ with the value $2(2n + 5)/(9n(n - 1))$.

Source: in substance, M. G. Kendall, *A new measure of rank correlation*, Biometrika 30 (1938).
Derived here: the statement in this form. -/
theorem variance_kendallTau (n : ℕ) :
    𝔼 π : Equiv.Perm (Fin n), (kendallTau π 1 : ℝ) ^ 2 -
        (𝔼 π : Equiv.Perm (Fin n), (kendallTau π 1 : ℝ)) ^ 2 =
      (n : ℝ) * (n - 1) * (2 * n + 5) / 72 ∧
    (2 ≤ n → 𝔼 π : Equiv.Perm (Fin n), (1 - 4 * (kendallTau π 1 : ℝ) / (n * (n - 1))) ^ 2 -
        (𝔼 π : Equiv.Perm (Fin n), (1 - 4 * (kendallTau π 1 : ℝ) / (n * (n - 1)))) ^ 2 =
      2 * (2 * (n : ℝ) + 5) / (9 * n * (n - 1))) := by
  have hv : 𝔼 π : Equiv.Perm (Fin n), (kendallTau π 1 : ℝ) ^ 2 -
      (𝔼 π : Equiv.Perm (Fin n), (kendallTau π 1 : ℝ)) ^ 2 =
        (n : ℝ) * (n - 1) * (2 * n + 5) / 72 := by
    rw [(expect_kendallTau_sq n).1, (expect_kendallTau_sq n).2]
    ring
  refine ⟨hv, fun hn => ?_⟩
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (n : ℝ) * (n - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have e : ∀ π : Equiv.Perm (Fin n), 1 - 4 * (kendallTau π 1 : ℝ) / (n * (n - 1)) =
      1 + (-4 / (n * (n - 1))) * (kendallTau π 1 : ℝ) := fun π => by ring
  simp_rw [e]
  rw [var_affine, hv]
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  field_simp
  ring

-- The centered ranks `i - (n - 1)/2`.
private noncomputable def centered (n : ℕ) (i : Fin n) : ℝ := (i : ℕ) - ((n : ℝ) - 1) / 2

-- The centered ranks sum to `0`, and their squares sum to `n (n^2 - 1)/12`.
private lemma centered_sums (n : ℕ) :
    ∑ i, centered n i = 0 ∧ ∑ i, centered n i ^ 2 = (n : ℝ) * (n ^ 2 - 1) / 12 := by
  have hs : ∀ m : ℕ, ∑ i ∈ range m, (i : ℝ) = m * (m - 1) / 2 ∧
      ∑ i ∈ range m, (i : ℝ) ^ 2 = m * (m - 1) * (2 * m - 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ (fun i => (i : ℝ) ^ 2), ih.1, ih.2]
      push_cast
      constructor <;> ring
  simp only [centered]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) - ((n : ℝ) - 1) / 2),
    Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) - ((n : ℝ) - 1) / 2) ^ 2)]
  have e : ∀ i : ℕ, ((i : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 =
      (i : ℝ) ^ 2 + (-(n - 1)) * (i : ℝ) + ((n - 1) / 2) ^ 2 := fun i => by ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    (hs n).1, (hs n).2]
  constructor <;> ring

-- Spearman's sum of squares in terms of `main`'s `beta` of the centered ranks.
private lemma sum_sq_eq (n : ℕ) (π : Equiv.Perm (Fin n)) :
    ∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2 =
      2 * ((n : ℝ) * (n ^ 2 - 1) / 12) -
        2 * n * MathlibExt.Probability.Statistics.PermutationMoments.beta (centered n)
          (centered n) π := by
  have hd : ∀ i, ((π i : ℕ) : ℝ) - (i : ℕ) = centered n (π i) - centered n i := fun i => by
    simp [centered]
  have hb : (n : ℝ) * MathlibExt.Probability.Statistics.PermutationMoments.beta (centered n)
      (centered n) π = ∑ i, centered n i * centered n (π i) := by
    rw [MathlibExt.Probability.Statistics.PermutationMoments.beta,
      Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp
    · field_simp
  have hperm : ∑ i, centered n (π i) ^ 2 = ∑ i, centered n i ^ 2 :=
    Equiv.sum_comp π (fun i => centered n i ^ 2)
  simp_rw [hd]
  have e : ∀ i, (centered n (π i) - centered n i) ^ 2 =
      centered n (π i) ^ 2 + centered n i ^ 2 - 2 * (centered n i * centered n (π i)) :=
    fun i => by ring
  simp_rw [e, sum_sub_distrib, sum_add_distrib, hperm, ← mul_sum, (centered_sums n).2]
  rw [mul_assoc, hb]
  ring

-- Spearman's sum of squares is an affine function of `beta`.
private lemma sum_sq_affine (n : ℕ) (π : Equiv.Perm (Fin n)) :
    ∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2 =
      2 * ((n : ℝ) * (n ^ 2 - 1) / 12) + (-2 * n) *
        MathlibExt.Probability.Statistics.PermutationMoments.beta (centered n) (centered n) π := by
  rw [sum_sq_eq]
  ring

-- The mean of Spearman's sum of squares, every `n`.
private lemma expect_S (n : ℕ) :
    𝔼 π : Equiv.Perm (Fin n), ∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2 = (n : ℝ) * (n ^ 2 - 1) / 6 := by
  simp_rw [sum_sq_affine n]
  rw [expect_affine, MathlibExt.Probability.Statistics.PermutationMoments.expect_beta _ _
    (centered_sums n).1]
  ring

-- The variance of Spearman's sum of squares, every `n`.
private lemma variance_S (n : ℕ) :
    𝔼 π : Equiv.Perm (Fin n), (∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2 : ℝ) ^ 2 -
        (𝔼 π : Equiv.Perm (Fin n), ∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2) ^ 2 =
      (n : ℝ) ^ 2 * (n - 1) * (n + 1) ^ 2 / 36 := by
  rcases lt_or_ge n 2 with hn | hn
  · have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
    have hS0 : ∀ π : Equiv.Perm (Fin n), ∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2 = 0 := by
      intro π
      refine sum_eq_zero fun i _ => ?_
      rw [Subsingleton.elim (π i) i, sub_self]
      ring
    simp only [hS0]
    interval_cases n <;> simp
  · simp_rw [sum_sq_affine n]
    rw [var_affine]
    have hz := (centered_sums n).1
    have hm := MathlibExt.Probability.Statistics.PermutationMoments.expect_beta_mul hn
      (centered n) (centered n) (centered n) hz hz
    have he := MathlibExt.Probability.Statistics.PermutationMoments.expect_beta (centered n)
      (centered n) hz
    have hc : MathlibExt.Probability.Statistics.PermutationMoments.cross (centered n)
        (centered n) = ((n : ℝ) ^ 2 - 1) / 12 := by
      rw [MathlibExt.Probability.Statistics.PermutationMoments.cross,
        Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      simp_rw [← sq]
      rw [(centered_sums n).2]
      have : (n : ℝ) ≠ 0 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      field_simp
    simp_rw [sq (MathlibExt.Probability.Statistics.PermutationMoments.beta _ _ _)]
    rw [hm, he, hc]
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring

/-- **For a ranking drawn uniformly among the $n!$ orders of $n$ items, Spearman's sum
$S = \sum_i (\pi(i) - i)^2$ has mean $n(n^2 - 1)/6$, and for $n \ge 2$ Spearman's coefficient has
mean $0$.** Let $\pi$ be drawn uniformly among the $n!$ orders of the items $0, \dots, n - 1$, and
let $S = \sum_i (\pi(i) - i)^2$. Then the mean of $S$ is $n(n^2 - 1)/6$, for every $n$, and for
$n \ge 2$ the mean of $1 - 6S/(n(n^2 - 1))$ is $0$.

Source: in substance, H. Hotelling and M. R. Pabst, *Rank correlation and tests of significance
involving no assumption of normality*, Annals of Mathematical Statistics 7 (1936). Derived here: the
statement in this form. -/
theorem expect_sum_sq (n : ℕ) :
    𝔼 π : Equiv.Perm (Fin n), ∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2 = (n : ℝ) * (n ^ 2 - 1) / 6 ∧
      (2 ≤ n → 𝔼 π : Equiv.Perm (Fin n),
        (1 - 6 * (∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2) / (n * (n ^ 2 - 1))) = 0) := by
  refine ⟨expect_S n, fun hn => ?_⟩
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (n : ℝ) * (n ^ 2 - 1) ≠ 0 := mul_ne_zero (by linarith) (by nlinarith)
  have e : ∀ π : Equiv.Perm (Fin n),
      1 - 6 * (∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2) / (n * (n ^ 2 - 1)) =
        1 + (-6 / (n * (n ^ 2 - 1))) * ∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2 := fun π => by ring
  simp_rw [e]
  rw [expect_affine, expect_S]
  have hq : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- **For a ranking drawn uniformly among the $n!$ orders of $n$ items, Spearman's sum
$S = \sum_i (\pi(i) - i)^2$ has variance $n^2 (n - 1)(n + 1)^2/36$, and for $n \ge 2$ Spearman's
coefficient has variance $1/(n - 1)$.** Let $\pi$ be drawn uniformly among the $n!$ orders of the
items $0, \dots, n - 1$, and let $S = \sum_i (\pi(i) - i)^2$. Then the mean of $S^2$ minus the
square of the mean of $S$ is $n^2 (n - 1)(n + 1)^2/36$, for every $n$, and for $n \ge 2$ the same
holds for $1 - 6S/(n(n^2 - 1))$ with the value $1/(n - 1)$.

Source: in substance, H. Hotelling and M. R. Pabst, *Rank correlation and tests of significance
involving no assumption of normality*, Annals of Mathematical Statistics 7 (1936). Derived here: the
statement in this form. -/
theorem variance_sum_sq (n : ℕ) :
    𝔼 π : Equiv.Perm (Fin n), (∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2 : ℝ) ^ 2 -
        (𝔼 π : Equiv.Perm (Fin n), ∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2) ^ 2 =
      (n : ℝ) ^ 2 * (n - 1) * (n + 1) ^ 2 / 36 ∧
    (2 ≤ n → 𝔼 π : Equiv.Perm (Fin n),
        (1 - 6 * (∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2) / (n * (n ^ 2 - 1))) ^ 2 -
        (𝔼 π : Equiv.Perm (Fin n),
          (1 - 6 * (∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2) / (n * (n ^ 2 - 1)))) ^ 2 =
      1 / ((n : ℝ) - 1)) := by
  refine ⟨variance_S n, fun hn => ?_⟩
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hp : (n : ℝ) + 1 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have e : ∀ π : Equiv.Perm (Fin n),
      1 - 6 * (∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2) / (n * (n ^ 2 - 1)) =
        1 + (-6 / (n * (n ^ 2 - 1))) * ∑ i, (((π i : ℕ) : ℝ) - (i : ℕ)) ^ 2 := fun π => by ring
  simp_rw [e]
  rw [var_affine, variance_S]
  have hq : (n : ℝ) ^ 2 - 1 = (n - 1) * (n + 1) := by ring
  rw [hq]
  field_simp
  ring

end MetaMathlibExt.RankCorrelationRandomRanking
