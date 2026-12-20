/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GenocchiNumber
public import Mathlib.Combinatorics.Enumerative.Stirling
import MathlibExt.Combinatorics.Enumerative.GarabedianBernoulliStirling
import MathlibExt.NumberTheory.GenocchiBernoulli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Garabedian's formulas for Bernoulli and Genocchi numbers

Garabedian's formula expresses $G_n$ via the Stirling numbers of the second kind
$S(n,k)$, including $n = 0$. For $n ≥ 1$, the Stirling recurrence gives the
formula of Bensaci, Boumahdi, and Khaldi for $G_n/n$ in terms of $S(n-1,j)$.

## References

* H. L. Garabedian, *A new formula for the Bernoulli numbers*, Bulletin of the
  American Mathematical Society 46 (1940), pp. 531–533.
  https://doi.org/10.1090/S0002-9904-1940-07255-6
* Schehrazade Zerroukhat and Laala Khaldi, *A Note on Explicit Formulas for
  Bernoulli and Genocchi Numbers*, Journal of Integer Sequences 28 (2025),
  Article 25.6.7, p. 5, equations (18) and (20).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Zerroukhat/zerrou3.pdf
* Fatima Zohra Bensaci, Rachid Boumahdi, and Laala Khaldi,
  *Finite Sums Involving Fibonacci and Lucas Numbers*, Journal of Integer
  Sequences 27 (2024), Article 24.7.2, Theorem 22, p. 10, equation (22).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Boumahdi/boumahdi12.pdf
-/

@[expose] public section

open scoped BigOperators

namespace MetaMathlibExt

section

/-- **Garabedian's formula for the Genocchi numbers, including $n = 0$.** For every natural
number $n$, the Genocchi number $G_n$, defined by $\sum_{m \ge 0} G_m x^m / m! = 2x/(e^x + 1)$,
satisfies

$$G_n = n \sum_{k=1}^{n} \frac{(-1)^{n-k} (k-1)!\, S(n, k)}{2^{k-1}},$$

where $S(n, k)$ is the Stirling number of the second kind. At $n = 0$ both sides are $0$. -/
theorem genocchiNumber_eq_stirlingSecond_sum_general (n : ℕ) :
    genocchiNumber n =
      (n : ℚ) * ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ (n - k) * (Nat.factorial (k - 1) : ℚ) * (Nat.stirlingSecond n k : ℚ) /
          (2 : ℚ) ^ (k - 1) :=
  (genocchiNumber_eq_bernoulli n).trans (garabedian_genocchi_formula_general n)

set_option linter.unusedVariables false in
/-- **Garabedian's formula for the Genocchi numbers.** For every natural number $n \ge 1$, the
Genocchi number $G_n$, defined by $\sum_{m \ge 0} G_m x^m / m! = 2x/(e^x + 1)$, satisfies

$$G_n = n \sum_{k=1}^{n} \frac{(-1)^{n-k} (k-1)!\, S(n, k)}{2^{k-1}},$$

where $S(n, k)$ is the Stirling number of the second kind.

The identity also holds for $n = 0$, where both sides are $0$.

The formula is due to H. L. Garabedian, "A new formula for the Bernoulli numbers," Bulletin of
the American Mathematical Society 46 (1940), 531–533, DOI 10.1090/S0002-9904-1940-07255-6.

Proves `Wanted` entry `genocchiNumber_eq_stirlingSecond_sum`.

Source: Schehrazade Zerroukhat and Laala Khaldi, "A Note on Explicit Formulas
for Bernoulli and Genocchi Numbers," Journal of Integer Sequences 28 (2025),
Article 25.6.7, lines 184–194 of the official TeX:
<https://cs.uwaterloo.ca/journals/JIS/VOL28/Zerroukhat/zerrou3.tex>.
-/
@[nolint unusedArguments]
theorem genocchiNumber_eq_stirlingSecond_sum (n : ℕ)
    (hn : 1 ≤ n) :
    genocchiNumber n =
      (n : ℚ) * ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ (n - k) * (Nat.factorial (k - 1) : ℚ) * (Nat.stirlingSecond n k : ℚ) /
          (2 : ℚ) ^ (k - 1) :=
  genocchiNumber_eq_stirlingSecond_sum_general n

end

end MetaMathlibExt

namespace MathlibExt.NumberTheory.FiniteSumsFibLucasWanted

open MetaMathlibExt

/-- **Genocchi numbers via Stirling numbers of the second kind.** For every natural number
$n \ge 1$, the Genocchi number $G_n$ satisfies, in $\mathbb{Q}$,
$$
\frac{G_n}{n} = \sum_{j=0}^{n-1} (-1)^j \frac{j!}{2^j} S(n-1, j),
$$
where $S(n-1, j)$ are the Stirling numbers of the second kind.

Source: Fatima Zohra Bensaci, Rachid Boumahdi, and Laala
Khaldi, "Finite Sums Involving Fibonacci and Lucas Numbers",
Theorem 22. -/
theorem genocchiNumber_div_eq_sum (n : ℕ) (hn : 1 ≤ n) :
    genocchiNumber n / (n : ℚ) =
      ∑ j ∈ Finset.range n, (-1 : ℚ) ^ j *
        (j.factorial : ℚ) / 2 ^ j *
        (Nat.stirlingSecond (n - 1) j : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases hm : m = 0
  · subst m
    norm_num [genocchiNumber_eq_bernoulli, bernoulli_one, Finset.sum_range_succ]
  let f (j : ℕ) : ℚ :=
    (-1 : ℚ) ^ j * (j.factorial : ℚ) / 2 ^ j * (Nat.stirlingSecond m j : ℚ)
  change genocchiNumber (m + 1) / ((m + 1 : ℕ) : ℚ) = ∑ j ∈ Finset.range (m + 1), f j
  -- Neither endpoint contributes when the sum is shifted by one.
  have h0 : f 0 = 0 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simp [f]
  have hlast : f (m + 1) = 0 := by simp [f, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self m)]
  have hshift : ∑ j ∈ Finset.range (m + 1), f (j + 1) = ∑ j ∈ Finset.range (m + 1), f j := by
    calc
      ∑ j ∈ Finset.range (m + 1), f (j + 1) = ∑ j ∈ Finset.range (m + 2), f j := by
        rw [Finset.sum_range_succ' f (m + 1), h0, add_zero]
      _ = _ := by rw [Finset.sum_range_succ f (m + 1), hlast, add_zero]
  have hformula : genocchiNumber (m + 1) / ((m + 1 : ℕ) : ℚ) =
      (-1 : ℚ) ^ (m + 1) * ∑ j ∈ Finset.range (m + 1), f j := by
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [genocchiNumber_eq_stirlingSecond_sum_general, mul_comm ((m + 1 : ℕ) : ℚ),
      mul_div_cancel_right₀ _ hm1, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show Order.succ (m + 1) - 1 = m + 1 from rfl]
    calc
      _ = ∑ j ∈ Finset.range (m + 1), (-1 : ℚ) ^ m * (f j - 2 * f (j + 1)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjm : j ≤ m := by simpa using Finset.mem_range.mp hj
        have hsign : (-1 : ℚ) ^ (m - j) = (-1) ^ m * (-1) ^ j := by
          have he : Even (j + j) := ⟨j, rfl⟩
          calc
            _ = (-1) ^ (m - j) * ((-1 : ℚ) ^ j * (-1) ^ j) := by
              rw [← pow_add, he.neg_one_pow, mul_one]
            _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hjm]
        rw [Nat.add_comm 1 j, Nat.add_sub_cancel, Nat.add_sub_add_right, hsign,
          Nat.stirlingSecond_succ_succ]
        simp only [f, Nat.factorial_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, pow_succ]
        field_simp
        ring
      _ = (-1 : ℚ) ^ m * ((∑ j ∈ Finset.range (m + 1), f j) -
          2 * ∑ j ∈ Finset.range (m + 1), f (j + 1)) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = _ := by rw [hshift, pow_succ]; ring
  obtain he | ho := Nat.even_or_odd (m + 1)
  · simpa only [he.neg_one_pow, one_mul] using hformula
  · have hzero : genocchiNumber (m + 1) = 0 := by
      rw [genocchiNumber_eq_bernoulli, bernoulli_eq_zero_of_odd ho (by omega), mul_zero]
    rw [hzero, zero_div, ho.neg_one_pow, neg_one_mul] at hformula
    rw [hzero, zero_div, neg_eq_zero.mp hformula.symm]

end MathlibExt.NumberTheory.FiniteSumsFibLucasWanted
