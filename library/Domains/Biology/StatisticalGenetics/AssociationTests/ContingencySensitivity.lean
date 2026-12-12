/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sensitivities of contingency-table association statistics

Yamamoto and Shibuya compute the sensitivities, under a change of one individual, of association
statistics of a case–control GWAS with `N` alleles in each group, for releasing them with the
Laplace mechanism. This module formalizes the exact algebra behind three of them:

* `pObs` and `pObs_ratio`: the expression `P_obs(a, m) = C(N, a) C(N, m − a)/C(2N, m)`, which is the
  probability of the observed `2 × 2` allele table when the counts are admissible (`a ≤ m`,
  `a ≤ N`, `m − a ≤ N`, `m ≤ 2N`), and the algebraic ratio identity
  `P_obs(a, m) · a (a − 1)(2N − m + 1)(2N − m + 2)` equals
  `P_obs(a − 2, m − 2) · m (m − 1)(N − a + 1)(N − a + 2)`. The move `(a, m) ↦ (a − 2, m − 2)` is
  one case individual's genotype changing from two tested alleles to none, with case/control status
  and group sizes fixed; it leaves the control tested count `m − a` unchanged. `ratio_extreme`
  evaluates the ratio factor at the allelic endpoint `a = 2`, `m = N + 2` as `(N + 1)(N + 2)/2`.
  This is an endpoint evaluation, not a verified maximum: under positive genotype margins that
  pair needs every control homozygous for the tested allele and no heterozygote in the cases.
* `logb_df_two_scaling`: for a statistic whose p-value is `exp(−x/2)` (the two-degree-of-freedom
  `χ²` test), a change of the statistic from `a` to `b` gives
  `log₁₀ P(b) − log₁₀ P(a) = ½ log₁₀(e) (a − b)`. This supplies only the scaling in the source's
  `3 × 2` sensitivity, not the maximum of the raw statistic.
* `chi2_allelic_sens_lt` and `trend_sens_lt`: the source's allelic `χ²` expression `8N/(N + 2)`
  stays below `8`, and its Cochran–Armitage trend expression
  `16N(N² + 6N + 4)/((N² + 8N − 4)(N + 18))` stays below `16`; these are bounds on the source's
  expressions, not independently established sensitivities.

That these expressions are the maxima over admissible neighbouring tables, the sensitivity of the
tail Fisher p-value, the bounds for the trend-test `log₁₀ P`, the `3 × 2` multivariate
observed-table law, and the differential-privacy guarantee of the mechanism are not formalized
here and are not stated as theorems.

## References

* A. Yamamoto and T. Shibuya, "More practical differentially private publication of key statistics
  in GWAS", Bioinformatics Advances 1 (2021), vbab004: Theorem 1 (§2.1.1), Theorem 2 (§2.1.2),
  Theorem 5 (§2.2.1, Eq. (3)), Theorem 6 (Eqs. (4)–(5)) and Theorem 8 (§2.3, Eq. (6)).
-/

open Real

namespace Domains.Biology.StatisticalGenetics.AssociationTests.ContingencySensitivity

/-- The probability `P_obs(a, m) = C(N, a) C(N, m − a)/C(2N, m)` of the observed `2 × 2` allele
table with `a` case alleles among `m` copies of the tested allele and `N` alleles in each group: the
hypergeometric probability of the observed cell, not the tail Fisher p-value. It is a probability
only for admissible counts (`a ≤ m`, `a ≤ N`, `m − a ≤ N`, `m ≤ 2N`); outside them the expression
uses truncated subtraction (for instance `pObs 3 1 0 = 3`).

Source: A. Yamamoto and T. Shibuya, "More practical differentially private publication of key
statistics in GWAS", Bioinformatics Advances 1 (2021), vbab004, §2.2.1, Theorem 5, Eq. (3), and
Theorem 6, Eqs. (4)–(5). -/
noncomputable def pObs (N a m : ℕ) : ℝ :=
  (Nat.choose N a * Nat.choose N (m - a) : ℝ) / Nat.choose (2 * N) m

/-- Two steps of the binomial recursion: `C(n, k + 2)(k + 2)(k + 1) = C(n, k)(n − k)(n − k − 1)`
for `k + 2 ≤ n`.

Derived here. -/
theorem choose_two_step {n k : ℕ} (h : k + 2 ≤ n) :
    (Nat.choose n (k + 2) : ℝ) * ((k : ℝ) + 2) * ((k : ℝ) + 1) =
      (Nat.choose n k : ℝ) * ((n : ℝ) - k) * ((n : ℝ) - k - 1) := by
  have h1 := Nat.choose_succ_right_eq n (k + 1)
  have h2 := Nat.choose_succ_right_eq n k
  have c1 : ((n - (k + 1) : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by
    rw [Nat.cast_sub (by omega)]
  have e1 : (Nat.choose n (k + 2) : ℝ) * ((k : ℝ) + 2) =
      (Nat.choose n (k + 1) : ℝ) * ((n : ℝ) - k - 1) := by
    rw [← c1]; exact_mod_cast h1
  have e2 : (Nat.choose n (k + 1) : ℝ) * ((k : ℝ) + 1) = (Nat.choose n k : ℝ) * ((n : ℝ) - k) := by
    rw [← c2]; exact_mod_cast h2
  calc (Nat.choose n (k + 2) : ℝ) * ((k : ℝ) + 2) * ((k : ℝ) + 1)
      = (Nat.choose n (k + 1) : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) - k - 1) := by rw [e1]; ring
    _ = (Nat.choose n k : ℝ) * ((n : ℝ) - k) * ((n : ℝ) - k - 1) := by rw [e2]

/-- **The observed-table ratio.** When one case individual's genotype changes from two tested
alleles to none (case/control status and group sizes fixed), `(a, m)` becomes `(a − 2, m − 2)` and
the control tested count `m − a` is unchanged. Writing `a = k + 2`, `m = j + 2`,
`P_obs(a, m) · a (a − 1)(2N − m + 1)(2N − m + 2) =`
`P_obs(a − 2, m − 2) · m (m − 1)(N − a + 1)(N − a + 2)`. This is an algebraic identity under the
stated bounds; reading both sides as probabilities also needs the admissibility conditions of
`pObs`.

Derived here, from two steps of the binomial recursion in each binomial coefficient.

Source: A. Yamamoto and T. Shibuya, Bioinformatics Advances 1 (2021), vbab004, Theorem 6,
Eqs. (4)–(5) (the log difference and this ratio), and §2.2.1, Theorem 5, Eq. (3) (the same pair of
tables). -/
theorem pObs_ratio {N k j : ℕ} (hk : k + 2 ≤ N) (hj : j + 2 ≤ 2 * N) :
    pObs N (k + 2) (j + 2) * (((k : ℝ) + 2) * ((k : ℝ) + 1) * (2 * (N : ℝ) - j - 1) *
        (2 * (N : ℝ) - j)) =
      pObs N k j * (((j : ℝ) + 2) * ((j : ℝ) + 1) * ((N : ℝ) - k - 1) * ((N : ℝ) - k)) := by
  have e1 := choose_two_step hk
  have e2 := choose_two_step hj
  push_cast at e2
  have hX : (Nat.choose (2 * N) (j + 2) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hj).ne'
  have hY : (Nat.choose (2 * N) j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  unfold pObs
  rw [Nat.add_sub_add_right, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hX hY]
  linear_combination
    ((Nat.choose N (j - k) : ℝ) * (2 * (N : ℝ) - j - 1) * (2 * (N : ℝ) - j) *
        (Nat.choose (2 * N) j : ℝ)) * e1 -
      ((Nat.choose N k : ℝ) * (Nat.choose N (j - k) : ℝ) * ((N : ℝ) - k) * ((N : ℝ) - k - 1)) * e2

/-- **The allelic endpoint.** At `a = 2` and `m = N + 2` (every control allele and two case alleles
carry the tested allele) the ratio factor `m (m − 1)(N − a + 1)(N − a + 2)/(a (a − 1)
(2N − m + 1)(2N − m + 2))` equals `(N + 1)(N + 2)/2`, for `N ≥ 2`. This is an evaluation at an
allelic endpoint, not a verified maximum over neighbouring tables: under positive genotype margins
that pair needs every control homozygous for the tested allele and the two tested case alleles in
one homozygous individual.

Derived here.

Source: A. Yamamoto and T. Shibuya, Bioinformatics Advances 1 (2021), vbab004, Theorem 6 (the
sensitivity `log₁₀((N + 1)(N + 2)/2)` of `log₁₀ P_obs` for the `2 × 2` table). -/
theorem ratio_extreme {N : ℝ} (h0 : N ≠ 0) (h1 : N ≠ 1) :
    (N + 2) * (N + 1) * (N - 2 + 1) * (N - 2 + 2) /
        (2 * 1 * (2 * N - (N + 2) + 1) * (2 * N - (N + 2) + 2)) = (N + 1) * (N + 2) / 2 := by
  have h1' : N - 1 ≠ 0 := sub_ne_zero.mpr h1
  have e1 : N - 2 + 1 = N - 1 := by ring
  have e2 : N - 2 + 2 = N := by ring
  have e3 : 2 * N - (N + 2) + 1 = N - 1 := by ring
  have e4 : 2 * N - (N + 2) + 2 = N := by ring
  rw [e1, e2, e3, e4]
  field_simp

/-- **The two-degree-of-freedom scaling.** If the p-value of a statistic `x` is `exp(−x/2)`, as for
the `χ²` test with two degrees of freedom, a change of the statistic from `a` to `b` changes
`log₁₀ P` by exactly `½ log₁₀(e) (a − b)`. This supplies only the scaling, not the maximum of the
raw statistic.

Derived here.

Source: A. Yamamoto and T. Shibuya, Bioinformatics Advances 1 (2021), vbab004, §2.1.1, Theorem 1
(the sensitivity `log₁₀(e) · 2N/(N + 2)` of `log₁₀ P` for the `3 × 2` `χ²` test, from the `χ²₂`
tail `exp(−x/2)` and the raw genotypic sensitivity `4N/(N + 2)`). -/
theorem logb_df_two_scaling (a b : ℝ) :
    logb 10 (exp (-b / 2)) - logb 10 (exp (-a / 2)) = 1 / 2 * logb 10 (exp 1) * (a - b) := by
  simp only [logb, log_exp]
  ring

/-- The source's allelic `χ²` sensitivity expression `8N/(N + 2)` stays below `8`.

Derived here.

Source: A. Yamamoto and T. Shibuya, Bioinformatics Advances 1 (2021), vbab004, §2.1.2, Theorem 2
(the sensitivity of the `2 × 2` allelic `χ²` statistic). -/
theorem chi2_allelic_sens_lt {N : ℝ} (hN : 0 < N) : 8 * N / (N + 2) < 8 := by
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- The source's Cochran–Armitage trend sensitivity expression
`16N(N² + 6N + 4)/((N² + 8N − 4)(N + 18))` stays below `16` for `N ≥ 1`.

Derived here.

Source: A. Yamamoto and T. Shibuya, Bioinformatics Advances 1 (2021), vbab004, §2.3, Theorem 8,
Eq. (6) (the sensitivity of the raw trend statistic). -/
theorem trend_sens_lt {N : ℝ} (hN : 1 ≤ N) :
    16 * N * (N ^ 2 + 6 * N + 4) / ((N ^ 2 + 8 * N - 4) * (N + 18)) < 16 := by
  have hd : 0 < (N ^ 2 + 8 * N - 4) * (N + 18) := by
    apply mul_pos <;> nlinarith
  rw [div_lt_iff₀ hd]
  nlinarith

end Domains.Biology.StatisticalGenetics.AssociationTests.ContingencySensitivity
