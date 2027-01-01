/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.CohenKappa
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Probability.FiniteProbability
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Weighted kappa with quadratic weights is a concordance correlation

Two raters classify the same items into $k$ categories, with a joint probability table $P$, row
margins $a$ and column margins $b$. Weighted kappa charges a disagreement between categories $i$ and
$j$ the weight $w_{ij}$: $\kappa_w = 1 - \sum_{i,j} w_{ij} P_{ij} / \sum_{i,j} w_{ij} a_i b_j$. With
the weights $1$ off the diagonal and $0$ on it, it is Cohen's kappa. Give the categories real scores
$c_i$ and take the quadratic weights $w_{ij} = (c_i - c_j)^2$. For a joint probability table and
real scores, write $X$ and $Y$ for the two raters' scores, with means $m_X$, $m_Y$, variances $v_X$,
$v_Y$ and covariance $s$. Then weighted kappa is Lin's concordance correlation
$2s/(v_X + v_Y + (m_X - m_Y)^2)$ whenever that denominator is positive; it lies between $-1$ and
$1$, it is $1$ exactly when all ratings fall on cells with equal scores, and when both variances are
positive its absolute value is at most that of Pearson's correlation $s/\sqrt{v_X v_Y}$, with
equality exactly when $s = 0$ or the two raters have equal means and equal variances.

**Setting.** Tables, margins, Cohen's kappa and its chance agreement are those of `CohenKappa`. The
means and variances of the scores are the expectations and variances of `FiniteProbability` under
the margins, and their covariance is the covariance under the weight $P$ on the pairs of categories.
A denominator of $0$ makes a formula $0$ by Lean's convention $x / 0 = 0$, so weighted kappa is $1$
there; each definition says what it gives in that case.

* `weightedKappa`, `rowMean`, `colMean`, `rowVar`, `colVar`, `scoreCov`, `pearson`,
  `concordance`: weighted kappa, the moments of the two scores, Pearson's correlation and Lin's
  concordance correlation.
* `weightedKappa_eq_kappa`: the weights $1$ off the diagonal give Cohen's kappa.
* `sum_sq_sub_mul`, `sum_sq_sub_mul_margins`, `weightedKappa_eq_concordance`: the two quadratic
  disagreements, and quadratically weighted kappa as the concordance correlation.
* `weightedKappa_le_one`, `weightedKappa_eq_one_iff`, `neg_one_le_weightedKappa`: the range
  $[-1, 1]$ and the case $1$.
* `abs_concordance_le`: the comparison with Pearson's correlation and its equality case.
* `scoreCov_sq_le`, `rowVar_nonneg`, `colVar_nonneg`, `concordance_eq_zero_of_var`:
  Cauchy–Schwarz for the scores, and a concordance of $0$ when a variance vanishes.

**Reading.** With quadratic weights, kappa is a correlation that also charges the raters for a shift
or a different spread of their scores, and it never exceeds Pearson's correlation in absolute value.

## References

* J. Cohen, *Weighted kappa: nominal scale agreement with provision for scaled disagreement or
  partial credit*, Psychological Bulletin 70 (1968), in substance.
* L. I.-K. Lin, *A concordance correlation coefficient to evaluate reproducibility*, Biometrics 45
  (1989), in substance.
* J. L. Fleiss and J. Cohen, *The equivalence of weighted kappa and the intraclass correlation
  coefficient as measures of reliability*, Educational and Psychological Measurement 33 (1973), in
  substance.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.CohenKappaWanted

open Finset MathlibExt.Probability.FiniteProbability

variable {k : ℕ}

/-- **Weighted kappa** $\kappa_w = 1 - \sum_{i,j} w_{ij} P_{ij} / \sum_{i,j} w_{ij} a_i b_j$ of a
square array $P$ with row margins $a$ and column margins $b$, for disagreement weights $w$. When the
denominator is $0$, Lean's convention $x / 0 = 0$ gives $1$.

Source: J. Cohen, *Weighted kappa: nominal scale agreement with provision for scaled disagreement
or partial credit*, Psychological Bulletin 70 (1968), in substance. Introduced here, as notation:
this definition. -/
noncomputable def weightedKappa (w P : Fin k → Fin k → ℝ) : ℝ :=
  1 - (∑ t, ∑ j, w t j * P t j) / ∑ t, ∑ j, w t j * (rowMargin P t * colMargin P j)

/-- The **mean score of the first rater**, $m_X = \sum_i a_i c_i$: the expectation of the scores
under the row margins.

Source: introduced here, as notation: this definition. -/
noncomputable def rowMean (c : Fin k → ℝ) (P : Fin k → Fin k → ℝ) : ℝ := expectation (rowMargin P) c

/-- The **mean score of the second rater**, $m_Y = \sum_j b_j c_j$: the expectation of the scores
under the column margins.

Source: introduced here, as notation: this definition. -/
noncomputable def colMean (c : Fin k → ℝ) (P : Fin k → Fin k → ℝ) : ℝ := expectation (colMargin P) c

/-- The **variance of the first rater's score**, $v_X = \sum_i a_i (c_i - m_X)^2$: the variance of
the scores under the row margins.

Source: introduced here, as notation: this definition. -/
noncomputable def rowVar (c : Fin k → ℝ) (P : Fin k → Fin k → ℝ) : ℝ := variance (rowMargin P) c

/-- The **variance of the second rater's score**, $v_Y = \sum_j b_j (c_j - m_Y)^2$: the variance of
the scores under the column margins.

Source: introduced here, as notation: this definition. -/
noncomputable def colVar (c : Fin k → ℝ) (P : Fin k → Fin k → ℝ) : ℝ := variance (colMargin P) c

/-- The **covariance of the two scores**, $s = \sum_{i,j} P_{ij} (c_i - m_X)(c_j - m_Y)$: the
covariance of the two raters' scores under the weight $P$ on the pairs of categories.

Source: introduced here, as notation: this definition. -/
noncomputable def scoreCov (c : Fin k → ℝ) (P : Fin k → Fin k → ℝ) : ℝ :=
  covariance (fun p : Fin k × Fin k => P p.1 p.2) (fun p => c p.1) (fun p => c p.2)

/-- **Pearson's correlation** $s / \sqrt{v_X v_Y}$ of the two scores. When $v_X v_Y \le 0$ the
square root is $0$, and Lean's convention $x / 0 = 0$ gives $0$.

Source: introduced here, as notation: this definition. -/
noncomputable def pearson (c : Fin k → ℝ) (P : Fin k → Fin k → ℝ) : ℝ :=
  scoreCov c P / √(rowVar c P * colVar c P)

/-- **Lin's concordance correlation** $2s / (v_X + v_Y + (m_X - m_Y)^2)$ of the two scores. When the
denominator is $0$, Lean's convention $x / 0 = 0$ gives $0$.

Source: L. I.-K. Lin, *A concordance correlation coefficient to evaluate reproducibility*,
Biometrics 45 (1989), in substance. Introduced here, as notation: this definition. -/
noncomputable def concordance (c : Fin k → ℝ) (P : Fin k → Fin k → ℝ) : ℝ :=
  2 * scoreCov c P / (rowVar c P + colVar c P + (rowMean c P - colMean c P) ^ 2)

variable {P : Fin k → Fin k → ℝ} (c : Fin k → ℝ)

-- The row margins add up to the total.
private theorem sum_rowMargin' : ∑ t, rowMargin P t = ∑ t, ∑ j, P t j := rfl

-- The column margins add up to the total.
private theorem sum_colMargin' : ∑ j, colMargin P j = ∑ t, ∑ j, P t j := by
  unfold colMargin; rw [sum_comm]

-- An expectation under the weight `P` on the pairs, of a function of the first category.
private theorem expectation_fst (g : Fin k → ℝ) :
    expectation (fun p : Fin k × Fin k => P p.1 p.2) (fun p => g p.1) =
      expectation (rowMargin P) g := by
  unfold expectation rowMargin
  rw [Fintype.sum_prod_type]
  simp only [sum_mul]

-- An expectation under the weight `P` on the pairs, of a function of the second category.
private theorem expectation_snd (g : Fin k → ℝ) :
    expectation (fun p : Fin k × Fin k => P p.1 p.2) (fun p => g p.2) =
      expectation (colMargin P) g := by
  unfold expectation colMargin
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [sum_mul]

-- The covariance as a double sum over the cells.
private theorem scoreCov_eq_sum :
    scoreCov c P = ∑ t, ∑ j, P t j * ((c t - rowMean c P) * (c j - colMean c P)) := by
  unfold scoreCov covariance
  rw [expectation_fst, expectation_snd]
  unfold expectation
  rw [Fintype.sum_prod_type]
  rfl

-- The variance of the row scores, as a second moment minus a squared mean.
private theorem rowVar_eq (h1 : ∑ t, ∑ j, P t j = 1) :
    rowVar c P = ∑ t, rowMargin P t * c t ^ 2 - rowMean c P ^ 2 :=
  variance_eq_sub (p := rowMargin P) h1 c

-- The variance of the column scores, as a second moment minus a squared mean.
private theorem colVar_eq (h1 : ∑ t, ∑ j, P t j = 1) :
    colVar c P = ∑ j, colMargin P j * c j ^ 2 - colMean c P ^ 2 :=
  variance_eq_sub (p := colMargin P) (by rw [sum_colMargin']; exact h1) c

-- The covariance, as a mixed moment minus the product of the means.
private theorem scoreCov_eq (h1 : ∑ t, ∑ j, P t j = 1) :
    scoreCov c P = ∑ t, ∑ j, P t j * (c t * c j) - rowMean c P * colMean c P := by
  unfold scoreCov
  rw [covariance_eq_sub (by rw [Fintype.sum_prod_type]; exact h1), expectation_fst,
    expectation_snd]
  unfold expectation
  rw [Fintype.sum_prod_type]
  rfl

-- The quadratic disagreement of a table with total `1`.
/-- **For a square array of total $1$ and real scores, the quadratic disagreement of the table is
$v_X + v_Y + (m_X - m_Y)^2 - 2s$.**

Source: derived here. -/
theorem sum_sq_sub_mul (h1 : ∑ t, ∑ j, P t j = 1) :
    ∑ t, ∑ j, (c t - c j) ^ 2 * P t j =
      rowVar c P + colVar c P + (rowMean c P - colMean c P) ^ 2 - 2 * scoreCov c P := by
  rw [rowVar_eq c h1, colVar_eq c h1, scoreCov_eq c h1]
  have e : ∀ t j, (c t - c j) ^ 2 * P t j =
      P t j * c t ^ 2 + P t j * c j ^ 2 - 2 * (P t j * (c t * c j)) := fun t j => by ring
  have hR : ∑ t, ∑ j, P t j * c t ^ 2 = ∑ t, rowMargin P t * c t ^ 2 := by
    unfold rowMargin; simp only [sum_mul]
  have hC : ∑ t, ∑ j, P t j * c j ^ 2 = ∑ j, colMargin P j * c j ^ 2 := by
    unfold colMargin; simp only [sum_mul]; rw [sum_comm]
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hR, hC]
  ring

-- The quadratic disagreement of independent raters with the same margins.
/-- **For a square array of total $1$ and real scores, the quadratic disagreement of raters with the
same margins who rate independently is $v_X + v_Y + (m_X - m_Y)^2$.**

Source: derived here. -/
theorem sum_sq_sub_mul_margins (h1 : ∑ t, ∑ j, P t j = 1) :
    ∑ t, ∑ j, (c t - c j) ^ 2 * (rowMargin P t * colMargin P j) =
      rowVar c P + colVar c P + (rowMean c P - colMean c P) ^ 2 := by
  rw [rowVar_eq c h1, colVar_eq c h1]
  have hR : ∑ t, rowMargin P t = 1 := h1
  have hC : ∑ j, colMargin P j = 1 := by rw [sum_colMargin']; exact h1
  have e : ∀ t j, (c t - c j) ^ 2 * (rowMargin P t * colMargin P j) =
      colMargin P j * (rowMargin P t * c t ^ 2) + rowMargin P t * (colMargin P j * c j ^ 2) -
        2 * ((rowMargin P t * c t) * (colMargin P j * c j)) := fun t j => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hR, hC]
  unfold rowMean colMean expectation
  ring

/-- **For a square array of total $1$ (in particular a joint probability table) and real scores with
$v_X + v_Y + (m_X - m_Y)^2 \ne 0$, weighted kappa with quadratic weights is Lin's concordance
correlation.** For a joint probability table that denominator is a sum of nonnegative terms, so the
hypothesis says that it is positive.

Source: J. L. Fleiss and J. Cohen, *The equivalence of weighted kappa and the intraclass
correlation coefficient as measures of reliability*, Educational and Psychological Measurement 33
(1973), in substance. Derived here: this statement. -/
theorem weightedKappa_eq_concordance (h1 : ∑ t, ∑ j, P t j = 1)
    (hD : rowVar c P + colVar c P + (rowMean c P - colMean c P) ^ 2 ≠ 0) :
    weightedKappa (fun t j => (c t - c j) ^ 2) P = concordance c P := by
  unfold weightedKappa concordance
  rw [sum_sq_sub_mul c h1, sum_sq_sub_mul_margins c h1]
  field_simp
  ring

-- Weights `0` on the diagonal and `1` off it remove the diagonal term.
private theorem sum_offDiag (t : Fin k) (x : Fin k → ℝ) :
    ∑ j, (if t = j then (0 : ℝ) else 1) * x j = ∑ j, x j - x t := by
  have h : ∀ j, (if t = j then (0 : ℝ) else 1) * x j = x j - (if t = j then x j else 0) := by
    intro j; split_ifs <;> simp
  rw [sum_congr rfl fun j _ => h j, sum_sub_distrib, sum_ite_eq]
  simp

/-- **For a square array of total $1$ with chance agreement $p_e \ne 1$, weighted kappa with the
weights $1$ off the diagonal and $0$ on it is Cohen's kappa.**

Source: J. Cohen, *Weighted kappa: nominal scale agreement with provision for scaled disagreement
or partial credit*, Psychological Bulletin 70 (1968), in substance. Derived here: this statement. -/
theorem weightedKappa_eq_kappa (h1 : ∑ t, ∑ j, P t j = 1) (he : chance P ≠ 1) :
    weightedKappa (fun t j => if t = j then 0 else 1) P = kappa P := by
  have hR : ∑ t, rowMargin P t = 1 := h1
  have hC : ∑ j, colMargin P j = 1 := by rw [sum_colMargin']; exact h1
  have hnum : ∑ t, ∑ j, (if t = j then (0 : ℝ) else 1) * P t j = 1 - observed P := by
    simp only [sum_offDiag]
    rw [sum_sub_distrib]
    exact congrArg (· - observed P) hR
  have hden : ∑ t, ∑ j, (if t = j then (0 : ℝ) else 1) * (rowMargin P t * colMargin P j) =
      1 - chance P := by
    rw [sum_congr rfl fun t _ => sum_offDiag t (fun j => rowMargin P t * colMargin P j),
      sum_sub_distrib]
    simp only [← mul_sum, hC, mul_one, hR]
    rfl
  unfold weightedKappa kappa
  rw [hnum, hden]
  have h : 1 - chance P ≠ 0 := sub_ne_zero.2 (Ne.symm he)
  field_simp
  ring

-- The centred row scores, summed over the cells.
private theorem sum_mul_rowDev :
    ∑ t, ∑ j, P t j * (c t - rowMean c P) ^ 2 = rowVar c P := by
  simp only [rowVar, variance, rowMean, expectation, rowMargin, sum_mul]

-- The centred column scores, summed over the cells.
private theorem sum_mul_colDev :
    ∑ t, ∑ j, P t j * (c j - colMean c P) ^ 2 = colVar c P := by
  simp only [colVar, variance, colMean, expectation, colMargin, sum_mul]
  rw [sum_comm]

-- The margins of a joint probability table are nonnegative.
private theorem rowMargin_nonneg (hP : IsTable P) (t : Fin k) : 0 ≤ rowMargin P t :=
  sum_nonneg fun j _ => hP.1 t j

-- The margins of a joint probability table are nonnegative.
private theorem colMargin_nonneg (hP : IsTable P) (j : Fin k) : 0 ≤ colMargin P j :=
  sum_nonneg fun t _ => hP.1 t j

/-- **For a joint probability table and real scores, $s^2 \le v_X v_Y$** (the Cauchy–Schwarz
inequality).

Source: derived here. -/
theorem scoreCov_sq_le (hP : IsTable P) : scoreCov c P ^ 2 ≤ rowVar c P * colVar c P := by
  have h := covariance_sq_le_variance_mul_variance (p := fun p : Fin k × Fin k => P p.1 p.2)
    (X := fun p => c p.1) (Y := fun p => c p.2) fun p => hP.1 p.1 p.2
  have hR : variance (fun p : Fin k × Fin k => P p.1 p.2) (fun p => c p.1) = rowVar c P := by
    unfold variance
    rw [expectation_fst, expectation_fst (g := fun t => (c t - expectation (rowMargin P) c) ^ 2)]
    rfl
  have hC : variance (fun p : Fin k × Fin k => P p.1 p.2) (fun p => c p.2) = colVar c P := by
    unfold variance
    rw [expectation_snd, expectation_snd (g := fun j => (c j - expectation (colMargin P) c) ^ 2)]
    rfl
  rwa [hR, hC] at h

/-- **For a joint probability table and real scores, $v_X \ge 0$.**

Source: derived here. -/
theorem rowVar_nonneg (hP : IsTable P) : 0 ≤ rowVar c P :=
  variance_nonneg (rowMargin_nonneg hP) c

/-- **For a joint probability table and real scores, $v_Y \ge 0$.**

Source: derived here. -/
theorem colVar_nonneg (hP : IsTable P) : 0 ≤ colVar c P :=
  variance_nonneg (colMargin_nonneg hP) c

/-- **For a joint probability table and real scores with $v_X = 0$ or $v_Y = 0$, the concordance
correlation is $0$.** By Cauchy–Schwarz the covariance is then $0$.

Source: derived here. -/
theorem concordance_eq_zero_of_var (hP : IsTable P) (h : rowVar c P = 0 ∨ colVar c P = 0) :
    concordance c P = 0 := by
  have hc := scoreCov_sq_le c hP
  have h0 : scoreCov c P = 0 := by
    rcases h with h | h <;> rw [h] at hc <;> simp at hc <;> nlinarith [sq_nonneg (scoreCov c P)]
  simp [concordance, h0]

/-- **For a joint probability table and real scores with $v_X + v_Y + (m_X - m_Y)^2 > 0$, weighted
kappa with quadratic weights is at most $1$.**

Source: derived here. -/
theorem weightedKappa_le_one (hP : IsTable P)
    (hD : 0 < rowVar c P + colVar c P + (rowMean c P - colMean c P) ^ 2) :
    weightedKappa (fun t j => (c t - c j) ^ 2) P ≤ 1 := by
  unfold weightedKappa
  rw [sum_sq_sub_mul_margins c hP.2]
  have : 0 ≤ ∑ t, ∑ j, (c t - c j) ^ 2 * P t j :=
    sum_nonneg fun t _ => sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hP.1 t j)
  have := div_nonneg this hD.le
  linarith

/-- **For a joint probability table and real scores with $v_X + v_Y + (m_X - m_Y)^2 > 0$, weighted
kappa with quadratic weights is $1$ exactly when every cell of two different scores has probability
$0$.**

Source: derived here. -/
theorem weightedKappa_eq_one_iff (hP : IsTable P)
    (hD : 0 < rowVar c P + colVar c P + (rowMean c P - colMean c P) ^ 2) :
    weightedKappa (fun t j => (c t - c j) ^ 2) P = 1 ↔ ∀ t j, c t ≠ c j → P t j = 0 := by
  unfold weightedKappa
  rw [sum_sq_sub_mul_margins c hP.2, sub_eq_self, div_eq_zero_iff, or_iff_left hD.ne']
  have hnn : ∀ t j, 0 ≤ (c t - c j) ^ 2 * P t j := fun t j => mul_nonneg (sq_nonneg _) (hP.1 t j)
  constructor
  · intro h t j hij
    have h1 := (sum_eq_zero_iff_of_nonneg fun t _ => sum_nonneg fun j _ => hnn t j).1 h t
      (mem_univ t)
    have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => hnn t j).1 h1 j (mem_univ j)
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)) hij
    · exact h3
  · intro h
    refine sum_eq_zero fun t _ => sum_eq_zero fun j _ => ?_
    by_cases hij : c t = c j
    · change (c t - c j) ^ 2 * P t j = 0
      rw [hij, sub_self]; ring
    · rw [h t j hij, mul_zero]

/-- **For a joint probability table and real scores with $v_X + v_Y + (m_X - m_Y)^2 > 0$, weighted
kappa with quadratic weights is at least $-1$.**

Source: derived here. -/
theorem neg_one_le_weightedKappa (hP : IsTable P)
    (hD : 0 < rowVar c P + colVar c P + (rowMean c P - colMean c P) ^ 2) :
    -1 ≤ weightedKappa (fun t j => (c t - c j) ^ 2) P := by
  rw [weightedKappa_eq_concordance c hP.2 hD.ne']
  unfold concordance
  rw [le_div_iff₀ hD]
  -- `-2 s ≤ v_X + v_Y`, from `-2 u v ≤ u ^ 2 + v ^ 2` in every cell
  have h : -(2 * scoreCov c P) ≤ rowVar c P + colVar c P := by
    rw [← sum_mul_rowDev c, ← sum_mul_colDev c, ← sum_add_distrib, scoreCov_eq_sum]
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun t _ => ?_
    rw [mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    nlinarith [mul_nonneg (hP.1 t j) (sq_nonneg ((c t - rowMean c P) + (c j - colMean c P)))]
  nlinarith [sq_nonneg (rowMean c P - colMean c P)]

/-- **For real scores with $v_X > 0$ and $v_Y > 0$, the concordance correlation is at most Pearson's
correlation in absolute value, with equality exactly when $s = 0$ or the two raters have equal means
and equal variances.** The statement holds for every square array with these positive variances, a
joint probability table in particular.

Source: L. I.-K. Lin, *A concordance correlation coefficient to evaluate reproducibility*,
Biometrics 45 (1989), in substance. Derived here: this statement. -/
theorem abs_concordance_le (hR : 0 < rowVar c P) (hC : 0 < colVar c P) :
    |concordance c P| ≤ |pearson c P| ∧
      (|concordance c P| = |pearson c P| ↔
        scoreCov c P = 0 ∨ (rowMean c P = colMean c P ∧ rowVar c P = colVar c P)) := by
  set vR := rowVar c P
  set vC := colVar c P
  set d := rowMean c P - colMean c P
  set s := scoreCov c P
  have hq : 0 < √(vR * vC) := Real.sqrt_pos.2 (mul_pos hR hC)
  have hsq : √(vR * vC) ^ 2 = vR * vC := Real.sq_sqrt (mul_pos hR hC).le
  -- `2 √(v_X v_Y) ≤ v_X + v_Y + d ²`
  have hamgm : 2 * √(vR * vC) ≤ vR + vC + d ^ 2 := by
    nlinarith [sq_nonneg (√vR - √vC), Real.sq_sqrt hR.le, Real.sq_sqrt hC.le,
      Real.sqrt_mul hR.le vC, sq_nonneg d]
  have hD : 0 < vR + vC + d ^ 2 := by nlinarith [sq_nonneg d]
  have hcon : |concordance c P| = 2 * |s| / (vR + vC + d ^ 2) := by
    unfold concordance; rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hD]
  have hpea : |pearson c P| = |s| / √(vR * vC) := by
    unfold pearson; rw [abs_div, abs_of_pos hq]
  rw [hcon, hpea]
  constructor
  · rw [div_le_div_iff₀ hD hq]
    nlinarith [abs_nonneg s]
  · rw [div_eq_div_iff hD.ne' hq.ne']
    constructor
    · intro h
      by_cases hs : s = 0
      · exact Or.inl hs
      · right
        have hs' : 0 < |s| := abs_pos.2 hs
        have heq : 2 * √(vR * vC) = vR + vC + d ^ 2 := by
          have := mul_left_cancel₀ hs'.ne' (by linarith : |s| * (2 * √(vR * vC)) =
            |s| * (vR + vC + d ^ 2))
          exact this
        have hd : d ^ 2 = 0 := by
          nlinarith [sq_nonneg (√vR - √vC), Real.sq_sqrt hR.le, Real.sq_sqrt hC.le,
            Real.sqrt_mul hR.le vC, sq_nonneg d]
        have hv : (√vR - √vC) ^ 2 = 0 := by
          nlinarith [sq_nonneg (√vR - √vC), Real.sq_sqrt hR.le, Real.sq_sqrt hC.le,
            Real.sqrt_mul hR.le vC, sq_nonneg d]
        refine ⟨by nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 hd], ?_⟩
        have h1 : √vR = √vC := by nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 hv]
        rw [← Real.sq_sqrt hR.le, ← Real.sq_sqrt hC.le, h1]
    · rintro (h | ⟨h1, h2⟩)
      · rw [h, abs_zero]; ring
      · have hd : d = 0 := by simp [d, h1]
        rw [hd, h2, Real.sqrt_mul_self hC.le]
        ring

end WantedExt.Biology.StatisticalGenetics.CohenKappaWanted
