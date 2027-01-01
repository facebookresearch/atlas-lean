/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.CohenKappa
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Scott's pi is at most Cohen's kappa for a probability table with pooled chance below 1

Two raters classify the same items into $k$ categories; a joint probability table $P$ gives the
share of items that the first rater puts in category $i$ and the second in category $j$, with row
margins $a$, column margins $b$ and observed agreement $p_o = \sum_i P(i, i)$. Cohen's kappa takes
the chance agreement $p_e = \sum_i a_i b_i$ from the two margins; Scott's pi takes it from the
pooled margins, $p_s = \sum_i ((a_i + b_i)/2)^2$, and is $\pi = (p_o - p_s)/(1 - p_s)$. For every
square array of reals, $p_e \le p_s$, with equality exactly when the two margins agree in every
category. For a joint probability table whose pooled chance agreement is below $1$, Scott's pi is at
most Cohen's kappa, with equality exactly when the two raters have the same margins.

**Setting.** Tables, margins, the observed and chance agreements and kappa are those of
`CohenKappa`. The pooled chance agreement $p_s$ is below $1$ unless both raters choose one and the
same category for every item; then the formula for pi divides by $0$, and Lean's convention
$x / 0 = 0$ makes `scottPi` equal to $0$.

* `scottChance`, `scottPi`: the pooled chance agreement and Scott's pi.
* `chance_le_scottChance`, `chance_eq_scottChance_iff`: $p_e \le p_s$ for every square array of
  reals, with equality exactly when the two margins agree in every category.
* `scottPi_le_kappa`, `scottPi_eq_kappa_iff`: for a joint probability table with $p_s < 1$,
  $\pi \le \kappa$, with equality exactly when the margins agree.

**Reading.** Scott's pi charges the raters for using the categories in different proportions, so it
reports at most the agreement beyond chance that kappa reports.

## References

* W. A. Scott, *Reliability of content analysis: the case of nominal scale coding*, Public Opinion
  Quarterly 19 (1955).
* J. Cohen, *A coefficient of agreement for nominal scales*, Educational and Psychological
  Measurement 20 (1960).
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.CohenKappaWanted

open Finset

variable {k : ℕ} {P : Fin k → Fin k → ℝ}

/-- The **pooled chance agreement** $p_s = \sum_i ((a_i + b_i)/2)^2$ of a square array $P$ with row
margins $a$ and column margins $b$. For a joint probability table this is the chance agreement of
two independent raters who both use the average of the two margins.

Source: W. A. Scott, *Reliability of content analysis: the case of nominal scale coding*, Public
Opinion Quarterly 19 (1955), for the coefficient. Introduced here, as notation: this definition. -/
noncomputable def scottChance (P : Fin k → Fin k → ℝ) : ℝ :=
  ∑ c, ((rowMargin P c + colMargin P c) / 2) ^ 2

/-- **Scott's pi** $\pi = (p_o - p_s)/(1 - p_s)$ of a square array $P$, with $p_o$ the observed
agreement and $p_s$ the pooled chance agreement. For a joint probability table with $p_s < 1$ it is
the agreement beyond the pooled chance agreement, as a share of its greatest possible value; when
$p_s$ is $1$ the formula divides by $0$, and Lean's convention $x / 0 = 0$ gives $0$.

Source: W. A. Scott, *Reliability of content analysis: the case of nominal scale coding*, Public
Opinion Quarterly 19 (1955), for the coefficient. Introduced here, as notation: this definition. -/
noncomputable def scottPi (P : Fin k → Fin k → ℝ) : ℝ :=
  (observed P - scottChance P) / (1 - scottChance P)

-- The gap between the two chance agreements.
private theorem scottChance_sub_chance (P : Fin k → Fin k → ℝ) :
    scottChance P - chance P = ∑ c, ((rowMargin P c - colMargin P c) / 2) ^ 2 := by
  unfold scottChance chance
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  ring

/-- **For every square array of reals, the chance agreement of Cohen's kappa is at most the pooled
chance agreement of Scott's pi.** For every square array $P$ with row margins $a$ and column margins
$b$, $\sum_i a_i b_i \le \sum_i ((a_i + b_i)/2)^2$.

Source: derived here. -/
theorem chance_le_scottChance (P : Fin k → Fin k → ℝ) : chance P ≤ scottChance P := by
  have h := scottChance_sub_chance P
  have : 0 ≤ ∑ c, ((rowMargin P c - colMargin P c) / 2) ^ 2 :=
    sum_nonneg fun c _ => sq_nonneg _
  linarith

/-- **For every square array of reals, the two chance agreements are equal exactly when the row and
column margins agree in every category.** The difference $p_s - p_e$ is $\sum_i ((a_i - b_i)/2)^2$.

Source: derived here. -/
theorem chance_eq_scottChance_iff (P : Fin k → Fin k → ℝ) :
    chance P = scottChance P ↔ ∀ c, rowMargin P c = colMargin P c := by
  have h := scottChance_sub_chance P
  constructor
  · intro he c
    have h0 : ∑ c, ((rowMargin P c - colMargin P c) / 2) ^ 2 = 0 := by linarith
    have := (sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg
      ((rowMargin P c - colMargin P c) / 2)).1 h0 c (mem_univ c)
    have : (rowMargin P c - colMargin P c) / 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  · intro he
    have h0 : ∑ c, ((rowMargin P c - colMargin P c) / 2) ^ 2 = 0 :=
      sum_eq_zero fun c _ => by rw [he c]; ring
    linarith

-- The observed agreement of a table is at most 1.
private theorem observed_le_one (hP : IsTable P) : observed P ≤ 1 := by
  rw [← hP.2]
  exact sum_le_sum fun c _ => single_le_sum (fun j _ => hP.1 c j) (mem_univ c)

-- Agreement on every item forces the two margins to agree.
private theorem margins_eq_of_observed_eq_one (hP : IsTable P) (h : observed P = 1) (c : Fin k) :
    rowMargin P c = colMargin P c := by
  -- row and column margins exceed the diagonal by nonnegative amounts that add up to 0
  have hr : ∀ d, P d d ≤ rowMargin P d := fun d =>
    single_le_sum (fun j _ => hP.1 d j) (mem_univ d)
  have hc : ∀ d, P d d ≤ colMargin P d := fun d =>
    single_le_sum (fun j _ => hP.1 j d) (mem_univ d)
  have hsr : ∑ d, (rowMargin P d - P d d) = 0 := by
    rw [sum_sub_distrib]; unfold observed at h; unfold rowMargin; rw [hP.2, h]; ring
  have hsc : ∑ d, (colMargin P d - P d d) = 0 := by
    rw [sum_sub_distrib]; unfold observed at h; unfold colMargin; rw [sum_comm, hP.2, h]; ring
  have h1 := (sum_eq_zero_iff_of_nonneg fun d _ => sub_nonneg.2 (hr d)).1 hsr c (mem_univ c)
  have h2 := (sum_eq_zero_iff_of_nonneg fun d _ => sub_nonneg.2 (hc d)).1 hsc c (mem_univ c)
  linarith

/-- **For a joint probability table whose pooled chance agreement is below $1$, Scott's pi is at
most Cohen's kappa.** The hypothesis $p_s < 1$ forces $p_e < 1$, since $p_e \le p_s$, so both
coefficients are given by their formulas.

Source: the coefficients of W. A. Scott, *Reliability of content analysis: the case of nominal
scale coding*, Public Opinion Quarterly 19 (1955) and of J. Cohen, *A coefficient of agreement
for nominal scales*, Educational and Psychological Measurement 20 (1960). Derived here: this
statement. -/
theorem scottPi_le_kappa (hP : IsTable P) (hs : scottChance P < 1) : scottPi P ≤ kappa P := by
  have he : chance P < 1 := lt_of_le_of_lt (chance_le_scottChance P) hs
  have ho := observed_le_one hP
  have hle := chance_le_scottChance P
  unfold scottPi kappa
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **For a joint probability table whose pooled chance agreement is below $1$, Scott's pi equals
Cohen's kappa exactly when the two raters have the same margins.** The case of agreement on every
item, $p_o = 1$, is included: it forces the margins to agree.

Source: derived here. -/
theorem scottPi_eq_kappa_iff (hP : IsTable P) (hs : scottChance P < 1) :
    scottPi P = kappa P ↔ ∀ c, rowMargin P c = colMargin P c := by
  have he : chance P < 1 := lt_of_le_of_lt (chance_le_scottChance P) hs
  have ho := observed_le_one hP
  have hle := chance_le_scottChance P
  rw [← chance_eq_scottChance_iff]
  unfold scottPi kappa
  rw [div_eq_div_iff (by linarith) (by linarith)]
  constructor
  · intro h
    have : (1 - observed P) * (scottChance P - chance P) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact (chance_eq_scottChance_iff P).2 (margins_eq_of_observed_eq_one hP (by linarith))
    · linarith
  · intro h
    rw [h]

end WantedExt.Biology.StatisticalGenetics.CohenKappaWanted
