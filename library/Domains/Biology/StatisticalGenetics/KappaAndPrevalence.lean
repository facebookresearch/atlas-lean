/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.CohenKappa
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FinCases

/-!
# Kappa and prevalence

Two judges (two people, two tests, two models) mark the same items as positive or negative, and how
well they agree is reported as the share of equal marks or as Cohen's kappa. What do these numbers
say about the judges when one label is rare? Here a share $\pi$ of the items is positive, and given
the truth of an item the two judges mark independently, judge $i$ marking a positive item positive
with probability $s_i$ (its sensitivity) and a negative item negative with probability $t_i$ (its
specificity).

* `judgeTable`: the table of the marks of two judges who mark independently given the truth.
* `isTable_judgeTable`: for parameters in $[0, 1]$ it is a probability table.
* `agreement_beyond_chance`: for all real parameters, the observed minus the chance agreement is
  $2\pi(1 - \pi)(s_1 + t_1 - 1)(s_2 + t_2 - 1)$ and one minus the chance agreement is
  $r_1(1 - r_2) + r_2(1 - r_1)$, where $r_i = \pi s_i + (1 - \pi)(1 - t_i)$ is the share marked
  positive by judge $i$; this gives kappa.
* `equal_accuracy`: for judges of the same accuracy $a$, the observed agreement $a^2 + (1 - a)^2$
  does not depend on $\pi$, while kappa is $x/(x + a(1 - a))$ with $x = \pi(1 - \pi)(2a - 1)^2$.
* `kappa_falls_with_rare_label`: for $0 < a < 1$ and $0 \le \pi \le 1$, kappa is at most
  $(2a - 1)^2$, with equality exactly when $\pi = 1/2$ or $a = 1/2$; for $a \ne 1/2$ it is smaller
  for the share that is further from $1/2$, and it tends to $0$ as $\pi \to 0$ and as $\pi \to 1$.
* `better_judges_smaller_kappa`: for $1/2 < b < a < 1$, judges of accuracy $a$ agree more often than
  judges of accuracy $b$ at all shares, while their kappa at some share in $(0, 1/2)$ is smaller
  than that of the judges of accuracy $b$ at the share $1/2$.
* `constant_judge`: if $s_2 + t_2 = 1$, kappa is $0$, while a judge that always marks positive
  agrees with a judge that is always right on the share $\pi$ of positive items.

**Reading.** Two judges can agree on 99 % of the items because 99 % of the items are positive: when
they are, a judge that always marks positive agrees with a judge that is always right on 99 % of the
items, and kappa is $0$. Two good judges can have a small kappa for the same reason: judges of
accuracy $9/10$ at the share $1/100$ agree on $41/50$ of the items with kappa $44/669$, about
$0.066$, while judges of accuracy $7/10$ at the share $1/2$ agree on $29/50$ of the items with kappa
$4/25$. Kappa values from collections with different shares of positive items do not compare the
judges by themselves; report the shares, or the sensitivities and specificities. Judges who make
their mistakes on the same items agree more often: two judges that copy one mark of accuracy $a$
agree on every item, against $a^2 + (1 - a)^2$ for independent mistakes (not formalized). Not
claimed: more than two labels, estimates from samples, or that another index is better.

## References

* J. Cohen, "A coefficient of agreement for nominal scales", Educ. Psychol. Meas. 20 (1960) 37–46,
  doi:10.1177/001316446002000104 (not read; unverified).
* A. R. Feinstein and D. V. Cicchetti, *High agreement but low kappa: I. The problems of two
  paradoxes*, Journal of Clinical Epidemiology 43 (1990), 543–549 (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.KappaAndPrevalence

open Filter Topology WantedExt.Biology.StatisticalGenetics.CohenKappaWanted

/-- **The table of the marks of two judges who mark independently given the truth.** Two judges mark
items as positive (mark $0$) or negative (mark $1$). For real numbers $\pi, s_1, t_1, s_2, t_2$, put
$A_i = (s_i, 1 - s_i)$ and $B_i = (1 - t_i, t_i)$, and give the pair of marks $(u, v)$ the weight
$P(u, v) = \pi A_1(u) A_2(v) + (1 - \pi) B_1(u) B_2(v)$. For numbers in $[0, 1]$ it is the
probability that judge $1$ gives the mark $u$ and judge $2$ the mark $v$, when a share $\pi$ of the
items is positive and, given the truth of an item, the two judges mark independently, judge $i$
marking a positive item positive with probability $s_i$ and a negative item negative with
probability $t_i$.

Source: introduced here. -/
noncomputable def judgeTable (p s₁ t₁ s₂ t₂ : ℝ) : Fin 2 → Fin 2 → ℝ := fun i j =>
  p * ![s₁, 1 - s₁] i * ![s₂, 1 - s₂] j + (1 - p) * ![1 - t₁, t₁] i * ![1 - t₂, t₂] j

-- The diagonal, the margins and the chance agreement of the table, written out.
private theorem observed_judgeTable (p s₁ t₁ s₂ t₂ : ℝ) :
    observed (judgeTable p s₁ t₁ s₂ t₂) =
      p * (s₁ * s₂ + (1 - s₁) * (1 - s₂)) + (1 - p) * ((1 - t₁) * (1 - t₂) + t₁ * t₂) := by
  simp only [observed, judgeTable, Fin.sum_univ_two]
  simp
  ring

private theorem chance_judgeTable (p s₁ t₁ s₂ t₂ : ℝ) :
    chance (judgeTable p s₁ t₁ s₂ t₂) =
      (p * s₁ + (1 - p) * (1 - t₁)) * (p * s₂ + (1 - p) * (1 - t₂)) +
        (1 - (p * s₁ + (1 - p) * (1 - t₁))) * (1 - (p * s₂ + (1 - p) * (1 - t₂))) := by
  simp only [chance, rowMargin, colMargin, judgeTable, Fin.sum_univ_two]
  simp
  ring

/-- **For $\pi, s_1, t_1, s_2, t_2$ in $[0, 1]$, the table of two judges who mark independently
given the truth is a probability table.** Two judges mark items as positive (mark $0$) or negative
(mark $1$). For real numbers $\pi, s_1, t_1, s_2, t_2$, put $A_i = (s_i, 1 - s_i)$ and
$B_i = (1 - t_i, t_i)$, and give the pair of marks $(u, v)$ the weight
$P(u, v) = \pi A_1(u) A_2(v) + (1 - \pi) B_1(u) B_2(v)$. If all five numbers lie in $[0, 1]$, then
the four weights are nonnegative and their sum is $1$.

Source: derived here. -/
theorem isTable_judgeTable {p s₁ t₁ s₂ t₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hs₁0 : 0 ≤ s₁) (hs₁1 : s₁ ≤ 1) (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1)
    (hs₂0 : 0 ≤ s₂) (hs₂1 : s₂ ≤ 1) (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1) :
    IsTable (judgeTable p s₁ t₁ s₂ t₂) := by
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : 0 ≤ 1 - s₁ := by linarith
  have h3 : 0 ≤ 1 - t₁ := by linarith
  have h4 : 0 ≤ 1 - s₂ := by linarith
  have h5 : 0 ≤ 1 - t₂ := by linarith
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp only [judgeTable, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> positivity
  · simp only [judgeTable, Fin.sum_univ_two]
    simp
    ring

/-- **For two judges who mark independently given the truth, the observed minus the chance agreement
is $2\pi(1 - \pi)(s_1 + t_1 - 1)(s_2 + t_2 - 1)$, for all real parameters.** Two judges mark items
as positive (mark $0$) or negative (mark $1$). For real numbers $\pi, s_1, t_1, s_2, t_2$, put
$A_i = (s_i, 1 - s_i)$ and $B_i = (1 - t_i, t_i)$, and give the pair of marks $(u, v)$ the weight
$P(u, v) = \pi A_1(u) A_2(v) + (1 - \pi) B_1(u) B_2(v)$. The observed agreement is
$p_o = P(0, 0) + P(1, 1)$; with the row sums $P(u, 0) + P(u, 1)$ and the column sums
$P(0, v) + P(1, v)$, the chance agreement $p_e$ is the sum over $u$ of the row sum times the column
sum at $u$, and Cohen's kappa is $\kappa = (p_o - p_e)/(1 - p_e)$, read as $0$ when $p_e = 1$. Put
$r_i = \pi s_i + (1 - \pi)(1 - t_i)$.

1. The row sum at $0$ is $r_1$ and the column sum at $0$ is $r_2$: for numbers in $[0, 1]$, $r_i$ is
   the share of the items that judge $i$ marks positive.
2. $p_o - p_e = 2\pi(1 - \pi)(s_1 + t_1 - 1)(s_2 + t_2 - 1)$.
3. $1 - p_e = r_1(1 - r_2) + r_2(1 - r_1)$.
4. $\kappa = 2\pi(1 - \pi)(s_1 + t_1 - 1)(s_2 + t_2 - 1)/(r_1(1 - r_2) + r_2(1 - r_1))$.

Source: derived here. Background: J. Cohen, "A coefficient of agreement for nominal scales", Educ.
Psychol. Meas. 20 (1960) 37–46, doi:10.1177/001316446002000104 (not read; unverified). -/
theorem agreement_beyond_chance (p s₁ t₁ s₂ t₂ : ℝ) :
    rowMargin (judgeTable p s₁ t₁ s₂ t₂) 0 = p * s₁ + (1 - p) * (1 - t₁) ∧
    colMargin (judgeTable p s₁ t₁ s₂ t₂) 0 = p * s₂ + (1 - p) * (1 - t₂) ∧
    observed (judgeTable p s₁ t₁ s₂ t₂) - chance (judgeTable p s₁ t₁ s₂ t₂) =
      2 * p * (1 - p) * (s₁ + t₁ - 1) * (s₂ + t₂ - 1) ∧
    1 - chance (judgeTable p s₁ t₁ s₂ t₂) =
      (p * s₁ + (1 - p) * (1 - t₁)) * (1 - (p * s₂ + (1 - p) * (1 - t₂))) +
        (p * s₂ + (1 - p) * (1 - t₂)) * (1 - (p * s₁ + (1 - p) * (1 - t₁))) ∧
    kappa (judgeTable p s₁ t₁ s₂ t₂) =
      2 * p * (1 - p) * (s₁ + t₁ - 1) * (s₂ + t₂ - 1) /
        ((p * s₁ + (1 - p) * (1 - t₁)) * (1 - (p * s₂ + (1 - p) * (1 - t₂))) +
          (p * s₂ + (1 - p) * (1 - t₂)) * (1 - (p * s₁ + (1 - p) * (1 - t₁)))) := by
  have h3 : observed (judgeTable p s₁ t₁ s₂ t₂) - chance (judgeTable p s₁ t₁ s₂ t₂) =
      2 * p * (1 - p) * (s₁ + t₁ - 1) * (s₂ + t₂ - 1) := by
    rw [observed_judgeTable, chance_judgeTable]
    ring
  have h4 : 1 - chance (judgeTable p s₁ t₁ s₂ t₂) =
      (p * s₁ + (1 - p) * (1 - t₁)) * (1 - (p * s₂ + (1 - p) * (1 - t₂))) +
        (p * s₂ + (1 - p) * (1 - t₂)) * (1 - (p * s₁ + (1 - p) * (1 - t₁))) := by
    rw [chance_judgeTable]
    ring
  refine ⟨?_, ?_, h3, h4, ?_⟩
  · simp only [rowMargin, judgeTable, Fin.sum_univ_two]
    simp
    ring
  · simp only [colMargin, judgeTable, Fin.sum_univ_two]
    simp
    ring
  · rw [kappa, h3, h4]

/-- **For two judges of the same accuracy $a$ who mark independently given the truth, the observed
agreement is $a^2 + (1 - a)^2$ for every share $\pi$ of positive items, while kappa is
$x/(x + a(1 - a))$ with $x = \pi(1 - \pi)(2a - 1)^2$, for all real $\pi$ and $a$.** Two judges mark
items as positive (mark $0$) or negative (mark $1$). For real numbers $\pi, s_1, t_1, s_2, t_2$, put
$A_i = (s_i, 1 - s_i)$ and $B_i = (1 - t_i, t_i)$, and give the pair of marks $(u, v)$ the weight
$P(u, v) = \pi A_1(u) A_2(v) + (1 - \pi) B_1(u) B_2(v)$. Here $s_1 = t_1 = s_2 = t_2 = a$. The
observed agreement is $p_o = P(0, 0) + P(1, 1)$; with the row sums $P(u, 0) + P(u, 1)$ and the
column sums $P(0, v) + P(1, v)$, the chance agreement $p_e$ is the sum over $u$ of the row sum times
the column sum at $u$, and Cohen's kappa is $\kappa = (p_o - p_e)/(1 - p_e)$, read as $0$ when
$p_e = 1$. Put $r = \pi a + (1 - \pi)(1 - a)$.

1. $p_o = a^2 + (1 - a)^2$.
2. $r(1 - r) = x + a(1 - a)$.
3. $\kappa = x/(x + a(1 - a))$.

Source: derived here, except for two values of item 3: the value $\kappa = 1$ for $a \in \{0, 1\}$
and $0 < \pi < 1$, where the agreement is perfect, is a case of the theorem that kappa is $1$
exactly when the agreement is perfect, and the value $\kappa = 0$ for $a = 1/2$ and
$0 \le \pi \le 1$, and for $0 < a < 1$ and $\pi \in \{0, 1\}$, is a case of the theorem that kappa
is $0$ when the table is the product of its margins and the chance agreement is below $1$: J. Cohen,
"A coefficient of agreement for nominal scales", Educ. Psychol. Meas. 20 (1960) 37–46,
doi:10.1177/001316446002000104 (not read; unverified). Background: A. R. Feinstein and D. V.
Cicchetti, *High agreement but low kappa: I. The problems of two paradoxes*, Journal of Clinical
Epidemiology 43 (1990), 543–549 (not read; unverified). -/
theorem equal_accuracy (p a : ℝ) :
    observed (judgeTable p a a a a) = a ^ 2 + (1 - a) ^ 2 ∧
    (p * a + (1 - p) * (1 - a)) * (1 - (p * a + (1 - p) * (1 - a))) =
      p * (1 - p) * (2 * a - 1) ^ 2 + a * (1 - a) ∧
    kappa (judgeTable p a a a a) =
      p * (1 - p) * (2 * a - 1) ^ 2 / (p * (1 - p) * (2 * a - 1) ^ 2 + a * (1 - a)) := by
  obtain ⟨-, -, -, -, hk⟩ := agreement_beyond_chance p a a a a
  refine ⟨?_, by ring, ?_⟩
  · rw [observed_judgeTable]
    ring
  · rw [hk]
    rw [show 2 * p * (1 - p) * (a + a - 1) * (a + a - 1) =
        2 * (p * (1 - p) * (2 * a - 1) ^ 2) by ring,
      show (p * a + (1 - p) * (1 - a)) * (1 - (p * a + (1 - p) * (1 - a))) +
        (p * a + (1 - p) * (1 - a)) * (1 - (p * a + (1 - p) * (1 - a))) =
        2 * (p * (1 - p) * (2 * a - 1) ^ 2 + a * (1 - a)) by ring]
    exact mul_div_mul_left _ _ two_ne_zero

/-- **For two judges of the same accuracy $a$ with $0 < a < 1$ who mark independently given the
truth, kappa is at most $(2a - 1)^2$, with equality exactly when the share $\pi$ of positive items
is $1/2$ or $a = 1/2$; for $a \ne 1/2$ it is smaller for the share that is further from $1/2$, and
it tends to $0$ as $\pi \to 0$ and as $\pi \to 1$.** Two judges mark items as positive (mark $0$) or
negative (mark $1$). For real numbers $\pi, s_1, t_1, s_2, t_2$, put $A_i = (s_i, 1 - s_i)$ and
$B_i = (1 - t_i, t_i)$, and give the pair of marks $(u, v)$ the weight
$P(u, v) = \pi A_1(u) A_2(v) + (1 - \pi) B_1(u) B_2(v)$. Here $s_1 = t_1 = s_2 = t_2 = a$, and
$\kappa(\pi)$ is Cohen's kappa of the table as a function of $\pi$. The observed agreement is
$p_o = P(0, 0) + P(1, 1)$; with the row sums $P(u, 0) + P(u, 1)$ and the column sums
$P(0, v) + P(1, v)$, the chance agreement $p_e$ is the sum over $u$ of the row sum times the column
sum at $u$, and Cohen's kappa is $\kappa = (p_o - p_e)/(1 - p_e)$, read as $0$ when $p_e = 1$.

1. For $0 \le \pi \le 1$: $0 \le \kappa(\pi) \le \pi(1 - \pi)(2a - 1)^2/(a(1 - a))$ and
   $\kappa(\pi) \le (2a - 1)^2$.
2. For $0 \le \pi \le 1$: $\kappa(\pi) = (2a - 1)^2$ if and only if $\pi = 1/2$ or $a = 1/2$.
3. If $a \ne 1/2$, $0 \le \pi, \pi' \le 1$ and $|\pi - 1/2| < |\pi' - 1/2|$, then
   $\kappa(\pi') < \kappa(\pi)$.
4. $\kappa(\pi) \to 0$ as $\pi \to 0$ and as $\pi \to 1$, over all real $\pi$.

Source: derived here, except that the value $\kappa(\pi) = 0$ at $\pi \in \{0, 1\}$, implied by item
1, and the value $\kappa(\pi) = 0$ at $a = 1/2$ in item 2 are cases of the theorem that kappa is $0$
when the table is the product of its margins and the chance agreement is below $1$: J. Cohen, "A
coefficient of agreement for nominal scales", Educ. Psychol. Meas. 20 (1960) 37–46,
doi:10.1177/001316446002000104 (not read; unverified). Background: A. R. Feinstein and D. V.
Cicchetti, *High agreement but low kappa: I. The problems of two paradoxes*, Journal of Clinical
Epidemiology 43 (1990), 543–549 (not read; unverified). -/
theorem kappa_falls_with_rare_label {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∀ p, 0 ≤ p → p ≤ 1 →
      0 ≤ kappa (judgeTable p a a a a) ∧
      kappa (judgeTable p a a a a) ≤ p * (1 - p) * (2 * a - 1) ^ 2 / (a * (1 - a)) ∧
      kappa (judgeTable p a a a a) ≤ (2 * a - 1) ^ 2) ∧
    (∀ p, 0 ≤ p → p ≤ 1 →
      (kappa (judgeTable p a a a a) = (2 * a - 1) ^ 2 ↔ p = 1 / 2 ∨ a = 1 / 2)) ∧
    (a ≠ 1 / 2 → ∀ p q, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → |p - 1 / 2| < |q - 1 / 2| →
      kappa (judgeTable q a a a a) < kappa (judgeTable p a a a a)) ∧
    Tendsto (fun p => kappa (judgeTable p a a a a)) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun p => kappa (judgeTable p a a a a)) (𝓝 1) (𝓝 0) := by
  have hc : 0 < a * (1 - a) := mul_pos ha0 (by linarith)
  have hk : ∀ p, kappa (judgeTable p a a a a) =
      p * (1 - p) * (2 * a - 1) ^ 2 / (p * (1 - p) * (2 * a - 1) ^ 2 + a * (1 - a)) :=
    fun p => (equal_accuracy p a).2.2
  have hd : (2 * a - 1) ^ 2 = 1 - 4 * (a * (1 - a)) := by ring
  have hx : ∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ p * (1 - p) * (2 * a - 1) ^ 2 := fun p h0 h1 =>
    mul_nonneg (mul_nonneg h0 (by linarith)) (sq_nonneg _)
  have hx4 : ∀ p, 4 * (p * (1 - p) * (2 * a - 1) ^ 2) ≤ (2 * a - 1) ^ 2 := fun p => by
    nlinarith [sq_nonneg (2 * p - 1), sq_nonneg (2 * a - 1),
      mul_nonneg (sq_nonneg (2 * p - 1)) (sq_nonneg (2 * a - 1))]
  refine ⟨fun p hp0 hp1 => ?_, fun p hp0 hp1 => ?_, fun ha p q hp0 hp1 hq0 hq1 hpq => ?_, ?_, ?_⟩
  · have h0 := hx p hp0 hp1
    have hpos : 0 < p * (1 - p) * (2 * a - 1) ^ 2 + a * (1 - a) := by linarith
    rw [hk]
    refine ⟨div_nonneg h0 hpos.le, div_le_div_of_nonneg_left h0 hc (by linarith), ?_⟩
    rw [div_le_iff₀ hpos]
    nlinarith [hx4 p]
  · have h0 := hx p hp0 hp1
    have hpos : 0 < p * (1 - p) * (2 * a - 1) ^ 2 + a * (1 - a) := by linarith
    have key : (2 * a - 1) ^ 2 * (p * (1 - p) * (2 * a - 1) ^ 2 + a * (1 - a)) -
        p * (1 - p) * (2 * a - 1) ^ 2 = a * (1 - a) * ((2 * a - 1) ^ 2 * (2 * p - 1) ^ 2) := by
      ring
    rw [hk, div_eq_iff hpos.ne']
    constructor
    · intro h
      have h' : a * (1 - a) * ((2 * a - 1) ^ 2 * (2 * p - 1) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hc.ne') with h'' | h''
      · right
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h''
        linarith
      · left
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h''
        linarith
    · rintro (rfl | rfl) <;> linarith
  · have hd0 : 0 < (2 * a - 1) ^ 2 := by
      have : 2 * a - 1 ≠ 0 := fun h => ha (by linarith)
      positivity
    have hsq : (p - 1 / 2) ^ 2 < (q - 1 / 2) ^ 2 := by
      rw [← sq_abs (p - 1 / 2), ← sq_abs (q - 1 / 2)]
      exact pow_lt_pow_left₀ hpq (abs_nonneg _) two_ne_zero
    have hxq := hx q hq0 hq1
    have hxp := hx p hp0 hp1
    have hlt : q * (1 - q) * (2 * a - 1) ^ 2 < p * (1 - p) * (2 * a - 1) ^ 2 := by
      apply mul_lt_mul_of_pos_right _ hd0
      nlinarith
    rw [hk, hk, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · rw [show (fun p => kappa (judgeTable p a a a a)) = _ from funext hk]
    have hf : ContinuousAt (fun p : ℝ => p * (1 - p) * (2 * a - 1) ^ 2 /
        (p * (1 - p) * (2 * a - 1) ^ 2 + a * (1 - a))) 0 := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      change (0 : ℝ) * (1 - 0) * (2 * a - 1) ^ 2 + a * (1 - a) ≠ 0
      rw [show (0 : ℝ) * (1 - 0) * (2 * a - 1) ^ 2 + a * (1 - a) = a * (1 - a) by ring]
      exact hc.ne'
    convert hf.tendsto using 2
    simp
  · rw [show (fun p => kappa (judgeTable p a a a a)) = _ from funext hk]
    have hf : ContinuousAt (fun p : ℝ => p * (1 - p) * (2 * a - 1) ^ 2 /
        (p * (1 - p) * (2 * a - 1) ^ 2 + a * (1 - a))) 1 := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      change (1 : ℝ) * (1 - 1) * (2 * a - 1) ^ 2 + a * (1 - a) ≠ 0
      rw [show (1 : ℝ) * (1 - 1) * (2 * a - 1) ^ 2 + a * (1 - a) = a * (1 - a) by ring]
      exact hc.ne'
    convert hf.tendsto using 2
    simp

/-- **For $1/2 < b < a < 1$, two judges of accuracy $a$ who mark independently given the truth agree
more often than two such judges of accuracy $b$ at all shares of positive items, while their kappa
at some share $\pi$ with $0 < \pi < 1/2$ is smaller than the kappa of the judges of accuracy $b$ at
the share $1/2$.** Two judges mark items as positive (mark $0$) or negative (mark $1$). For real
numbers $\pi, s_1, t_1, s_2, t_2$, put $A_i = (s_i, 1 - s_i)$ and $B_i = (1 - t_i, t_i)$, and give
the pair of marks $(u, v)$ the weight $P(u, v) = \pi A_1(u) A_2(v) + (1 - \pi) B_1(u) B_2(v)$. For
an accuracy $c$, write $p_o(c, \pi)$ and $\kappa(c, \pi)$ for the observed agreement and Cohen's
kappa of the table with $s_1 = t_1 = s_2 = t_2 = c$. The observed agreement is
$p_o = P(0, 0) + P(1, 1)$; with the row sums $P(u, 0) + P(u, 1)$ and the column sums
$P(0, v) + P(1, v)$, the chance agreement $p_e$ is the sum over $u$ of the row sum times the column
sum at $u$, and Cohen's kappa is $\kappa = (p_o - p_e)/(1 - p_e)$, read as $0$ when $p_e = 1$.

1. $p_o(b, \pi') < p_o(a, \pi)$ for all real $\pi$ and $\pi'$.
2. Some $\pi$ with $0 < \pi < 1/2$ has $\kappa(a, \pi) < \kappa(b, 1/2)$.

Source: derived here. Background: A. R. Feinstein and D. V. Cicchetti, *High agreement but low
kappa: I. The problems of two paradoxes*, Journal of Clinical Epidemiology 43 (1990), 543–549 (not
read; unverified). -/
theorem better_judges_smaller_kappa {a b : ℝ} (hb : 1 / 2 < b) (hba : b < a) (ha : a < 1) :
    (∀ p q, observed (judgeTable q b b b b) < observed (judgeTable p a a a a)) ∧
    ∃ p, 0 < p ∧ p < 1 / 2 ∧
      kappa (judgeTable p a a a a) < kappa (judgeTable (1 / 2) b b b b) := by
  refine ⟨fun p q => ?_, ?_⟩
  · rw [(equal_accuracy p a).1, (equal_accuracy q b).1]
    nlinarith
  · have hc : 0 < a * (1 - a) := mul_pos (by linarith) (by linarith)
    have hc4 : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * a - 1)]
    have hdb : 0 < (2 * b - 1) ^ 2 := by
      have : 2 * b - 1 ≠ 0 := by intro h; linarith
      positivity
    have hdb1 : (2 * b - 1) ^ 2 ≤ 1 := by nlinarith
    have hda1 : (2 * a - 1) ^ 2 ≤ 1 := by nlinarith
    have hb2 : kappa (judgeTable (1 / 2) b b b b) = (2 * b - 1) ^ 2 :=
      ((kappa_falls_with_rare_label (by linarith : 0 < b) (by linarith : b < 1)).2.1
        (1 / 2) (by norm_num) (by norm_num)).2 (Or.inl rfl)
    set p := a * (1 - a) * (2 * b - 1) ^ 2 / 2 with hp
    have hp0 : 0 < p := by positivity
    have hp1 : p ≤ 1 / 8 := by
      rw [hp]
      nlinarith [mul_le_mul hc4 hdb1 hdb.le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    refine ⟨p, hp0, by linarith, ?_⟩
    have hbound := ((kappa_falls_with_rare_label (by linarith : 0 < a) ha).1 p hp0.le
      (by linarith)).2.1
    rw [hb2]
    calc kappa (judgeTable p a a a a)
        ≤ p * (1 - p) * (2 * a - 1) ^ 2 / (a * (1 - a)) := hbound
      _ ≤ p / (a * (1 - a)) := by
          apply div_le_div_of_nonneg_right _ hc.le
          have : (1 - p) * (2 * a - 1) ^ 2 ≤ 1 := by
            nlinarith [sq_nonneg (2 * a - 1)]
          nlinarith
      _ = (2 * b - 1) ^ 2 / 2 := by
          have ha0 : a ≠ 0 := by linarith
          have ha1 : 1 - a ≠ 0 := by linarith
          rw [hp]
          field_simp
      _ < (2 * b - 1) ^ 2 := by linarith

/-- **For two judges who mark independently given the truth, if $s_2 + t_2 = 1$ the observed
agreement equals the chance agreement and kappa is $0$, for all real parameters, while a judge that
is always right and a judge that always marks positive agree with weight $\pi$.** Two judges mark
items as positive (mark $0$) or negative (mark $1$). For real numbers $\pi, s_1, t_1, s_2, t_2$, put
$A_i = (s_i, 1 - s_i)$ and $B_i = (1 - t_i, t_i)$, and give the pair of marks $(u, v)$ the weight
$P(u, v) = \pi A_1(u) A_2(v) + (1 - \pi) B_1(u) B_2(v)$. The observed agreement is
$p_o = P(0, 0) + P(1, 1)$; with the row sums $P(u, 0) + P(u, 1)$ and the column sums
$P(0, v) + P(1, v)$, the chance agreement $p_e$ is the sum over $u$ of the row sum times the column
sum at $u$, and Cohen's kappa is $\kappa = (p_o - p_e)/(1 - p_e)$, read as $0$ when $p_e = 1$.

1. If $s_2 + t_2 = 1$, then $p_o = p_e$.
2. If $s_2 + t_2 = 1$, then $\kappa = 0$.
3. For $s_1 = t_1 = s_2 = 1$ and $t_2 = 0$, $p_o = \pi$.

Source: derived here, except that for numbers in $[0, 1]$ with $p_e < 1$ item 2 is a case of the
theorem that kappa is $0$ when the table is the product of its margins: J. Cohen, "A coefficient of
agreement for nominal scales", Educ. Psychol. Meas. 20 (1960) 37–46, doi:10.1177/001316446002000104
(not read; unverified). Background: A. R. Feinstein and D. V. Cicchetti, *High agreement but low
kappa: I. The problems of two paradoxes*, Journal of Clinical Epidemiology 43 (1990), 543–549 (not
read; unverified). -/
theorem constant_judge (p s₁ t₁ s₂ t₂ : ℝ) (h : s₂ + t₂ = 1) :
    observed (judgeTable p s₁ t₁ s₂ t₂) = chance (judgeTable p s₁ t₁ s₂ t₂) ∧
    kappa (judgeTable p s₁ t₁ s₂ t₂) = 0 ∧
    observed (judgeTable p 1 1 1 0) = p := by
  obtain ⟨-, -, h3, -, -⟩ := agreement_beyond_chance p s₁ t₁ s₂ t₂
  have h0 : observed (judgeTable p s₁ t₁ s₂ t₂) - chance (judgeTable p s₁ t₁ s₂ t₂) = 0 := by
    rw [h3, show s₂ + t₂ - 1 = 0 by linarith, mul_zero]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [kappa, h0, zero_div]
  · rw [observed_judgeTable]
    ring

end Domains.Biology.StatisticalGenetics.KappaAndPrevalence
