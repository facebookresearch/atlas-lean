/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import MathlibExt.Algebra.Order.BigOperators.WeightedCauchySchwarzEquality

/-!
# Comparing very different players through intermediate ones

In the Bradley–Terry model the first of two players wins a comparison with the probability
$\sigma(\Delta) = 1/(1 + e^{-\Delta})$, where $\Delta$ is the difference of their scores. If
$|\Delta|$ is large, the stronger player almost always wins, and a comparison says little on how
large $\Delta$ is: the information of one comparison,
$\sigma(\Delta)(1 - \sigma(\Delta)) = 1/(4\cosh^2(\Delta/2))$, decays like $e^{-|\Delta|}$. How
should $m$ comparisons be used to measure a large difference? Through intermediate players?

A ladder has $L$ rungs with the differences $\Delta_1, \dots, \Delta_L$, of sum $\Delta$, and $m_i$
comparisons on the rung $i$, real numbers here, $m$ in all. Its precision is measured by the sum of
the inverse informations $S = \sum_i 1/(m_i \sigma(\Delta_i)(1 - \sigma(\Delta_i)))$
(`ladderVariance`), with $x/0 = 0$. When every $m_i$ is positive, this is the variance that a sum
of independent efficient estimates of the differences of the rungs would have, a benchmark for
large numbers of comparisons; for other real $m_i$ it is only a formula. The direct comparison is
the ladder with one rung.

## Results

* `ladderVariance_ge`: $S = \sum_i (2\cosh(\Delta_i/2))^2/m_i$. If $m_i > 0$ for every $i$, then
  $S \ge (\sum_i 2\cosh(\Delta_i/2))^2/m$, with equality exactly for $m_i$ proportional to
  $\cosh(\Delta_i/2)$, and this bound is at least $(2L\cosh(\Delta/(2L)))^2/m$, which is at least
  $2\Delta^2/m$. Equal rungs with equal numbers of comparisons attain $(2L\cosh(\Delta/(2L)))^2/m$.
* `two_rungs_lt_direct_iff`: for $m > 0$, two equal rungs with $m/2$ comparisons each, the best
  allocation for them, have a smaller sum than $m$ direct comparisons if and only if
  $|\Delta| > 4\,\mathrm{arcosh}((1 + \sqrt 3)/2)$.
* `direct_vs_short_rungs`: for $m \ge 0$, the direct comparison has $S \ge e^{|\Delta|}/m$, while
  $L = \max(1, \lceil |\Delta|/2 \rceil)$ equal rungs, of size at most $2$, with $m/L$ comparisons
  each have $S \le (2L\cosh 1)^2/m \le \cosh(1)^2(|\Delta| + 2)^2/m$.

To rank players or models of very different strength, compare neighbours. For $m > 0$ comparisons
spread equally over $\max(1, \lceil |\Delta|/2 \rceil)$ equal rungs, the standard error $\sqrt S$
grows linearly with $|\Delta|$, between $\sqrt 2|\Delta|/\sqrt m$ and
$\cosh(1)(|\Delta| + 2)/\sqrt m$, instead of exponentially, at least $e^{|\Delta|/2}/\sqrt m$, for
the direct comparison. (With a fixed number of rungs it still grows exponentially.) For
$\Delta = 8$ the direct comparison has $\sqrt S \approx 54.6/\sqrt m$ and three equal rungs
$12.2/\sqrt m$ (not formalized). One intermediate player at the middle pays when $|\Delta|$ is
above about $3.33$, a win probability of about $0.965$ for the stronger player (not formalized). A
given ladder can be used without knowing the scores of its players: each difference of a rung is
estimated from the comparisons on that rung, and the sum of these estimates is an estimate of
$\Delta$, since the differences add up to $\Delta$; the precision and the best allocation depend on
the differences (not formalized). Nothing is claimed on the law of estimates from finitely many
comparisons, nor on how to find intermediate players with short rungs.

## Implementation notes

The information $\sigma(\Delta)(1 - \sigma(\Delta))$ is the Fisher information of one item of the
two-parameter logistic model with discrimination $1$ and difficulty $0$, computed in
`MathlibExt.Probability.Statistics.Measurement.vector_fisherInformation_twoPL`; the tests derive it.
The bound by $(\sum_i 2\cosh(\Delta_i/2))^2/m$ and its equality case are the weighted Cauchy–Schwarz
inequality `Finset.sq_sum_abs_le_sum_sq_div_and_eq_iff`; the bound by equal rungs is Jensen's
inequality for the convex function $\cosh$; and $2\Delta^2/m$ comes from
$\cosh u \ge 1 + u^2/2 \ge \sqrt 2|u|$.

## References

* R. A. Bradley and M. E. Terry, *Rank Analysis of Incomplete Block Designs: I. The Method of Paired
  Comparisons*, Biometrika 39, 1952 (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.ComparisonLadder

open Real Finset

-- `(2 cosh (x/2))² = e^x + 2 + e^{-x}`.
private theorem two_cosh_half_sq (x : ℝ) : (2 * cosh (x / 2)) ^ 2 = exp x + 2 + exp (-x) := by
  rw [cosh_eq]
  have h1 : exp x = exp (x / 2) * exp (x / 2) := by rw [← exp_add]; ring_nf
  have h2 : exp (-x) = exp (-(x / 2)) * exp (-(x / 2)) := by rw [← exp_add]; ring_nf
  have h3 : exp (x / 2) * exp (-(x / 2)) = 1 := by rw [← exp_add]; simp
  rw [h1, h2]
  linear_combination 2 * h3

-- The inverse of the information `σ(x)(1 - σ(x))` of a comparison is `(2 cosh (x/2))²`.
private theorem inv_information (x : ℝ) :
    1 / (sigmoid x * (1 - sigmoid x)) = (2 * cosh (x / 2)) ^ 2 := by
  rw [two_cosh_half_sq, ← sigmoid_neg, sigmoid_def, sigmoid_def, neg_neg]
  have ha := exp_pos x
  have hb := exp_pos (-x)
  have hab : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  field_simp
  linear_combination hab

-- The hyperbolic cosine is convex.
private theorem convexOn_cosh : ConvexOn ℝ Set.univ cosh := by
  refine MonotoneOn.convexOn_of_deriv convex_univ continuous_cosh.continuousOn
    differentiable_cosh.differentiableOn ?_
  rw [Real.deriv_cosh]
  exact sinh_strictMono.monotone.monotoneOn _

-- `√2 |u| ≤ cosh u`, from `1 + u²/2 ≤ cosh u`.
private theorem sqrt_two_mul_abs_le_cosh (u : ℝ) : √2 * |u| ≤ cosh u := by
  have h := sum_le_hasSum (range 2)
    (fun n _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity)) (hasSum_cosh u)
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num at h
  have hs := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [sq_nonneg (|u| - √2), sq_abs u]

/-- **The sum of the inverse informations of a ladder.** Let $L$ be a natural number,
$\Delta_1, \dots, \Delta_L$ real numbers, the differences of the rungs, and $m_1, \dots, m_L$ real
numbers, the numbers of comparisons on the rungs. With $\sigma(x) = 1/(1 + e^{-x})$, the information
of one comparison at the difference $\Delta$ is $\sigma(\Delta)(1 - \sigma(\Delta))$, and the ladder
has the sum $S = \sum_i 1/(m_i \sigma(\Delta_i)(1 - \sigma(\Delta_i)))$, with $x/0 = 0$. When
every $m_i$ is positive, it is the variance that a sum of independent efficient estimates of
$\Delta_1, \dots, \Delta_L$ from $m_1, \dots, m_L$ comparisons would have.

Source: introduced here, for the Bradley–Terry model of R. A. Bradley and M. E. Terry, *Rank
Analysis of Incomplete Block Designs: I. The Method of Paired Comparisons*, Biometrika 39, 1952
(not read; unverified). -/
noncomputable def ladderVariance {L : ℕ} (Δ m : Fin L → ℝ) : ℝ :=
  ∑ i, 1 / (m i * (sigmoid (Δ i) * (1 - sigmoid (Δ i))))

-- The sum of the inverse informations in terms of hyperbolic cosines.
private theorem ladderVariance_eq {L : ℕ} (Δ m : Fin L → ℝ) :
    ladderVariance Δ m = ∑ i, (2 * cosh (Δ i / 2)) ^ 2 / m i := by
  unfold ladderVariance
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (m i), ← div_div, inv_information]

/-- **For a ladder of differences $\Delta_1, \dots, \Delta_L$ with $m_i > 0$ comparisons on the rung
$i$, $m$ in all, the sum of the inverse informations is at least $(\sum_i 2\cosh(\Delta_i/2))^2/m$,
with equality exactly for $m_i$ proportional to $\cosh(\Delta_i/2)$, and at least
$(2L\cosh(\Delta/(2L)))^2/m$ with $\Delta = \sum_i \Delta_i$, a value attained by equal rungs with
equal numbers of comparisons and itself at least $2\Delta^2/m$.** With $\sigma(x) = 1/(1 + e^{-x})$,
the information of one comparison at the difference $\Delta$ is
$\sigma(\Delta)(1 - \sigma(\Delta))$, and the sum of the inverse informations of a ladder with the
differences $\Delta_1, \dots, \Delta_L$ and the numbers of comparisons $m_1, \dots, m_L$, real
numbers here, is $S = \sum_i 1/(m_i \sigma(\Delta_i)(1 - \sigma(\Delta_i)))$, with $x/0 = 0$. Let
$L$ be a natural number, $\Delta_1, \dots, \Delta_L$ real numbers with sum $\Delta$ and
$m_1, \dots, m_L$ real numbers with sum $m$. Then:

1. $S = \sum_i (2\cosh(\Delta_i/2))^2/m_i$;
2. if $m_i > 0$ for every $i$, then $S \ge (\sum_i 2\cosh(\Delta_i/2))^2/m$;
3. under the same condition, $S = (\sum_i 2\cosh(\Delta_i/2))^2/m$ if and only if
   $m_i = m\cosh(\Delta_i/2)/\sum_j \cosh(\Delta_j/2)$ for every $i$;
4. if $m \ge 0$, then $(\sum_i 2\cosh(\Delta_i/2))^2/m \ge (2L\cosh(\Delta/(2L)))^2/m$;
5. if $m \ge 0$, then $(2L\cosh(\Delta/(2L)))^2/m \ge 2\Delta^2/m$;
6. for all real numbers $D$ and $M$, the ladder of $L$ rungs $D/L$ with $M/L$ comparisons each has
   $S = (2L\cosh(D/(2L)))^2/M$.

Source: derived here. Background: R. A. Bradley and M. E. Terry, *Rank Analysis of Incomplete Block
Designs: I. The Method of Paired Comparisons*, Biometrika 39, 1952 (not read; unverified). -/
theorem ladderVariance_ge {L : ℕ} (Δ m : Fin L → ℝ) :
    ladderVariance Δ m = ∑ i, (2 * cosh (Δ i / 2)) ^ 2 / m i ∧
    ((∀ i, 0 < m i) →
      (∑ i, 2 * cosh (Δ i / 2)) ^ 2 / ∑ i, m i ≤ ladderVariance Δ m ∧
      (ladderVariance Δ m = (∑ i, 2 * cosh (Δ i / 2)) ^ 2 / ∑ i, m i ↔
        ∀ i, m i = (∑ j, m j) * cosh (Δ i / 2) / ∑ j, cosh (Δ j / 2))) ∧
    (0 ≤ ∑ i, m i →
      (2 * L * cosh ((∑ i, Δ i) / (2 * L))) ^ 2 / ∑ i, m i ≤
        (∑ i, 2 * cosh (Δ i / 2)) ^ 2 / ∑ i, m i ∧
      2 * (∑ i, Δ i) ^ 2 / ∑ i, m i ≤ (2 * L * cosh ((∑ i, Δ i) / (2 * L))) ^ 2 / ∑ i, m i) ∧
    ∀ D M : ℝ, ladderVariance (fun _ : Fin L => D / L) (fun _ => M / L) =
      (2 * L * cosh (D / (2 * L))) ^ 2 / M := by
  have hS := ladderVariance_eq Δ m
  -- the ladder with equal rungs and equal numbers of comparisons
  have hEq : ∀ D M : ℝ, ladderVariance (fun _ : Fin L => D / L) (fun _ => M / L) =
      (2 * L * cosh (D / (2 * L))) ^ 2 / M := by
    intro D M
    rw [ladderVariance_eq]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_div, mul_comm (L : ℝ) 2, div_div_eq_mul_div]
    ring
  set a : Fin L → ℝ := fun i => 2 * cosh (Δ i / 2) with ha
  have ha0 : ∀ i, 0 < a i := fun i => by simp only [ha]; positivity
  -- the bound by the equal ladder and the bound `2 Δ²`
  have hJ : (2 * L * cosh ((∑ i, Δ i) / (2 * L))) ^ 2 ≤ (∑ i, a i) ^ 2 := by
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; simp
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    have hj := convexOn_cosh.map_sum_le (t := univ) (w := fun _ => 1 / (L : ℝ))
      (p := fun i => Δ i / 2) (fun _ _ => by positivity)
      (by simp [sum_const, card_univ]; field_simp) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, ← mul_sum, ← sum_div] at hj
    have e : 1 / (L : ℝ) * ((∑ i, Δ i) / 2) = (∑ i, Δ i) / (2 * L) := by field_simp
    rw [e] at hj
    have hpos : 0 ≤ 2 * L * cosh ((∑ i, Δ i) / (2 * L)) := by positivity
    have hle : 2 * L * cosh ((∑ i, Δ i) / (2 * L)) ≤ ∑ i, a i := by
      simp only [ha, ← mul_sum]
      have := mul_le_mul_of_nonneg_left hj (show (0 : ℝ) ≤ 2 * L by positivity)
      calc 2 * L * cosh ((∑ i, Δ i) / (2 * L)) ≤ 2 * L * (1 / L * ∑ i, cosh (Δ i / 2)) := this
        _ = 2 * ∑ i, cosh (Δ i / 2) := by field_simp
    exact pow_le_pow_left₀ hpos hle 2
  have hT : 2 * (∑ i, Δ i) ^ 2 ≤ (2 * L * cosh ((∑ i, Δ i) / (2 * L))) ^ 2 := by
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; simp
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    have h := sqrt_two_mul_abs_le_cosh ((∑ i, Δ i) / (2 * L))
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * L)] at h
    have h2 : √2 * |∑ i, Δ i| ≤ 2 * L * cosh ((∑ i, Δ i) / (2 * L)) := by
      have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 * L by positivity)
      calc √2 * |∑ i, Δ i| = 2 * L * (√2 * (|∑ i, Δ i| / (2 * L))) := by field_simp
        _ ≤ _ := this
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs] at h3
    exact h3
  refine ⟨hS, fun hm => ?_, fun hM0 =>
    ⟨div_le_div_of_nonneg_right hJ hM0, div_le_div_of_nonneg_right hT hM0⟩, hEq⟩
  -- the weighted Cauchy–Schwarz inequality with its equality case
  have hCS : (∑ i, a i) ^ 2 / ∑ i, m i ≤ ladderVariance Δ m ∧
      (ladderVariance Δ m = (∑ i, a i) ^ 2 / ∑ i, m i ↔
        ∀ i, m i = (∑ j, m j) * cosh (Δ i / 2) / ∑ j, cosh (Δ j / 2)) := by
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; simp [ladderVariance]
    have hMpos : 0 < ∑ i, m i := by
      have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
      exact sum_pos (fun i _ => hm i) univ_nonempty
    have habs : ∀ i, |a i| = a i := fun i => abs_of_pos (ha0 i)
    obtain ⟨h1, h2⟩ := sq_sum_abs_le_sum_sq_div_and_eq_iff a (fun i => m i / ∑ j, m j)
      (fun i => div_pos (hm i) hMpos) (by rw [← sum_div, div_self hMpos.ne'])
      (by
        simp only [habs]
        have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
        exact sum_pos (fun i _ => ha0 i) univ_nonempty)
    simp only [habs] at h1 h2
    have hsum : ∑ i, a i ^ 2 / (m i / ∑ j, m j) = (∑ j, m j) * ladderVariance Δ m := by
      rw [hS, mul_sum]
      exact sum_congr rfl fun i _ => by rw [div_div_eq_mul_div]; ring
    rw [hsum] at h1 h2
    have hA : 0 < ∑ i, a i := by
      have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
      exact sum_pos (fun i _ => ha0 i) univ_nonempty
    refine ⟨by rw [div_le_iff₀ hMpos]; linarith, ?_⟩
    rw [eq_div_iff hMpos.ne', mul_comm, h2]
    refine forall_congr' fun i => ?_
    have hc : ∑ j, a j = 2 * ∑ j, cosh (Δ j / 2) := by simp only [ha, ← mul_sum]
    rw [hc, div_eq_iff hMpos.ne']
    simp only [ha]
    constructor <;> intro h <;> [rw [h]; rw [h]] <;> field_simp
  exact hCS

/-- **For $m > 0$ comparisons two equal rungs with half of them each have a smaller sum than the
direct comparison if and only if $|\Delta| > 4\,\mathrm{arcosh}((1 + \sqrt 3)/2)$.** With
$\sigma(x) = 1/(1 + e^{-x})$, the information of one comparison at the difference $\Delta$ is
$\sigma(\Delta)(1 - \sigma(\Delta))$, and the sum of the inverse informations of a ladder with the
differences $\Delta_1, \dots, \Delta_L$ and the numbers of comparisons $m_1, \dots, m_L$, real
numbers here, is $S = \sum_i 1/(m_i \sigma(\Delta_i)(1 - \sigma(\Delta_i)))$, with $x/0 = 0$. Let
$\Delta$ be a real number and $m > 0$. The direct comparison is the ladder of the single rung
$\Delta$ with $m$ comparisons; the two equal rungs are $\Delta/2$ and $\Delta/2$ with $m/2$
comparisons each. For $y \ge 1$, $\mathrm{arcosh}(y)$ is the number $u \ge 0$ with $\cosh u = y$.
Then the sum of the two equal rungs is smaller than that of the direct comparison if and only if
$|\Delta| > 4\,\mathrm{arcosh}((1 + \sqrt 3)/2)$.

Source: derived here. Background: R. A. Bradley and M. E. Terry, *Rank Analysis of Incomplete Block
Designs: I. The Method of Paired Comparisons*, Biometrika 39, 1952 (not read; unverified). -/
theorem two_rungs_lt_direct_iff {Δ M : ℝ} (hM : 0 < M) :
    ladderVariance ![Δ / 2, Δ / 2] ![M / 2, M / 2] < ladderVariance ![Δ] ![M] ↔
      4 * arcosh ((1 + √3) / 2) < |Δ| := by
  rw [ladderVariance_eq, ladderVariance_eq]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  -- with `c = cosh (Δ/4)`, the comparison is `16 c² < 4 (2c² - 1)²`
  set c := cosh (Δ / 4) with hc
  have hc1 : 1 ≤ c := one_le_cosh _
  have h2 : cosh (Δ / 2) = 2 * c ^ 2 - 1 := by
    rw [show Δ / 2 = 2 * (Δ / 4) by ring, cosh_two_mul, ← hc]
    nlinarith [cosh_sq (Δ / 4)]
  have h4 : Δ / 2 / 2 = Δ / 4 := by ring
  rw [h4, ← hc, h2]
  have hr : 1 ≤ (1 + √3) / 2 := by
    have : 1 ≤ √3 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hs3 := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have key : (2 * c) ^ 2 / (M / 2) + (2 * c) ^ 2 / (M / 2) < (2 * (2 * c ^ 2 - 1)) ^ 2 / M ↔
      (1 + √3) / 2 < c := by
    rw [← add_div, div_div_eq_mul_div, div_lt_div_iff_of_pos_right hM]
    constructor
    · intro h
      by_contra hle
      push Not at hle
      have h0 : 0 ≤ 2 * c ^ 2 - 2 * c - 1 ∨ 2 * c ^ 2 - 2 * c - 1 ≤ 0 := le_total _ _
      nlinarith [sq_nonneg (c - (1 + √3) / 2), mul_nonneg (sub_nonneg.2 hle)
        (show 0 ≤ c - (1 - √3) / 2 by nlinarith)]
    · intro h
      have hpos : 0 < 2 * c ^ 2 - 2 * c - 1 := by
        nlinarith [mul_pos (sub_pos.2 h) (show 0 < c - (1 - √3) / 2 by nlinarith)]
      nlinarith
  have e : (1 + √3) / 2 < c ↔ cosh (arcosh ((1 + √3) / 2)) < cosh (Δ / 4) := by
    rw [cosh_arcosh hr, hc]
  rw [key, e, cosh_lt_cosh, abs_of_nonneg (arcosh_nonneg hr), abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]

/-- **The sum of the direct comparison is at least $e^{|\Delta|}/m$, and that of
$\max(1, \lceil |\Delta|/2 \rceil)$ equal rungs with equal numbers of comparisons at most
$\cosh(1)^2(|\Delta| + 2)^2/m$, for $m \ge 0$.** With $\sigma(x) = 1/(1 + e^{-x})$, the information
of one comparison at the difference $\Delta$ is $\sigma(\Delta)(1 - \sigma(\Delta))$, and the sum of
the inverse informations of a ladder with the differences $\Delta_1, \dots, \Delta_L$ and the
numbers of comparisons $m_1, \dots, m_L$, real numbers here, is
$S = \sum_i 1/(m_i \sigma(\Delta_i)(1 - \sigma(\Delta_i)))$, with $x/0 = 0$. Let $\Delta$ and $m$ be
real numbers, and let $L = \max(1, \lceil |\Delta|/2 \rceil)$, where $\lceil x \rceil$ is the least
integer at least $x$. Then:

1. $|\Delta|/L \le 2$: the rungs $\Delta/L$ have size at most $2$;
2. if $m \ge 0$, the direct comparison, the single rung $\Delta$ with $m$ comparisons, has
   $S \ge e^{|\Delta|}/m$;
3. if $m \ge 0$, the ladder of $L$ rungs $\Delta/L$ with $m/L$ comparisons each has
   $S \le (2L\cosh 1)^2/m$;
4. if $m \ge 0$, then $(2L\cosh 1)^2/m \le \cosh(1)^2(|\Delta| + 2)^2/m$.

Source: derived here. Background: R. A. Bradley and M. E. Terry, *Rank Analysis of Incomplete Block
Designs: I. The Method of Paired Comparisons*, Biometrika 39, 1952 (not read; unverified). -/
theorem direct_vs_short_rungs (Δ M : ℝ) :
    |Δ| / (max 1 ⌈|Δ| / 2⌉₊ : ℕ) ≤ 2 ∧
    (0 ≤ M →
      exp |Δ| / M ≤ ladderVariance ![Δ] ![M] ∧
      ladderVariance (fun _ : Fin (max 1 ⌈|Δ| / 2⌉₊) => Δ / (max 1 ⌈|Δ| / 2⌉₊ : ℕ))
          (fun _ => M / (max 1 ⌈|Δ| / 2⌉₊ : ℕ)) ≤
        (2 * (max 1 ⌈|Δ| / 2⌉₊ : ℕ) * cosh 1) ^ 2 / M ∧
      (2 * (max 1 ⌈|Δ| / 2⌉₊ : ℕ) * cosh 1) ^ 2 / M ≤ cosh 1 ^ 2 * (|Δ| + 2) ^ 2 / M) := by
  set L := max 1 ⌈|Δ| / 2⌉₊ with hLdef
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_max_left _ _
  have hLpos : (0 : ℝ) < L := by linarith
  have hceil : |Δ| / 2 ≤ L :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈|Δ| / 2⌉₊)
  have hLle : (L : ℝ) ≤ |Δ| / 2 + 1 := by
    rcases le_total 1 ⌈|Δ| / 2⌉₊ with h | h
    · rw [hLdef, max_eq_right h]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    · rw [hLdef, max_eq_left h]
      push_cast
      linarith [abs_nonneg Δ]
  refine ⟨?_, fun hM => ?_⟩
  · rw [div_le_iff₀ hLpos]; linarith
  refine ⟨?_, ?_, ?_⟩
  · -- the direct comparison
    rw [ladderVariance_eq]
    simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one]
    refine div_le_div_of_nonneg_right ?_ hM
    rw [two_cosh_half_sq]
    rcases le_total 0 Δ with h | h
    · rw [abs_of_nonneg h]; linarith [exp_pos (-Δ)]
    · rw [abs_of_nonpos h]; linarith [exp_pos Δ]
  · -- rungs of size at most two
    rw [(ladderVariance_ge (fun _ : Fin L => (0 : ℝ)) (fun _ => (1 : ℝ))).2.2.2 Δ M]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) hM
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [cosh_le_cosh, abs_one, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * L),
      div_le_one (by positivity)]
    linarith
  · -- at most about `|Δ|/2 + 1` rungs
    refine div_le_div_of_nonneg_right ?_ hM
    have hc := (one_le_cosh (1 : ℝ))
    rw [mul_pow, mul_comm (cosh 1 ^ 2)]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
    linarith

end MathlibExt.Probability.Statistics.ComparisonLadder
