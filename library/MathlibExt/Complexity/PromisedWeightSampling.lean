/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.HoeffdingPi
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-!
# Sampling a fixed word versus reading a prefix of a random word

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix C, Algorithms C.3.1–C.3.2 and Lemmas C.3.1–C.3.2, pp. 510–512. GRS treats the one-third
versus two-thirds promises and prescribes 98 ln(1/ε) samples. The general margin bound, integer
prefix condition, and sufficient constant 18 at those thresholds are proved here. No runtime
assertion.
-/

@[expose] public section
namespace Complexity.PromisedWeightSampling
open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal

/-- **Threshold vote on sampled bits.** For a finite set of sample positions, count the true
answers. Return true exactly when the count is at least half the number of positions. Ties,
including the empty sample, return true.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix C, Algorithms C.3.1–C.3.2, pp. 511–512, use a tie-to-one vote for their weight gap; the
set-indexed rule is defined here. -/
def vote {I : Type*} (S : Finset I) (x : I → Bool) : Bool :=
  decide (S.card ≤ 2 * (S.filter (x ·)).card)

private theorem wrong {I : Type*} (S : Finset I) (x : I → Bool) (b : Bool) (h : vote S x ≠ b) :
    2 * (S.filter (fun i ↦ x i = b)).card ≤ S.card := by
  have ht : (S.filter (fun i ↦ x i = true)).card +
      (S.filter (fun i ↦ x i = false)).card = S.card := by
    simpa using card_filter_add_card_filter_not (s := S) (p := fun i ↦ x i = true)
  cases b <;> simp [vote] at h <;> omega

private lemma product_bound {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Finset I) (hS : S.Nonempty) (f : Ω → Bool) (b : Bool)
    {g : ℝ} (hg : 0 ≤ g) (hm : Measurable (fun y ↦ if f y = b then (1 : ℝ) else 0))
    (hp : 1 / 2 + g ≤ ∫ y, (if f y = b then (1 : ℝ) else 0) ∂μ) :
    (Measure.pi fun _ : I ↦ μ).real {x | vote S (f ∘ x) ≠ b} ≤ exp (-2*S.card*g^2) := by
  classical
  let score y := if f y = b then (1 : ℝ) else 0
  have h := measure_pi_le_neg_sum_sub_integral_le (μ := μ) (f := score) hm (a := 0) (b := 1)
    (fun y ↦ by simp only [score]; split <;> constructor <;> norm_num) S
    (t := S.card*g) (mul_nonneg (Nat.cast_nonneg _) hg)
  have sub : {x : I → Ω | vote S (f ∘ x) ≠ b} ⊆
      {x | (S.card:ℝ)*g ≤ -∑ i ∈ S, (score (x i) - ∫ y, score y ∂μ)} := by
    intro x hx
    have H := wrong S (f ∘ x) b hx
    have H' : 2 * ((S.filter fun i ↦ f (x i) = b).card:ℝ) ≤ S.card := by exact_mod_cast H
    change _ ≤ -∑ i ∈ S, _; rw [sum_sub_distrib]
    simp only [score, sum_boole, sum_const, nsmul_eq_mul]
    nlinarith only [H',mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  have pos : (S.card:ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have he : -2 * (S.card*g)^2 / ((S.card:ℝ)*(1-0)^2) = -2*S.card*g^2 := by field_simp; ring
  rw [he] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono sub).trans h)).trans_eq
    (ENNReal.toReal_ofReal (exp_pos _).le)

/-- **Random probes of a fixed promised word.** Fix a Boolean word on a finite nonempty
index set, a desired answer $b$, and a nonnegative margin $g$. If at least a fraction
$1/2+g$ of the word equals $b$, then the error probability of the majority vote after
$s>0$ independent uniform probes with replacement is at most $\exp(-2sg^2)$. The probability
is over the chosen positions; the word is held fixed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix C, Lemma C.3.1, p. 511, treats weights at most $n/3$ or at least $2n/3$; the
arbitrary-margin one-sided error estimate is proved here. -/
theorem fixed_word {I : Type*} [Fintype I] [Nonempty I] [MeasurableSpace I]
    [MeasurableSingletonClass I]
    (w : I → Bool) (b : Bool) {g : ℝ} (hg : 0 ≤ g) (s : ℕ) (hs : 0 < s)
    (h : 1 / 2 + g ≤ ((univ.filter fun i ↦ w i = b).card : ℝ) / Fintype.card I) :
    (Measure.pi fun _ : Fin s ↦ (PMF.uniformFintype I).toMeasure).real
      {j | vote univ (w ∘ j) ≠ b} ≤ exp (-2*s*g^2) := by
  classical
  have hi : (∫ y, (if w y = b then (1 : ℝ) else 0) ∂(PMF.uniformFintype I).toMeasure) =
      ((univ.filter fun i ↦ w i = b).card : ℝ) / Fintype.card I := by
    rw [integral_fintype]
    · simp only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      ←mul_sum, sum_boole, div_eq_inv_mul]
    · exact Integrable.of_finite
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  simpa using product_bound (PMF.uniformFintype I).toMeasure (univ : Finset (Fin s)) univ_nonempty
    w b hg (Measurable.of_discrete) (hi ▸ h)

/-- **A fixed prefix of a product-distributed word.** Let $0<s\le n$, and let the $n$ bits
be independent with common probability $p$ of being true. The classifier uses no randomness:
it votes on the first $s$ bits. If the one-bit probability of the desired answer is at least
$1/2+g$ for $g\ge0$, its error over random input words is at most $\exp(-2sg^2)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix C, Lemma C.3.2, p. 512, uses biases $1/3$ and $2/3$; the general bias, finite prefix
condition and margin-dependent bound are proved here. -/
theorem random_word {n s : ℕ} (hs : 0 < s) (hn : s ≤ n) (p : unitInterval) (b : Bool)
    {g : ℝ} (hg : 0 ≤ g) (h : 1 / 2 + g ≤ if b then (p : ℝ) else 1 - p) :
    let S := univ.map (Fin.castLEEmb hn)
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real {w | vote S w ≠ b} ≤
      exp (-2*s*g^2) := by
  classical
  intro S; have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  have hS : S.Nonempty := univ_nonempty.map
  have hi : 1 / 2 + g ≤ ∫ y, (if y = b then (1 : ℝ) else 0) ∂bernoulliMeasure true false p := by
    rw [integral_bernoulliMeasure]; cases b <;> simpa using h
  simpa [S, Function.comp_def] using
    product_bound (bernoulliMeasure true false p) S hS id b hg (Measurable.of_discrete) hi


/-- **Confidence for both gap-weight experiments.** Let $n\ge s>0$ and $e>0$. If
$s\ge18\ln(1/e)$, two experiments each have error at most $e$: sample $s$ indices with
replacement in a fixed word on $n$ positions in which at least two thirds of bits equal $b$;
or read the first $s$ bits of a random product word whose bit equals $b$ with probability
at least two thirds. The same tie-to-one decision rule applies to both experiments.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix C, Lemmas C.3.1–C.3.2 and Algorithms C.3.1–C.3.2, pp. 511–512, use $98\ln(1/e)$ for the
one-third/two-thirds gap. The sufficient constant 18, the prefix length restriction and treatment
of integer sample counts are proved here. -/
theorem confidence {n s : ℕ} (hs : 0 < s) (hn : s ≤ n) [NeZero n] {e : ℝ} (he : 0 < e)
    (budget : 18 * log (1 / e) ≤ s) (w : Fin n → Bool) (b : Bool) (p : unitInterval)
    (hw : 2 * n ≤ 3 * (univ.filter fun i ↦ w i = b).card)
    (hp : (2 / 3 : ℝ) ≤ if b then (p : ℝ) else 1 - p) :
    (Measure.pi fun _ : Fin s ↦ (PMF.uniformFintype (Fin n)).toMeasure).real
      {j | vote univ (w ∘ j) ≠ b} ≤ e ∧
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
      {v | vote (univ.map (Fin.castLEEmb hn)) v ≠ b} ≤ e := by
  have he' : exp (-2*(s:ℝ)*(1 / 6:ℝ)^2) ≤ e := by
    rw [← exp_log he]; apply exp_le_exp.mpr; rw [one_div,log_inv] at budget; linarith
  have hw' : 1 / 2 + 1 / 6 ≤ ((univ.filter fun i ↦ w i = b).card : ℝ) / n := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))).mpr
    have H : (2:ℝ)*n ≤ 3*((univ.filter fun i ↦ w i = b).card : ℝ) := by exact_mod_cast hw
    linarith
  have hfixed := fixed_word w b (by norm_num : (0 : ℝ) ≤ 1 / 6) s hs
    (by simpa only [Fintype.card_fin] using hw')
  exact ⟨hfixed.trans he',
    (random_word hs hn p b (by norm_num : (0:ℝ) ≤ 1 / 6) (by linarith only [hp])).trans he'⟩

/-- **A deterministic prefix need not classify each promised input.** If $3s\le n$, there
is a word of length $n$ with at most $n/3$ ones for which the fixed $s$-position prefix
votes true. Thus the product-input guarantee for that prefix cannot be interpreted as a
worst-case guarantee for every word satisfying the low-weight promise.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix C, discussion of Lemma C.3.2, p. 512, distinguishes average-input correctness from a
guarantee on each word; this general witness is proved here. -/
theorem bad_prefix {s n : ℕ} (h : 3 * s ≤ n) :
    let S := univ.map (Fin.castLEEmb (show s ≤ n by omega))
    ∃ w : Fin n → Bool, 3 * (univ.filter (w ·)).card ≤ n ∧ vote S w = true := by
  intro S; refine ⟨fun i ↦ decide (i ∈ S), ?_, ?_⟩
  · have hU : (univ.filter (fun i ↦ decide (i ∈ S) = true)) = S := by ext i; simp
    rw [hU]; simpa only [S,card_map,card_univ,Fintype.card_fin] using h
  · simp [vote]; omega

end Complexity.PromisedWeightSampling
