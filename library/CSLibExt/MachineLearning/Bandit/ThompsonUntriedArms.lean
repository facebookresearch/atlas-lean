/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.ThompsonSampling
import Mathlib.Tactic

/-!
# Thompson sampling against untried arms: the probability of playing the tried arm

Bernoulli Thompson sampling with uniform priors draws a success probability for every arm from its
posterior and plays the arm of largest draw. When only arm $i$ has been pulled, with $s$ successes
in $n$ pulls, and the other $k - 1$ arms are untried, how often does it play arm $i$ again? With the
probability $\prod_{j=0}^{k-2} \frac{s + 1 + j}{n + 2 + j}$. For two arms this is Laplace's rule of
succession, $(s + 1)/(n + 2)$.

**Setting.** There are $k \ge 1$ arms. After a history $h$, arm $j$ has $n_j$ pulls and $s_j$
successes, a success being a reward equal to $1$, and its draw has the law
$\mathrm{Beta}(1 + s_j, 1 + n_j - s_j)$, the posterior of the uniform prior; the draws of the arms
are independent.

* `thompsonSampling_apply_of_untried`: for $k \ge 1$ arms with uniform priors and a history in
  which every arm other than $i$ is unpulled, the policy plays $i$ with probability the product
  over $j = 0, \dots, k - 2$ of $(s + 1 + j)/(n + 2 + j)$, with $s$ successes in $n$ pulls of
  arm $i$.
* `thompsonSampling_apply_of_untried_two`: for two arms, the probability is $(s + 1)/(n + 2)$.

**Reading.** After one success in one pull against one untried arm, Thompson sampling plays the
tried arm with probability $2/3$, and after one failure with probability $1/3$. After three
successes in three pulls against $4$ untried arms it plays the tried arm with probability $1/2$
(tests).

## References

* S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5),
  2017, Algorithm 1 (p. A:4).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.ThompsonUntriedArms

open MeasureTheory ProbabilityTheory Finset
open Cslib.MachineLearning.Bayesian (betaPDFReal_mul_pow beta_add_one_left betaPDFReal_nonneg)
open scoped ENNReal

variable {k t : ℕ}

/-! ### Uniform and Beta laws -/

-- The uniform prior `Beta(1, 1)` puts mass `x` below every `x ∈ [0, 1]`.
private lemma betaMeasure_one_one_Iio {x : ℝ} (h1 : x ≤ 1) :
    betaMeasure 1 1 (Set.Iio x) = ENNReal.ofReal x := by
  have hpdf : betaPDF 1 1 = (Set.Ioo (0 : ℝ) 1).indicator 1 := by
    funext θ
    simp only [betaPDF, betaPDFReal, Set.indicator, Set.mem_Ioo, Pi.one_apply]
    split_ifs <;> simp [beta, Real.Gamma_one, one_add_one_eq_two]
  rw [betaMeasure, withDensity_apply _ measurableSet_Iio, hpdf,
    lintegral_indicator_one measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo]
  rw [show Set.Ioo (0 : ℝ) 1 ∩ Set.Iio x = Set.Ioo 0 x by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]; constructor
    · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, h'.trans_le h1⟩, h'⟩]
  rw [Real.volume_Ioo, sub_zero]

-- Against `Beta(a, b)`, a function equal to `x ^ m` on `(0, 1)` has mean `B(a + m, b) / B(a, b)`.
private lemma lintegral_betaMeasure_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hfx : ∀ x, 0 < x → x < 1 → f x = ENNReal.ofReal x ^ m) :
    ∫⁻ x, f x ∂betaMeasure a b = ENNReal.ofReal (beta (a + m) b / beta a b) := by
  rw [betaMeasure, lintegral_withDensity_eq_lintegral_mul _ (by
    exact ENNReal.measurable_ofReal.comp (measurable_betaPDFReal a b)) hf]
  have hpt : ∀ x, (betaPDF a b * f) x = ENNReal.ofReal (beta (a + m) b / beta a b) *
      betaPDF (a + m) b x := by
    intro x
    by_cases hx : 0 < x ∧ x < 1
    · have h := betaPDFReal_mul_pow ha hb m 0 x
      simp only [pow_zero, mul_one, Nat.cast_zero, add_zero] at h
      rw [Pi.mul_apply, hfx x hx.1 hx.2, betaPDF, betaPDF, ← ENNReal.ofReal_pow hx.1.le,
        ← ENNReal.ofReal_mul (betaPDFReal_nonneg ha hb x), h, ENNReal.ofReal_mul
        (div_nonneg (beta_pos (by positivity) hb).le (beta_pos ha hb).le)]
    · have h0 : ∀ c d, betaPDF c d x = 0 := fun c d => by
        simp only [betaPDF, betaPDFReal, hx, ↓reduceIte, ENNReal.ofReal_zero]
      rw [Pi.mul_apply, h0, h0, zero_mul, mul_zero]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_betaPDF_eq_one (by positivity) hb,
    mul_one]

-- The ratio `B(a + m, b) / B(a, b)` is a product of `m` ratios.
private lemma beta_add_nat_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    beta (a + m) b / beta a b = ∏ j ∈ range m, (a + j) / (a + b + j) := by
  induction m with
  | zero => simp [div_self (beta_pos ha hb).ne']
  | succ m ih =>
    rw [prod_range_succ, ← ih, Nat.cast_succ, ← add_assoc,
      beta_add_one_left (by positivity) hb]
    have := (beta_pos ha hb).ne'
    field_simp
    ring

/-! ### Thompson sampling against untried arms -/

/-- **For k ≥ 1 arms with uniform priors and a history in which every arm other than $i$ is
unpulled, Thompson sampling plays $i$ with a product of Laplace ratios.** Let $h$ be a history in
which no arm other than $i$ has been pulled, and let arm $i$ have $s$ successes in $n$ pulls, a
success being a reward equal to $1$. Bernoulli Thompson sampling with independent uniform priors
plays $i$ after $h$ with probability the product over $j = 0, \dots, k - 2$ of
$(s + 1 + j)/(n + 2 + j)$; for $k = 1$ the product is empty and equals $1$.

Source: derived here, from the probability matching of the policy and the moments of the Beta
laws. The policy is that of S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson
Sampling*, J. ACM 64(5), 2017, Algorithm 1 (p. A:4). -/
theorem thompsonSampling_apply_of_untried [NeZero k] (h : History k t) (i : Fin k)
    (huntried : ∀ j, j ≠ i → pullCount j h = 0) :
    (thompsonSampling.kernel t h) {i} =
      ∏ j ∈ range (k - 1),
        ((successCount i h + 1 + j : ℕ) : ℝ≥0∞) / ((pullCount i h + 2 + j : ℕ) : ℝ≥0∞) := by
  obtain _ | m := k
  · exact absurd rfl (NeZero.ne 0)
  rw [thompsonSampling_probability_matching]
  set s := successCount i h
  set n := pullCount i h
  have hsn : s ≤ n := successCount_le_pullCount i h
  set μ : Fin (m + 1) → Measure ℝ :=
    fun j ↦ betaMeasure (1 + successCount j h) (1 + (pullCount j h - successCount j h : ℕ))
  have hprob : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦
    isProbabilityMeasureBeta (by positivity) (by positivity)
  -- the untried arms have the uniform prior
  have hμ : ∀ j, j ≠ i → μ j = betaMeasure 1 1 := by
    intro j hj
    have h0 := huntried j hj
    have h1 : successCount j h = 0 := Nat.eq_zero_of_le_zero (h0 ▸ successCount_le_pullCount j h)
    simp [μ, h0, h1]
  change Measure.pi μ _ = _
  have hmp := (measurePreserving_piFinSuccAbove μ i).symm
  have hS : MeasurableSet {q : Fin (m + 1) → ℝ | ∀ j, j ≠ i → q j < q i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  rw [← hmp.measure_preimage hS.nullMeasurableSet]
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm ⁻¹'
      {q : Fin (m + 1) → ℝ | ∀ j, j ≠ i → q j < q i} = {p | ∀ j, p.2 j < p.1} := by
    ext ⟨x, r⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.piFinSuccAbove]
    rw [Fin.forall_iff_succAbove i]
    simp [Fin.insertNthEquiv, Fin.succAbove_ne]
  rw [hpre, Measure.prod_apply (by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) measurable_fst)]
  -- the inner measure is the product of the uniform masses below `x`
  have hin : ∀ x, (Measure.pi fun j ↦ μ (i.succAbove j)) (Prod.mk x ⁻¹' {p | ∀ j, p.2 j < p.1}) =
      betaMeasure 1 1 (Set.Iio x) ^ m := by
    intro x
    have : Prod.mk x ⁻¹' {p : ℝ × (Fin m → ℝ) | ∀ j, p.2 j < p.1} =
        Set.univ.pi fun _ ↦ Set.Iio x := by
      ext r; simp
    rw [this, Measure.pi_pi]
    simp [hμ _ (Fin.succAbove_ne i _)]
  simp_rw [hin]
  have hmeas : Measurable fun x ↦ betaMeasure 1 1 (Set.Iio x) ^ m :=
    (show Monotone fun x ↦ betaMeasure 1 1 (Set.Iio x) from
      fun x y hxy ↦ measure_mono (Set.Iio_subset_Iio hxy)).measurable.pow_const m
  rw [show μ i = betaMeasure (1 + s) (1 + (n - s : ℕ)) from rfl,
    lintegral_betaMeasure_eq (by positivity) (by positivity) m hmeas
      (fun x h0 h1 ↦ by rw [betaMeasure_one_one_Iio h1.le]),
    beta_add_nat_div (by positivity) (by positivity), ENNReal.ofReal_prod_of_nonneg
      (fun j _ ↦ by positivity), Nat.add_sub_cancel]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  · rw [← ENNReal.ofReal_natCast]; push_cast; ring_nf
  · rw [← ENNReal.ofReal_natCast]; push_cast [Nat.cast_sub hsn]; ring_nf

/-- **For two arms with uniform priors and a history in which the other arm is unpulled, Thompson
sampling plays the tried arm by Laplace's rule of succession.** Let $h$ be a history in which the
arm other than $i$ has not been pulled, and let arm $i$ have $s$ successes in $n$ pulls, a
success being a reward equal to $1$. Bernoulli Thompson sampling with independent uniform priors
plays $i$ after $h$ with probability $(s + 1)/(n + 2)$.

Source: derived here; $(s + 1)/(n + 2)$ is Laplace's rule of succession. The policy is that of
S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5),
2017, Algorithm 1 (p. A:4). -/
theorem thompsonSampling_apply_of_untried_two (h : History 2 t) (i : Fin 2)
    (huntried : ∀ j, j ≠ i → pullCount j h = 0) :
    (thompsonSampling.kernel t h) {i} =
      ((successCount i h + 1 : ℕ) : ℝ≥0∞) / ((pullCount i h + 2 : ℕ) : ℝ≥0∞) := by
  simpa using thompsonSampling_apply_of_untried h i huntried

end Cslib.MachineLearning.Bandit.ThompsonUntriedArms
