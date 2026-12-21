/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.DeterministicCalibration

/-! # Decomposition of the Brier score of a forecast sequence

For real forecasts `f 0, …, f (t - 1)` of binary outcomes `x 0, …, x (t - 1)`, group the rounds
by the value of the forecast. The Brier score, the mean squared distance between the forecasts and
the outcomes, is the squared calibration score of the forecasts plus a refinement term: the bucket
weights times the variances of the outcomes within the buckets. The refinement is in turn the
variance of all the outcomes (the uncertainty) minus the weighted spread of the bucket frequencies
around the overall frequency (the resolution). Replacing each forecast by the frequency of `true`
in its bucket leaves only the refinement, so this recalibration never increases the Brier score.

## Main results

* `brierScore_decomposition`: Brier score = calibration + refinement, and refinement =
  uncertainty − resolution.
* `brierScore_recalibrate`: the recalibrated forecasts have Brier score equal to the refinement,
  that is, the Brier score minus the calibration score.

The scores are those of `MathlibExt.GameTheory.DeterministicCalibration`; an empty sequence has
all scores `0`, so the statements hold for every horizon.

## References

* A. H. Murphy, *A new vector partition of the probability score*, Journal of Applied
  Meteorology, 1973 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GameTheory.DeterministicCalibration

open Finset

/- The Brier score of real forecasts `f` of binary outcomes `x` over `t` rounds: the mean of the
squared differences between the forecasts and the outcomes, `true` counting as `1`. -/
@[nolint docBlame]
noncomputable def brierScore {t : ℕ} (f : Fin t → ℝ) (x : Fin t → Bool) : ℝ :=
  (∑ s, (f s - if x s = true then 1 else 0) ^ 2) / t

open Classical in
/- The frequency of `true` on the rounds with forecast `p`; zero when no round has forecast `p`. -/
@[nolint docBlame]
noncomputable def bucketFrequency {t : ℕ} (f : Fin t → ℝ) (x : Fin t → Bool) (p : ℝ) : ℝ :=
  (#{s | f s = p ∧ x s = true} : ℝ) / #{s | f s = p}

open Classical in
/- The refinement score: the fraction of rounds in each forecast bucket times the variance
`ȳ (1 - ȳ)` of the outcomes in that bucket, where `ȳ` is the bucket's frequency of `true`. -/
@[nolint docBlame]
noncomputable def refinementScore {t : ℕ} (f : Fin t → ℝ) (x : Fin t → Bool) : ℝ :=
  ∑ p ∈ univ.image f,
    (#{s | f s = p} : ℝ) / t * (bucketFrequency f x p * (1 - bucketFrequency f x p))

-- The sum of `(c - 1{x s})²` over a set of rounds, from its size and its number of `true`s.
private theorem sum_sq_sub_indicator {t : ℕ} (S : Finset (Fin t)) (x : Fin t → Bool) (c : ℝ) :
    ∑ s ∈ S, (c - if x s = true then 1 else 0) ^ 2 =
      #S * c ^ 2 - 2 * c * #{s ∈ S | x s = true} + #{s ∈ S | x s = true} := by
  have h : ∀ s ∈ S, (c - if x s = true then (1 : ℝ) else 0) ^ 2 =
      c ^ 2 - 2 * c * (if x s = true then 1 else 0) + (if x s = true then 1 else 0) := by
    intro s _
    split_ifs <;> ring
  rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, sum_const, ← mul_sum, sum_boole,
    nsmul_eq_mul]

-- The bucket of `p` gathers the rounds with forecast `p`; its size and number of `true`s.
private theorem card_filter_filter {t : ℕ} (f : Fin t → ℝ) (x : Fin t → Bool) (p : ℝ) :
    (#{s ∈ univ.filter (fun s => f s = p) | x s = true} : ℝ) =
      (#{s | f s = p ∧ x s = true} : ℝ) := by
  classical
  rw [filter_filter]

-- On the bucket of `p`, the sum of `(c - 1{x s})²` in terms of the bucket's size and frequency.
private theorem sum_bucket_sq {t : ℕ} (f : Fin t → ℝ) (x : Fin t → Bool) (p c : ℝ) :
    ∑ s ∈ univ.filter (fun s => f s = p), (c - if x s = true then 1 else 0) ^ 2 =
      #{s | f s = p} * c ^ 2 - 2 * c * #{s | f s = p ∧ x s = true} +
        #{s | f s = p ∧ x s = true} := by
  classical
  rw [sum_sq_sub_indicator, card_filter_filter]

-- A sum over the rounds, grouped by the value of the forecast.
private theorem sum_fiberwise_image {t : ℕ} (f : Fin t → ℝ) (g : Fin t → ℝ) :
    ∑ s, g s = ∑ p ∈ univ.image f, ∑ s ∈ univ.filter (fun s => f s = p), g s := by
  classical
  exact (sum_fiberwise_of_maps_to (fun s hs => mem_image_of_mem f hs) g).symm

-- Every forecast value that occurs has a nonempty bucket.
private theorem card_bucket_ne_zero {t : ℕ} (f : Fin t → ℝ) {p : ℝ} (hp : p ∈ univ.image f) :
    (#{s | f s = p} : ℝ) ≠ 0 := by
  classical
  obtain ⟨s, _, rfl⟩ := mem_image.mp hp
  exact Nat.cast_ne_zero.2 (card_ne_zero.mpr ⟨s, by simp⟩)

/-- **Calibration–refinement decomposition of the Brier score.** Let $f_1, \dots, f_t$ be real
forecasts of binary outcomes $x_1, \dots, x_t \in \{0, 1\}$, and let

$$B = \frac{1}{t} \sum_{s=1}^{t} (f_s - x_s)^2$$

be their Brier score. For each forecast value $p$ that occurs, let $n_p$ be the number of rounds
$s$ with $f_s = p$ and $\bar y_p$ the fraction of those rounds with $x_s = 1$, and let $\bar y$ be
the fraction of all rounds with $x_s = 1$. Then

1. $B = \mathrm{Cal} + \mathrm{Ref}$, where $\mathrm{Cal} = \sum_p \frac{n_p}{t}(\bar y_p - p)^2$
   is the squared calibration score and
   $\mathrm{Ref} = \sum_p \frac{n_p}{t}\,\bar y_p(1 - \bar y_p)$ is the refinement score;
2. $\mathrm{Ref} = \bar y(1 - \bar y) - \sum_p \frac{n_p}{t}(\bar y_p - \bar y)^2$, the
   uncertainty minus the resolution,

the sums ranging over the forecast values that occur. When $t = 0$ all these quantities are $0$.
In the formal statement the rounds are indexed from $0$.

Source: derived here. Background: A. H. Murphy, *A new vector partition of the probability
score*, Journal of Applied Meteorology, 1973 (not read; unverified). -/
theorem brierScore_decomposition {t : ℕ} (f : Fin t → ℝ) (x : Fin t → Bool) :
    brierScore f x = realCalibrationScore f x + refinementScore f x ∧
      refinementScore f x =
        (#{s | x s = true} : ℝ) / t * (1 - (#{s | x s = true} : ℝ) / t) -
          ∑ p ∈ univ.image f, (#{s | f s = p} : ℝ) / t *
            (bucketFrequency f x p - (#{s | x s = true} : ℝ) / t) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [brierScore, realCalibrationScore, refinementScore]
  have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  refine ⟨?_, ?_⟩
  · -- Bucket by bucket, the squared errors split into a calibration and a variance term.
    rw [brierScore, sum_fiberwise_image f, sum_div, realCalibrationScore, refinementScore,
      ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hn := card_bucket_ne_zero f hp
    have h : ∑ s ∈ univ.filter (fun s => f s = p), (f s - if x s = true then 1 else 0) ^ 2 =
        ∑ s ∈ univ.filter (fun s => f s = p), (p - if x s = true then 1 else 0) ^ 2 :=
      sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]
    rw [h, sum_bucket_sq, bucketFrequency]
    field_simp
    ring
  · -- Summed over the buckets, the counts of `true` and the bucket sizes add up.
    have hk : (#{s | x s = true} : ℝ) =
        ∑ p ∈ univ.image f, (#{s | f s = p ∧ x s = true} : ℝ) := by
      rw [← sum_boole, sum_fiberwise_image f]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_boole, card_filter_filter]
    have hn : (t : ℝ) = ∑ p ∈ univ.image f, (#{s | f s = p} : ℝ) := by
      have h := sum_fiberwise_image f (fun _ => (1 : ℝ))
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      rw [h]
    set ybar := (#{s | x s = true} : ℝ) / t with hybar
    have hsplit : ∀ p ∈ univ.image f,
        (#{s | f s = p} : ℝ) / t * (bucketFrequency f x p * (1 - bucketFrequency f x p)) +
          (#{s | f s = p} : ℝ) / t * (bucketFrequency f x p - ybar) ^ 2 =
        (#{s | f s = p ∧ x s = true} : ℝ) / t * (1 - 2 * ybar) +
          (#{s | f s = p} : ℝ) / t * ybar ^ 2 := by
      intro p hp
      have hn' := card_bucket_ne_zero f hp
      rw [bucketFrequency]
      field_simp
      ring
    have htot : refinementScore f x +
        ∑ p ∈ univ.image f, (#{s | f s = p} : ℝ) / t * (bucketFrequency f x p - ybar) ^ 2 =
        ybar * (1 - ybar) := by
      rw [refinementScore, ← sum_add_distrib, sum_congr rfl hsplit, sum_add_distrib, ← sum_mul,
        ← sum_mul, ← sum_div, ← sum_div, ← hk, ← hn, div_self ht', one_mul, hybar]
      ring
    linarith

/-- **Recalibration leaves the refinement score.** Let $f_1, \dots, f_t$ be real forecasts of
binary outcomes $x_1, \dots, x_t \in \{0, 1\}$, with Brier score
$B(f) = \frac{1}{t}\sum_{s=1}^{t} (f_s - x_s)^2$. For each forecast value $p$ that occurs, let
$n_p$ be the number of rounds $s$ with $f_s = p$ and $\bar y_p$ the fraction of those rounds with
$x_s = 1$, and let

$$\mathrm{Cal} = \sum_p \frac{n_p}{t}(\bar y_p - p)^2, \qquad
  \mathrm{Ref} = \sum_p \frac{n_p}{t}\,\bar y_p(1 - \bar y_p)$$

be the squared calibration score and the refinement score of $f$, the sums ranging over the
forecast values that occur. The recalibrated forecasts $g_s = \bar y_{f_s}$ replace each forecast
by the frequency of $1$ in its bucket. Then

$$B(g) = \mathrm{Ref} = B(f) - \mathrm{Cal} \le B(f).$$

When $t = 0$ all these quantities are $0$. In the formal statement the rounds are indexed from
$0$.

Source: derived here. Background: A. H. Murphy, *A new vector partition of the probability
score*, Journal of Applied Meteorology, 1973 (not read; unverified). -/
theorem brierScore_recalibrate {t : ℕ} (f : Fin t → ℝ) (x : Fin t → Bool) :
    brierScore (fun s => bucketFrequency f x (f s)) x = refinementScore f x ∧
      brierScore (fun s => bucketFrequency f x (f s)) x =
        brierScore f x - realCalibrationScore f x ∧
      brierScore (fun s => bucketFrequency f x (f s)) x ≤ brierScore f x := by
  classical
  have hrec : brierScore (fun s => bucketFrequency f x (f s)) x = refinementScore f x := by
    rw [brierScore, sum_fiberwise_image f, sum_div, refinementScore]
    refine sum_congr rfl fun p hp => ?_
    have hn := card_bucket_ne_zero f hp
    have h : ∑ s ∈ univ.filter (fun s => f s = p),
          (bucketFrequency f x (f s) - if x s = true then 1 else 0) ^ 2 =
        ∑ s ∈ univ.filter (fun s => f s = p),
          (bucketFrequency f x p - if x s = true then 1 else 0) ^ 2 :=
      sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]
    rw [h, sum_bucket_sq, bucketFrequency]
    field_simp
    ring
  have hcal : 0 ≤ realCalibrationScore f x := by
    rw [realCalibrationScore]
    exact sum_nonneg fun p _ => by positivity
  have hdec := (brierScore_decomposition f x).1
  exact ⟨hrec, by linarith, by linarith⟩

end MathlibExt.GameTheory.DeterministicCalibration
