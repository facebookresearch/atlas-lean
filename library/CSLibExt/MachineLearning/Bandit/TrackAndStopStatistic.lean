/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BinaryRelativeEntropy

/-!
# The Bernoulli pair statistic of Chernoff's stopping rule

Two Bernoulli arms have been observed $s_1$ and $s_2$ times with success and $f_1$ and $f_2$ times
with failure. Their empirical means are $\hat\mu_i = s_i/(s_i + f_i)$ and their pooled mean is
$\hat\mu = (s_1 + s_2)/(s_1 + f_1 + s_2 + f_2)$. The generalized likelihood ratio statistic
$Z_{1,2}$ of Garivier and Kaufmann's stopping rule for best-arm identification is
$(s_1 + f_1)\, d(\hat\mu_1, \hat\mu) + (s_2 + f_2)\, d(\hat\mu_2, \hat\mu)$ when
$\hat\mu_1 \ge \hat\mu_2$, where $d$ is the binary relative entropy, and minus that value when
$\hat\mu_1 < \hat\mu_2$.

* `pairStatistic`: this statistic, with value $0$ when an arm has no observation.
* `pairStatistic_eq_log_sSup`: the statistic is the logarithm of the ratio of the largest joint
  likelihood of the counts under parameters $a \ge b$ to the largest under parameters $a \le b$.
* `exp_pairStatistic_le`: for parameters $0 < p \le q < 1$, the exponential of the statistic is
  at most the product of the two fitted likelihoods divided by the joint likelihood at $(p, q)$.
* `empiricalMean_lt_of_pairStatistic_pos`: a positive statistic needs both arms observed and the
  first empirical mean larger than the second.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (the generalized likelihood ratio statistic $Z_{a,b}(t)$, its closed form (7) and
$Z_{a,b}(t) = -Z_{b,a}(t)$) and the proof sketch of Theorem 10 in §4 (PDF p. 10 of 30) (bounds
the denominator of the ratio below by the likelihood at the true means when $\mu_a < \mu_b$). The
source states the closed form for $\hat\mu_a(t) \ge \hat\mu_b(t)$ in exponential families; the
source does not state the case of an unobserved arm.
-/

@[expose] public section

open MathlibExt.InformationTheory

namespace Cslib.MachineLearning.Bandit.TrackAndStop

/-- **Empirical mean of Bernoulli counts.** For $s$ successes and $f$ failures, the success
frequency $s/(s + f)$ as a point of $[0, 1]$. It is $0$ when $s + f = 0$, by the convention
$x/0 = 0$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (the empirical mean $\hat\mu_a(t)$ of an arm); the value at $s + f = 0$ is
introduced here. -/
noncomputable def empiricalMean (s f : ℕ) : unitInterval :=
  ⟨(s : ℝ) / ((s : ℝ) + f), div_nonneg (Nat.cast_nonneg s) (by positivity),
    div_le_one_of_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg f)) (by positivity)⟩

/-- **Fitted Bernoulli likelihood.** For $s$ successes and $f$ failures with empirical mean
$\hat\mu$ (`empiricalMean`: $\hat\mu = s/(s + f)$, and $\hat\mu = 0$ when $s + f = 0$), the
likelihood $\hat\mu^{s} (1 - \hat\mu)^{f}$ of the counts at $\hat\mu$, with $0^0 = 1$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §4,
Lemma 11 (PDF p. 11 of 30) (the supremum over $u \in [0, 1]$ of the Bernoulli likelihood $p_u(x)$
of a binary sequence $x$); the source does not state that the supremum is attained at the success
frequency. -/
noncomputable def bernoulliMaxLik (s f : ℕ) : ℝ :=
  (empiricalMean s f : ℝ) ^ s * (1 - (empiricalMean s f : ℝ)) ^ f

/-- **Bernoulli pair statistic of Chernoff's stopping rule.** Two arms have $s_1, s_2$
successes and $f_1, f_2$ failures. Write $\hat\mu_1, \hat\mu_2$ for their empirical means
(`empiricalMean`), $n_i = s_i + f_i$ for their numbers of observations, and $\hat\mu$ for the
empirical mean of $s_1 + s_2$ successes and $f_1 + f_2$ failures. The statistic $Z$ is $0$ if
$n_1 = 0$ or $n_2 = 0$. Otherwise

$$Z = \varepsilon \left( n_1\, d(\hat\mu_1, \hat\mu) + n_2\, d(\hat\mu_2, \hat\mu) \right)$$

with $\varepsilon = 1$ if $\hat\mu_2 \le \hat\mu_1$ and $\varepsilon = -1$ otherwise. Here
$d(x, y)$ is the relative entropy in nats of the Bernoulli law of mean $x$ from that of mean $y$
(`binaryRelativeEntropy`), read as a real number with the value $0$ in place of $+\infty$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (states the closed form (7) for $\hat\mu_a(t) \ge \hat\mu_b(t)$ and
$Z_{a,b}(t) = -Z_{b,a}(t)$); the source does not state the case of an unobserved arm. -/
noncomputable def pairStatistic (s₁ f₁ s₂ f₂ : ℕ) : ℝ :=
  if s₁ + f₁ = 0 ∨ s₂ + f₂ = 0 then 0 else
    (if (empiricalMean s₂ f₂ : ℝ) ≤ empiricalMean s₁ f₁ then 1 else -1) *
      (((s₁ : ℝ) + f₁) * (binaryRelativeEntropy (empiricalMean s₁ f₁)
          (empiricalMean (s₁ + s₂) (f₁ + f₂))).toReal +
        ((s₂ : ℝ) + f₂) * (binaryRelativeEntropy (empiricalMean s₂ f₂)
          (empiricalMean (s₁ + s₂) (f₁ + f₂))).toReal)

/-- **Joint Bernoulli likelihoods under ordered parameters.** For counts $s_1, f_1, s_2, f_2$,
the set of the values $a^{s_1} (1 - a)^{f_1}\, b^{s_2} (1 - b)^{f_2}$ over all parameters with
$0 \le b \le a \le 1$, with $0^0 = 1$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (the maxima over $\mu'_a \ge \mu'_b$ and over $\mu'_a \le \mu'_b$ in the
generalized likelihood ratio statistic $Z_{a,b}(t)$); the source does not name this set. -/
def orderedLikelihoods (s₁ f₁ s₂ f₂ : ℕ) : Set ℝ :=
  {y | ∃ a b : ℝ, 0 ≤ b ∧ b ≤ a ∧ a ≤ 1 ∧ y = a ^ s₁ * (1 - a) ^ f₁ * (b ^ s₂ * (1 - b) ^ f₂)}

/-! ### Bernoulli likelihoods -/

/-- The likelihood of `s` successes and `f` failures at the parameter `x`. -/
private noncomputable def bernoulliLik (x : ℝ) (s f : ℕ) : ℝ := x ^ s * (1 - x) ^ f

private lemma coe_empiricalMean (s f : ℕ) : (empiricalMean s f : ℝ) = s / ((s : ℝ) + f) := rfl

private lemma empiricalMean_zero_left (f : ℕ) : (empiricalMean 0 f : ℝ) = 0 := by
  simp [coe_empiricalMean]

private lemma empiricalMean_zero_right {s : ℕ} (hs : s ≠ 0) : (empiricalMean s 0 : ℝ) = 1 := by
  rw [coe_empiricalMean, Nat.cast_zero, add_zero, div_self (Nat.cast_ne_zero.2 hs)]

private lemma empiricalMean_pos {s f : ℕ} (hs : s ≠ 0) : 0 < (empiricalMean s f : ℝ) := by
  have h : (0 : ℝ) < s := Nat.cast_pos.2 (Nat.pos_of_ne_zero hs)
  rw [coe_empiricalMean]
  exact div_pos h (add_pos_of_pos_of_nonneg h (Nat.cast_nonneg f))

private lemma empiricalMean_lt_one {s f : ℕ} (hf : f ≠ 0) : (empiricalMean s f : ℝ) < 1 := by
  have h : (0 : ℝ) < f := Nat.cast_pos.2 (Nat.pos_of_ne_zero hf)
  rw [coe_empiricalMean, div_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg s) h)]
  linarith

private lemma bernoulliMaxLik_eq_bernoulliLik (s f : ℕ) :
    bernoulliMaxLik s f = bernoulliLik (empiricalMean s f) s f := rfl

private lemma bernoulliLik_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (s f : ℕ) :
    0 ≤ bernoulliLik x s f :=
  mul_nonneg (pow_nonneg hx0 s) (pow_nonneg (sub_nonneg.2 hx1) f)

private lemma bernoulliLik_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (s f : ℕ) :
    0 < bernoulliLik x s f :=
  mul_pos (pow_pos hx0 s) (pow_pos (sub_pos.2 hx1) f)

private lemma bernoulliLik_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (s f : ℕ) :
    bernoulliLik x s f ≤ 1 :=
  (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.2 hx1) f) (pow_le_one₀ hx0 hx1)).trans
    (pow_le_one₀ (sub_nonneg.2 hx1) (by linarith))

private lemma bernoulliLik_add (x : ℝ) (s₁ f₁ s₂ f₂ : ℕ) :
    bernoulliLik x (s₁ + s₂) (f₁ + f₂) = bernoulliLik x s₁ f₁ * bernoulliLik x s₂ f₂ := by
  simp only [bernoulliLik, pow_add]
  ring

private lemma bernoulliLik_zero_left {s : ℕ} (hs : s ≠ 0) (f : ℕ) : bernoulliLik 0 s f = 0 := by
  simp [bernoulliLik, zero_pow hs]

private lemma bernoulliLik_one_left (s : ℕ) {f : ℕ} (hf : f ≠ 0) : bernoulliLik 1 s f = 0 := by
  simp [bernoulliLik, zero_pow hf]

private lemma log_bernoulliLik {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (s f : ℕ) :
    Real.log (bernoulliLik x s f) = s * Real.log x + f * Real.log (1 - x) := by
  rw [bernoulliLik, Real.log_mul (pow_pos hx0 s).ne' (pow_pos (sub_pos.2 hx1) f).ne',
    Real.log_pow, Real.log_pow]

/-- **The fitted Bernoulli likelihood is positive.** For all counts $s$ and $f$, the fitted
likelihood $\hat\mu^{s} (1 - \hat\mu)^{f}$ of `bernoulliMaxLik` is positive, where
$\hat\mu = s/(s + f)$, $\hat\mu = 0$ when $s + f = 0$, and $0^0 = 1$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §4,
Lemma 11 (PDF p. 11 of 30) (the supremum over $u \in [0, 1]$ of the Bernoulli likelihood $p_u(x)$
of a binary sequence $x$); the source does not state its positivity. -/
theorem bernoulliMaxLik_pos (s f : ℕ) : 0 < bernoulliMaxLik s f := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [bernoulliMaxLik, empiricalMean_zero_left]
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp [bernoulliMaxLik, empiricalMean_zero_right hs.ne']
  exact bernoulliLik_pos (empiricalMean_pos hs.ne') (empiricalMean_lt_one hf.ne') s f

private lemma bernoulliMaxLik_of_left_eq_zero (f : ℕ) : bernoulliMaxLik 0 f = 1 := by
  simp [bernoulliMaxLik, empiricalMean_zero_left]

private lemma bernoulliMaxLik_of_right_eq_zero (s : ℕ) : bernoulliMaxLik s 0 = 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact bernoulliMaxLik_of_left_eq_zero 0
  simp [bernoulliMaxLik, empiricalMean_zero_right hs.ne']

/-- The tangent bound of the log-likelihood at an interior point. -/
private lemma bernoulliLik_le_mul_exp {x m : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hm0 : 0 < m)
    (hm1 : m < 1) (s f : ℕ) :
    bernoulliLik x s f ≤ bernoulliLik m s f * Real.exp ((x - m) * (s / m - f / (1 - m))) := by
  have hmpos := bernoulliLik_pos hm0 hm1 s f
  rw [← Real.log_le_log_iff (bernoulliLik_pos hx0 hx1 s f) (mul_pos hmpos (Real.exp_pos _)),
    Real.log_mul hmpos.ne' (Real.exp_pos _).ne', Real.log_exp, log_bernoulliLik hx0 hx1,
    log_bernoulliLik hm0 hm1]
  have hm' : m ≠ 0 := hm0.ne'
  have h1m : 0 < 1 - m := sub_pos.2 hm1
  have h1x : 0 < 1 - x := sub_pos.2 hx1
  have k1 : Real.log x - Real.log m ≤ x / m - 1 := by
    rw [← Real.log_div hx0.ne' hm']
    exact Real.log_le_sub_one_of_pos (div_pos hx0 hm0)
  have k2 : Real.log (1 - x) - Real.log (1 - m) ≤ (1 - x) / (1 - m) - 1 := by
    rw [← Real.log_div h1x.ne' h1m.ne']
    exact Real.log_le_sub_one_of_pos (div_pos h1x h1m)
  have e : (s : ℝ) * (x / m - 1) + f * ((1 - x) / (1 - m) - 1) =
      (x - m) * (s / m - f / (1 - m)) := by
    rw [div_sub_one hm', div_sub_one h1m.ne']
    ring
  have k1' := mul_le_mul_of_nonneg_left k1 (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  have k2' := mul_le_mul_of_nonneg_left k2 (Nat.cast_nonneg f : (0 : ℝ) ≤ f)
  linarith

private lemma coeff_empirical {s f : ℝ} (hs : 0 < s) (hf : 0 < f) :
    s / (s / (s + f)) - f / (1 - s / (s + f)) = 0 := by
  have hsf : s + f ≠ 0 := (add_pos hs hf).ne'
  have h1 : 1 - s / (s + f) = f / (s + f) := by
    rw [one_sub_div hsf]
    congr 1
    ring
  have e1 : s / (s / (s + f)) = s + f := by
    rw [div_div_eq_mul_div, mul_div_right_comm, div_self hs.ne', one_mul]
  have e2 : f / (f / (s + f)) = s + f := by
    rw [div_div_eq_mul_div, mul_div_right_comm, div_self hf.ne', one_mul]
  rw [h1, e1, e2, sub_self]

/-- Every likelihood on `[0, 1]` is at most the fitted likelihood. -/
private lemma bernoulliLik_le_bernoulliMaxLik {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (s f : ℕ) :
    bernoulliLik x s f ≤ bernoulliMaxLik s f := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [bernoulliMaxLik_of_left_eq_zero]
    exact bernoulliLik_le_one hx0 hx1 _ _
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · rw [bernoulliMaxLik_of_right_eq_zero]
    exact bernoulliLik_le_one hx0 hx1 _ _
  have hL := (bernoulliMaxLik_pos s f).le
  rcases eq_or_lt_of_le hx0 with rfl | hx0
  · rw [bernoulliLik_zero_left hs.ne']
    exact hL
  rcases eq_or_lt_of_le hx1 with rfl | hx1
  · rw [bernoulliLik_one_left _ hf.ne']
    exact hL
  have hc : (s : ℝ) / (empiricalMean s f : ℝ) - f / (1 - (empiricalMean s f : ℝ)) = 0 := by
    rw [coe_empiricalMean]
    exact coeff_empirical (Nat.cast_pos.2 hs) (Nat.cast_pos.2 hf)
  have h := bernoulliLik_le_mul_exp hx0 hx1 (empiricalMean_pos (f := f) hs.ne')
    (empiricalMean_lt_one (s := s) hf.ne') s f
  rw [hc, mul_zero, Real.exp_zero, mul_one] at h
  rw [bernoulliMaxLik_eq_bernoulliLik]
  exact h

private lemma log_bernoulliMaxLik (s f : ℕ) :
    Real.log (bernoulliMaxLik s f) =
      s * Real.log (empiricalMean s f) + f * Real.log (1 - (empiricalMean s f : ℝ)) := by
  have h1 : (empiricalMean s f : ℝ) ^ s ≠ 0 := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · exact pow_ne_zero _ (empiricalMean_pos hs.ne').ne'
  have h2 : (1 - (empiricalMean s f : ℝ)) ^ f ≠ 0 := by
    rcases Nat.eq_zero_or_pos f with rfl | hf
    · simp
    · exact pow_ne_zero _ (sub_pos.2 (empiricalMean_lt_one hf.ne')).ne'
  rw [bernoulliMaxLik, Real.log_mul h1 h2, Real.log_pow, Real.log_pow]

private lemma mul_log_div (s : ℕ) {x y : ℝ} (hy : 0 < y) (hx : s ≠ 0 → x ≠ 0) :
    (s : ℝ) * Real.log (x / y) = s * (Real.log x - Real.log y) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · rw [Real.log_div (hx hs.ne') hy.ne']

/-- Counts times the binary relative entropy from an interior parameter, as a log-likelihood
ratio. -/
private lemma mul_toReal_binaryRelativeEntropy {s f : ℕ} (hn : s + f ≠ 0) {m : unitInterval}
    (hm0 : 0 < (m : ℝ)) (hm1 : (m : ℝ) < 1) :
    ((s : ℝ) + f) * (binaryRelativeEntropy (empiricalMean s f) m).toReal =
      Real.log (bernoulliMaxLik s f) - Real.log (bernoulliLik m s f) := by
  have hn' : (0 : ℝ) < s + f := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h0 : m = 0 → empiricalMean s f = 0 := fun h => by
    subst h
    norm_num at hm0
  have h1 : m = 1 → empiricalMean s f = 1 := fun h => by
    subst h
    norm_num at hm1
  have e1 := mul_log_div s (x := (empiricalMean s f : ℝ)) hm0
    (fun hs => (empiricalMean_pos (f := f) hs).ne')
  have e2 := mul_log_div f (x := 1 - (empiricalMean s f : ℝ)) (sub_pos.2 hm1)
    (fun hf => (sub_pos.2 (empiricalMean_lt_one (s := s) hf)).ne')
  have hle : Real.log (bernoulliLik m s f) ≤ Real.log (bernoulliMaxLik s f) :=
    Real.log_le_log (bernoulliLik_pos hm0 hm1 s f)
      (bernoulliLik_le_bernoulliMaxLik hm0.le hm1.le s f)
  rw [binaryRelativeEntropy_eq_ofReal _ _ h0 h1, log_bernoulliMaxLik, log_bernoulliLik hm0 hm1]
  rw [log_bernoulliMaxLik, log_bernoulliLik hm0 hm1] at hle
  have hqs : ((s : ℝ) + f) * (empiricalMean s f : ℝ) = s := by
    rw [coe_empiricalMean, mul_div_assoc', mul_div_right_comm, div_self hn'.ne', one_mul]
  generalize (empiricalMean s f : ℝ) = q at e1 e2 hle hqs ⊢
  generalize (m : ℝ) = r at e1 e2 hle ⊢
  have hqf : ((s : ℝ) + f) * (1 - q) = f := by
    rw [mul_sub, mul_one, hqs]
    ring
  have key : ((s : ℝ) + f) * (q * Real.log (q / r) + (1 - q) * Real.log ((1 - q) / (1 - r))) =
      s * Real.log q + f * Real.log (1 - q) - (s * Real.log r + f * Real.log (1 - r)) := by
    calc ((s : ℝ) + f) * (q * Real.log (q / r) + (1 - q) * Real.log ((1 - q) / (1 - r)))
        = (((s : ℝ) + f) * q) * Real.log (q / r) +
            (((s : ℝ) + f) * (1 - q)) * Real.log ((1 - q) / (1 - r)) := by ring
      _ = s * Real.log (q / r) + f * Real.log ((1 - q) / (1 - r)) := by rw [hqs, hqf]
      _ = _ := by
        rw [e1, e2]
        ring
  have hnonneg : 0 ≤ q * Real.log (q / r) + (1 - q) * Real.log ((1 - q) / (1 - r)) := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg hn' (not_le.1 hneg)
    linarith
  rw [ENNReal.toReal_ofReal hnonneg]
  exact key

/-! ### The pooled mean and the unsigned statistic -/

private noncomputable def pooled (s₁ f₁ s₂ f₂ : ℕ) : unitInterval :=
  empiricalMean (s₁ + s₂) (f₁ + f₂)

private lemma pooled_eq (s₁ f₁ s₂ f₂ : ℕ) :
    pooled s₁ f₁ s₂ f₂ = empiricalMean (s₁ + s₂) (f₁ + f₂) := rfl

private lemma coe_pooled (s₁ f₁ s₂ f₂ : ℕ) :
    (pooled s₁ f₁ s₂ f₂ : ℝ) = ((s₁ : ℝ) + s₂) / ((s₁ + s₂) + (f₁ + f₂)) := by
  rw [pooled_eq, coe_empiricalMean, Nat.cast_add, Nat.cast_add]

private noncomputable def divergence (s₁ f₁ s₂ f₂ : ℕ) : ℝ :=
  ((s₁ : ℝ) + f₁) * (binaryRelativeEntropy (empiricalMean s₁ f₁) (pooled s₁ f₁ s₂ f₂)).toReal +
    ((s₂ : ℝ) + f₂) * (binaryRelativeEntropy (empiricalMean s₂ f₂) (pooled s₁ f₁ s₂ f₂)).toReal

private lemma pairStatistic_eq (s₁ f₁ s₂ f₂ : ℕ) : pairStatistic s₁ f₁ s₂ f₂ =
    if s₁ + f₁ = 0 ∨ s₂ + f₂ = 0 then 0 else
      (if (empiricalMean s₂ f₂ : ℝ) ≤ empiricalMean s₁ f₁ then 1 else -1) *
        divergence s₁ f₁ s₂ f₂ := rfl

private lemma divergence_nonneg (s₁ f₁ s₂ f₂ : ℕ) : 0 ≤ divergence s₁ f₁ s₂ f₂ :=
  add_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (mul_nonneg (by positivity) ENNReal.toReal_nonneg)

private lemma divergence_comm (s₁ f₁ s₂ f₂ : ℕ) :
    divergence s₂ f₂ s₁ f₁ = divergence s₁ f₁ s₂ f₂ := by
  have h : pooled s₂ f₂ s₁ f₁ = pooled s₁ f₁ s₂ f₂ := by
    rw [pooled_eq, pooled_eq, Nat.add_comm s₂, Nat.add_comm f₂]
  rw [divergence, divergence, h]
  exact add_comm _ _

private lemma pairStatistic_of_le {s₁ f₁ s₂ f₂ : ℕ} (hn₁ : s₁ + f₁ ≠ 0) (hn₂ : s₂ + f₂ ≠ 0)
    (h : (empiricalMean s₂ f₂ : ℝ) ≤ empiricalMean s₁ f₁) :
    pairStatistic s₁ f₁ s₂ f₂ = divergence s₁ f₁ s₂ f₂ := by
  have hn : ¬(s₁ + f₁ = 0 ∨ s₂ + f₂ = 0) := by omega
  rw [pairStatistic_eq, ite_eq_right hn, ite_eq_left h, one_mul]

private lemma pairStatistic_of_lt {s₁ f₁ s₂ f₂ : ℕ} (hn₁ : s₁ + f₁ ≠ 0) (hn₂ : s₂ + f₂ ≠ 0)
    (h : (empiricalMean s₁ f₁ : ℝ) < empiricalMean s₂ f₂) :
    pairStatistic s₁ f₁ s₂ f₂ = -divergence s₁ f₁ s₂ f₂ := by
  have hn : ¬(s₁ + f₁ = 0 ∨ s₂ + f₂ = 0) := by omega
  rw [pairStatistic_eq, ite_eq_right hn, ite_eq_right (not_le.2 h), neg_one_mul]

private lemma pooled_eq_of_coe_eq {s₁ f₁ s₂ f₂ : ℕ} (hn₁ : s₁ + f₁ ≠ 0) (hn₂ : s₂ + f₂ ≠ 0)
    (h : (empiricalMean s₁ f₁ : ℝ) = empiricalMean s₂ f₂) :
    (pooled s₁ f₁ s₂ f₂ : ℝ) = empiricalMean s₁ f₁ := by
  have h₁ : (0 : ℝ) < s₁ + f₁ := by exact_mod_cast Nat.pos_of_ne_zero hn₁
  have h₂ : (0 : ℝ) < s₂ + f₂ := by exact_mod_cast Nat.pos_of_ne_zero hn₂
  have h₁₂ : (0 : ℝ) < (s₁ : ℝ) + s₂ + ((f₁ : ℝ) + f₂) := by linarith
  rw [coe_empiricalMean, coe_empiricalMean, div_eq_div_iff h₁.ne' h₂.ne'] at h
  rw [coe_pooled, coe_empiricalMean, div_eq_div_iff h₁₂.ne' h₁.ne']
  linear_combination -h

private lemma pooled_le_left {s₁ f₁ s₂ f₂ : ℕ} (hn₁ : s₁ + f₁ ≠ 0) (hn₂ : s₂ + f₂ ≠ 0)
    (h : (empiricalMean s₂ f₂ : ℝ) ≤ empiricalMean s₁ f₁) :
    (pooled s₁ f₁ s₂ f₂ : ℝ) ≤ empiricalMean s₁ f₁ := by
  have h₁ : (0 : ℝ) < s₁ + f₁ := by exact_mod_cast Nat.pos_of_ne_zero hn₁
  have h₂ : (0 : ℝ) < s₂ + f₂ := by exact_mod_cast Nat.pos_of_ne_zero hn₂
  have h₁₂ : (0 : ℝ) < (s₁ : ℝ) + s₂ + ((f₁ : ℝ) + f₂) := by linarith
  rw [coe_empiricalMean, coe_empiricalMean, div_le_div_iff₀ h₂ h₁] at h
  rw [coe_pooled, coe_empiricalMean, div_le_div_iff₀ h₁₂ h₁]
  linarith

private lemma divergence_of_coe_eq {s₁ f₁ s₂ f₂ : ℕ} (hn₁ : s₁ + f₁ ≠ 0) (hn₂ : s₂ + f₂ ≠ 0)
    (h : (empiricalMean s₁ f₁ : ℝ) = empiricalMean s₂ f₂) : divergence s₁ f₁ s₂ f₂ = 0 := by
  have e1 : pooled s₁ f₁ s₂ f₂ = empiricalMean s₁ f₁ :=
    Subtype.ext (pooled_eq_of_coe_eq hn₁ hn₂ h)
  have e2 : pooled s₁ f₁ s₂ f₂ = empiricalMean s₂ f₂ := e1.trans (Subtype.ext h)
  have k1 : binaryRelativeEntropy (empiricalMean s₁ f₁) (pooled s₁ f₁ s₂ f₂) = 0 :=
    (binaryRelativeEntropy_eq_zero_iff _ _).2 e1.symm
  have k2 : binaryRelativeEntropy (empiricalMean s₂ f₂) (pooled s₁ f₁ s₂ f₂) = 0 :=
    (binaryRelativeEntropy_eq_zero_iff _ _).2 e2.symm
  rw [divergence, k1, k2]
  simp

private lemma pooledLik_of_coe_eq {s₁ f₁ s₂ f₂ : ℕ} (hn₁ : s₁ + f₁ ≠ 0) (hn₂ : s₂ + f₂ ≠ 0)
    (h : (empiricalMean s₁ f₁ : ℝ) = empiricalMean s₂ f₂) :
    bernoulliLik (pooled s₁ f₁ s₂ f₂) (s₁ + s₂) (f₁ + f₂) =
      bernoulliMaxLik s₁ f₁ * bernoulliMaxLik s₂ f₂ := by
  rw [bernoulliLik_add, pooled_eq_of_coe_eq hn₁ hn₂ h, bernoulliMaxLik_eq_bernoulliLik,
    bernoulliMaxLik_eq_bernoulliLik, h]

private lemma pooledLik_of_left (s₂ f₂ : ℕ) :
    bernoulliLik (pooled 0 0 s₂ f₂) (0 + s₂) (0 + f₂) =
      bernoulliMaxLik 0 0 * bernoulliMaxLik s₂ f₂ := by
  rw [bernoulliMaxLik_of_left_eq_zero, one_mul, bernoulliMaxLik_eq_bernoulliLik, pooled_eq,
    Nat.zero_add, Nat.zero_add]

private lemma pooledLik_of_right (s₁ f₁ : ℕ) :
    bernoulliLik (pooled s₁ f₁ 0 0) (s₁ + 0) (f₁ + 0) =
      bernoulliMaxLik s₁ f₁ * bernoulliMaxLik 0 0 := by
  rw [bernoulliMaxLik_of_left_eq_zero, mul_one, bernoulliMaxLik_eq_bernoulliLik, pooled_eq,
    Nat.add_zero, Nat.add_zero]

/-- If the second arm is observed and its empirical mean is strictly below the first arm's, then
the first arm has a success, the second arm has a failure, and the pooled mean lies strictly
between `0` and `1`. -/
private lemma success_failure_and_pooled_interior_of_lt {s₁ f₁ s₂ f₂ : ℕ}
    (hn₂ : s₂ + f₂ ≠ 0) (h : (empiricalMean s₂ f₂ : ℝ) < empiricalMean s₁ f₁) :
    s₁ ≠ 0 ∧ f₂ ≠ 0 ∧ 0 < (pooled s₁ f₁ s₂ f₂ : ℝ) ∧ (pooled s₁ f₁ s₂ f₂ : ℝ) < 1 := by
  have hs₁ : s₁ ≠ 0 := by
    rintro rfl
    rw [empiricalMean_zero_left] at h
    linarith [unitInterval.nonneg (empiricalMean s₂ f₂)]
  have hf₂ : f₂ ≠ 0 := by
    rintro rfl
    have hs₂ : s₂ ≠ 0 := by omega
    rw [empiricalMean_zero_right hs₂] at h
    linarith [unitInterval.le_one (empiricalMean s₁ f₁)]
  have hm0 : 0 < (pooled s₁ f₁ s₂ f₂ : ℝ) := by
    rw [pooled_eq]
    exact empiricalMean_pos (by omega)
  have hm1 : (pooled s₁ f₁ s₂ f₂ : ℝ) < 1 := by
    rw [pooled_eq]
    exact empiricalMean_lt_one (by omega)
  exact ⟨hs₁, hf₂, hm0, hm1⟩

/-- In the strict order case, the unsigned statistic is the log ratio of the fitted
likelihoods to the pooled likelihood. -/
private lemma divergence_eq_log_of_lt {s₁ f₁ s₂ f₂ : ℕ} (hn₁ : s₁ + f₁ ≠ 0)
    (hn₂ : s₂ + f₂ ≠ 0) (h : (empiricalMean s₂ f₂ : ℝ) < empiricalMean s₁ f₁) :
    divergence s₁ f₁ s₂ f₂ = Real.log (bernoulliMaxLik s₁ f₁ * bernoulliMaxLik s₂ f₂ /
      bernoulliLik (pooled s₁ f₁ s₂ f₂) (s₁ + s₂) (f₁ + f₂)) := by
  obtain ⟨-, -, hm0, hm1⟩ := success_failure_and_pooled_interior_of_lt hn₂ h
  have hL₁ := bernoulliMaxLik_pos s₁ f₁
  have hL₂ := bernoulliMaxLik_pos s₂ f₂
  have hℓ₁ := bernoulliLik_pos hm0 hm1 s₁ f₁
  have hℓ₂ := bernoulliLik_pos hm0 hm1 s₂ f₂
  rw [divergence, mul_toReal_binaryRelativeEntropy hn₁ hm0 hm1,
    mul_toReal_binaryRelativeEntropy hn₂ hm0 hm1, bernoulliLik_add,
    Real.log_div (mul_pos hL₁ hL₂).ne' (mul_pos hℓ₁ hℓ₂).ne', Real.log_mul hL₁.ne' hL₂.ne',
    Real.log_mul hℓ₁.ne' hℓ₂.ne']
  ring

/-- When the first empirical mean is at least the second, the pooled likelihood dominates the
joint likelihood at any parameters with `p ≤ q`. -/
private lemma bernoulliLik_mul_le_pooled {s₁ f₁ s₂ f₂ : ℕ}
    (h : (empiricalMean s₂ f₂ : ℝ) ≤ empiricalMean s₁ f₁) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 1) :
    bernoulliLik p s₁ f₁ * bernoulliLik q s₂ f₂ ≤
      bernoulliLik (pooled s₁ f₁ s₂ f₂) (s₁ + s₂) (f₁ + f₂) := by
  have gibbs : bernoulliLik p s₁ f₁ * bernoulliLik q s₂ f₂ ≤
      bernoulliMaxLik s₁ f₁ * bernoulliMaxLik s₂ f₂ :=
    mul_le_mul (bernoulliLik_le_bernoulliMaxLik hp (hpq.trans hq) s₁ f₁)
      (bernoulliLik_le_bernoulliMaxLik (hp.trans hpq) hq s₂ f₂)
      (bernoulliLik_nonneg (hp.trans hpq) hq s₂ f₂) (bernoulliMaxLik_pos s₁ f₁).le
  by_cases hn₁ : s₁ + f₁ = 0
  · obtain ⟨rfl, rfl⟩ : s₁ = 0 ∧ f₁ = 0 := by omega
    rw [pooledLik_of_left]
    exact gibbs
  by_cases hn₂ : s₂ + f₂ = 0
  · obtain ⟨rfl, rfl⟩ : s₂ = 0 ∧ f₂ = 0 := by omega
    rw [pooledLik_of_right]
    exact gibbs
  rcases h.eq_or_lt with h | h
  · rw [pooledLik_of_coe_eq hn₁ hn₂ h.symm]
    exact gibbs
  obtain ⟨hs₁, hf₂, hm0, hm1⟩ := success_failure_and_pooled_interior_of_lt hn₂ h
  have hpool := bernoulliLik_nonneg hm0.le hm1.le (s₁ + s₂) (f₁ + f₂)
  rcases eq_or_lt_of_le hp with rfl | hp
  · rw [bernoulliLik_zero_left hs₁, zero_mul]
    exact hpool
  rcases eq_or_lt_of_le hq with rfl | hq
  · rw [bernoulliLik_one_left _ hf₂, mul_zero]
    exact hpool
  have hq0 : 0 < q := hp.trans_le hpq
  have hp1 : p < 1 := hpq.trans_lt hq
  have hle : (pooled s₁ f₁ s₂ f₂ : ℝ) ≤ (s₁ : ℝ) / (s₁ + f₁) := pooled_le_left hn₁ hn₂ h.le
  have hS : (0 : ℝ) < s₁ + s₂ :=
    add_pos_of_pos_of_nonneg (Nat.cast_pos.2 (Nat.pos_of_ne_zero hs₁)) (Nat.cast_nonneg _)
  have hF : (0 : ℝ) < f₁ + f₂ :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hf₂))
  have e := coeff_empirical hS hF
  rw [← coe_pooled] at e
  have hn₁' : (0 : ℝ) < s₁ + f₁ := by exact_mod_cast Nat.pos_of_ne_zero hn₁
  generalize (pooled s₁ f₁ s₂ f₂ : ℝ) = m at hm0 hm1 hpool hle e ⊢
  have t1 := bernoulliLik_le_mul_exp hp hp1 hm0 hm1 s₁ f₁
  have t2 := bernoulliLik_le_mul_exp hq0 hq hm0 hm1 s₂ f₂
  have hc1 : 0 ≤ (s₁ : ℝ) / m - f₁ / (1 - m) := by
    rw [le_div_iff₀ hn₁'] at hle
    rw [sub_nonneg, div_le_div_iff₀ (sub_pos.2 hm1) hm0]
    linarith
  have hc2 : (s₂ : ℝ) / m - f₂ / (1 - m) = -((s₁ : ℝ) / m - f₁ / (1 - m)) := by
    have : ((s₁ : ℝ) + s₂) / m - (f₁ + f₂) / (1 - m) =
        ((s₁ : ℝ) / m - f₁ / (1 - m)) + ((s₂ : ℝ) / m - f₂ / (1 - m)) := by ring
    linarith
  have hexp : Real.exp ((p - m) * ((s₁ : ℝ) / m - f₁ / (1 - m))) *
      Real.exp ((q - m) * ((s₂ : ℝ) / m - f₂ / (1 - m))) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff, hc2]
    nlinarith [mul_nonneg (sub_nonneg.2 hpq) hc1]
  have hℓ₁ := bernoulliLik_nonneg hm0.le hm1.le s₁ f₁
  have hℓ₂ := bernoulliLik_nonneg hm0.le hm1.le s₂ f₂
  calc bernoulliLik p s₁ f₁ * bernoulliLik q s₂ f₂
      ≤ (bernoulliLik m s₁ f₁ * Real.exp ((p - m) * ((s₁ : ℝ) / m - f₁ / (1 - m)))) *
          (bernoulliLik m s₂ f₂ * Real.exp ((q - m) * ((s₂ : ℝ) / m - f₂ / (1 - m)))) :=
        mul_le_mul t1 t2 (bernoulliLik_nonneg hq0.le hq.le s₂ f₂)
          (mul_nonneg hℓ₁ (Real.exp_pos _).le)
    _ = bernoulliLik m s₁ f₁ * bernoulliLik m s₂ f₂ *
          (Real.exp ((p - m) * ((s₁ : ℝ) / m - f₁ / (1 - m))) *
            Real.exp ((q - m) * ((s₂ : ℝ) / m - f₂ / (1 - m)))) := by ring
    _ ≤ bernoulliLik m s₁ f₁ * bernoulliLik m s₂ f₂ * 1 :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hℓ₁ hℓ₂)
    _ = bernoulliLik m (s₁ + s₂) (f₁ + f₂) := by rw [mul_one, bernoulliLik_add]

/-! ### The generalized likelihood ratio form -/

private lemma mem_orderedLikelihoods {s₁ f₁ s₂ f₂ : ℕ} {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (ha : a ≤ 1) :
    bernoulliLik a s₁ f₁ * bernoulliLik b s₂ f₂ ∈ orderedLikelihoods s₁ f₁ s₂ f₂ :=
  ⟨a, b, hb, hba, ha, rfl⟩

private lemma le_of_mem_orderedLikelihoods {s₁ f₁ s₂ f₂ : ℕ} {y : ℝ}
    (hy : y ∈ orderedLikelihoods s₁ f₁ s₂ f₂) :
    y ≤ bernoulliMaxLik s₁ f₁ * bernoulliMaxLik s₂ f₂ := by
  obtain ⟨a, b, hb, hba, ha, rfl⟩ := hy
  exact mul_le_mul (bernoulliLik_le_bernoulliMaxLik (hb.trans hba) ha s₁ f₁)
    (bernoulliLik_le_bernoulliMaxLik hb (hba.trans ha) s₂ f₂)
    (bernoulliLik_nonneg hb (hba.trans ha) s₂ f₂) (bernoulliMaxLik_pos s₁ f₁).le

private lemma bddAbove_orderedLikelihoods (s₁ f₁ s₂ f₂ : ℕ) :
    BddAbove (orderedLikelihoods s₁ f₁ s₂ f₂) :=
  ⟨bernoulliMaxLik s₁ f₁ * bernoulliMaxLik s₂ f₂, fun _ hy => le_of_mem_orderedLikelihoods hy⟩

private lemma isGreatest_of_le {s₁ f₁ s₂ f₂ : ℕ}
    (h : (empiricalMean s₂ f₂ : ℝ) ≤ empiricalMean s₁ f₁) :
    IsGreatest (orderedLikelihoods s₁ f₁ s₂ f₂)
      (bernoulliMaxLik s₁ f₁ * bernoulliMaxLik s₂ f₂) :=
  ⟨mem_orderedLikelihoods (a := (empiricalMean s₁ f₁ : ℝ)) (b := (empiricalMean s₂ f₂ : ℝ))
      (unitInterval.nonneg _) h (unitInterval.le_one _),
    fun _ hy => le_of_mem_orderedLikelihoods hy⟩

private lemma isGreatest_swap_of_le {s₁ f₁ s₂ f₂ : ℕ}
    (h : (empiricalMean s₂ f₂ : ℝ) ≤ empiricalMean s₁ f₁) :
    IsGreatest (orderedLikelihoods s₂ f₂ s₁ f₁)
      (bernoulliLik (pooled s₁ f₁ s₂ f₂) (s₁ + s₂) (f₁ + f₂)) := by
  refine ⟨?_, ?_⟩
  · have hmem := mem_orderedLikelihoods (s₁ := s₂) (f₁ := f₂) (s₂ := s₁) (f₂ := f₁)
      (unitInterval.nonneg (pooled s₁ f₁ s₂ f₂)) le_rfl (unitInterval.le_one (pooled s₁ f₁ s₂ f₂))
    rwa [mul_comm, ← bernoulliLik_add] at hmem
  · rintro _ ⟨a, b, hb, hba, ha, rfl⟩
    change bernoulliLik a s₂ f₂ * bernoulliLik b s₁ f₁ ≤ _
    rw [mul_comm]
    exact bernoulliLik_mul_le_pooled h hb hba ha

private lemma log_sSup_div_of_le {s₁ f₁ s₂ f₂ : ℕ}
    (h : (empiricalMean s₂ f₂ : ℝ) ≤ empiricalMean s₁ f₁) :
    Real.log (sSup (orderedLikelihoods s₁ f₁ s₂ f₂) / sSup (orderedLikelihoods s₂ f₂ s₁ f₁)) =
      if s₁ + f₁ = 0 ∨ s₂ + f₂ = 0 then 0 else divergence s₁ f₁ s₂ f₂ := by
  rw [(isGreatest_of_le h).csSup_eq, (isGreatest_swap_of_le h).csSup_eq]
  have hL := mul_pos (bernoulliMaxLik_pos s₁ f₁) (bernoulliMaxLik_pos s₂ f₂)
  split_ifs with hn
  · rcases hn with hn₁ | hn₂
    · obtain ⟨rfl, rfl⟩ : s₁ = 0 ∧ f₁ = 0 := by omega
      rw [pooledLik_of_left, div_self hL.ne', Real.log_one]
    · obtain ⟨rfl, rfl⟩ : s₂ = 0 ∧ f₂ = 0 := by omega
      rw [pooledLik_of_right, div_self hL.ne', Real.log_one]
  · obtain ⟨hn₁, hn₂⟩ : s₁ + f₁ ≠ 0 ∧ s₂ + f₂ ≠ 0 := by omega
    rcases h.eq_or_lt with h | h
    · rw [pooledLik_of_coe_eq hn₁ hn₂ h.symm, div_self hL.ne', Real.log_one,
        divergence_of_coe_eq hn₁ hn₂ h.symm]
    · exact (divergence_eq_log_of_lt hn₁ hn₂ h).symm

/-- **The pair statistic as a generalized likelihood ratio.** For all counts
$s_1, f_1, s_2, f_2$, let $\ell(a, b) = a^{s_1} (1 - a)^{f_1}\, b^{s_2} (1 - b)^{f_2}$, with
$0^0 = 1$, and let $A_{\ge} = \{\ell(a, b) : 0 \le b \le a \le 1\}$ and
$A_{\le} = \{\ell(a, b) : 0 \le a \le b \le 1\}$. The pair statistic $Z$ of these counts
(`pairStatistic`) satisfies

$$Z = \log \frac{\sup A_{\ge}}{\sup A_{\le}}.$$

The sets $A_{\ge}$ and $A_{\le}$ are those of `orderedLikelihoods` for the counts in the orders
$(s_1, f_1, s_2, f_2)$ and $(s_2, f_2, s_1, f_1)$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF p. 8 of 30) (defines $Z_{a,b}(t)$ as this logarithm, with maxima, and states the closed form
(7) for $\hat\mu_a(t) \ge \hat\mu_b(t)$ and $Z_{a,b}(t) = -Z_{b,a}(t)$); the source does not
state the case of an unobserved arm. -/
theorem pairStatistic_eq_log_sSup (s₁ f₁ s₂ f₂ : ℕ) :
    pairStatistic s₁ f₁ s₂ f₂ =
      Real.log (sSup (orderedLikelihoods s₁ f₁ s₂ f₂) / sSup (orderedLikelihoods s₂ f₂ s₁ f₁)) := by
  rcases le_or_gt (empiricalMean s₂ f₂ : ℝ) (empiricalMean s₁ f₁) with h | h
  · rw [log_sSup_div_of_le h, pairStatistic_eq, ite_eq_left h, one_mul]
  · have h' := log_sSup_div_of_le h.le
    have e : Real.log (sSup (orderedLikelihoods s₁ f₁ s₂ f₂) /
          sSup (orderedLikelihoods s₂ f₂ s₁ f₁)) =
        -Real.log (sSup (orderedLikelihoods s₂ f₂ s₁ f₁) /
          sSup (orderedLikelihoods s₁ f₁ s₂ f₂)) := by
      rw [← Real.log_inv, inv_div]
    rw [e, h', pairStatistic_eq, ite_eq_right (not_le.2 h), neg_one_mul,
      divergence_comm s₁ f₁ s₂ f₂]
    by_cases hn : s₁ + f₁ = 0 ∨ s₂ + f₂ = 0
    · rw [ite_eq_left hn, ite_eq_left hn.symm, neg_zero]
    · rw [ite_eq_right hn, ite_eq_right (fun h => hn h.symm)]

/-- **Likelihood bound for the pair statistic.** For parameters $0 < p \le q < 1$ and all counts
$s_1, f_1, s_2, f_2$, the pair statistic $Z$ of the counts (`pairStatistic`) satisfies

$$e^{Z} \le \frac{L(s_1, f_1)\, L(s_2, f_2)}{p^{s_1} (1 - p)^{f_1}\, q^{s_2} (1 - q)^{f_2}},$$

where $L(s, f)$ is the fitted likelihood of $s$ successes and $f$ failures (`bernoulliMaxLik`).

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §4,
proof sketch of Theorem 10 (PDF p. 10 of 30) (bounds the denominator of the generalized
likelihood ratio below by the likelihood at the true means when $\mu_a < \mu_b$); the source does
not state the bound by the product of the fitted likelihoods for every pair $p \le q$. -/
theorem exp_pairStatistic_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
    (s₁ f₁ s₂ f₂ : ℕ) :
    Real.exp (pairStatistic s₁ f₁ s₂ f₂) ≤
      bernoulliMaxLik s₁ f₁ * bernoulliMaxLik s₂ f₂ /
        ((p ^ s₁ * (1 - p) ^ f₁) * (q ^ s₂ * (1 - q) ^ f₂)) := by
  change Real.exp _ ≤ _ / (bernoulliLik p s₁ f₁ * bernoulliLik q s₂ f₂)
  have hq0 : 0 < q := hp.trans_le hpq
  have hp1 : p < 1 := hpq.trans_lt hq
  have hℓ : 0 < bernoulliLik p s₁ f₁ * bernoulliLik q s₂ f₂ :=
    mul_pos (bernoulliLik_pos hp hp1 s₁ f₁) (bernoulliLik_pos hq0 hq s₂ f₂)
  have hC : bernoulliLik p s₁ f₁ * bernoulliLik q s₂ f₂ ≤
      sSup (orderedLikelihoods s₂ f₂ s₁ f₁) := by
    rw [mul_comm]
    exact le_csSup (bddAbove_orderedLikelihoods _ _ _ _) (mem_orderedLikelihoods hp.le hpq hq.le)
  have hU0 : 0 < sSup (orderedLikelihoods s₁ f₁ s₂ f₂) :=
    (mul_pos (bernoulliLik_pos hp hp1 s₁ f₁) (bernoulliLik_pos hp hp1 s₂ f₂)).trans_le
      (le_csSup (bddAbove_orderedLikelihoods _ _ _ _) (mem_orderedLikelihoods hp.le le_rfl hp1.le))
  have hUle : sSup (orderedLikelihoods s₁ f₁ s₂ f₂) ≤
      bernoulliMaxLik s₁ f₁ * bernoulliMaxLik s₂ f₂ :=
    csSup_le ⟨_, mem_orderedLikelihoods le_rfl le_rfl zero_le_one⟩
      (fun _ hy => le_of_mem_orderedLikelihoods hy)
  rw [pairStatistic_eq_log_sSup]
  generalize sSup (orderedLikelihoods s₁ f₁ s₂ f₂) = U at hU0 hUle ⊢
  generalize sSup (orderedLikelihoods s₂ f₂ s₁ f₁) = C at hC ⊢
  have hC0 : 0 < C := hℓ.trans_le hC
  rw [Real.exp_log (div_pos hU0 hC0), le_div_iff₀ hℓ]
  calc U / C * (bernoulliLik p s₁ f₁ * bernoulliLik q s₂ f₂) ≤ U / C * C :=
        mul_le_mul_of_nonneg_left hC (div_pos hU0 hC0).le
    _ = U := div_mul_cancel₀ U hC0.ne'
    _ ≤ _ := hUle

/-- **A positive pair statistic orders the empirical means.** For all counts
$s_1, f_1, s_2, f_2$, if the pair statistic of the counts (`pairStatistic`) is positive, then
$s_1 + f_1 > 0$, $s_2 + f_2 > 0$ and $\hat\mu_2 < \hat\mu_1$, where $\hat\mu_i$ is the
empirical mean of $s_i$ successes and $f_i$ failures (`empiricalMean`).

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research
49 (2016), pp. 998–1027, [PMLR PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2
(PDF pp. 8–9 of 30) (states that $\min_{b \ne a} Z_{a,b}(t)$ is nonnegative if and only if
$\hat\mu_a(t) \ge \hat\mu_b(t)$ for all $b \ne a$); the source does not state the strict form for
one pair. -/
theorem empiricalMean_lt_of_pairStatistic_pos {s₁ f₁ s₂ f₂ : ℕ}
    (h : 0 < pairStatistic s₁ f₁ s₂ f₂) :
    0 < s₁ + f₁ ∧ 0 < s₂ + f₂ ∧ (empiricalMean s₂ f₂ : ℝ) < empiricalMean s₁ f₁ := by
  by_cases hn₁ : s₁ + f₁ = 0
  · rw [pairStatistic_eq, ite_eq_left (Or.inl hn₁)] at h
    exact absurd h (lt_irrefl 0)
  by_cases hn₂ : s₂ + f₂ = 0
  · rw [pairStatistic_eq, ite_eq_left (Or.inr hn₂)] at h
    exact absurd h (lt_irrefl 0)
  refine ⟨Nat.pos_of_ne_zero hn₁, Nat.pos_of_ne_zero hn₂, ?_⟩
  rcases lt_trichotomy (empiricalMean s₂ f₂ : ℝ) (empiricalMean s₁ f₁) with hlt | heq | hgt
  · exact hlt
  · rw [pairStatistic_of_le hn₁ hn₂ heq.le, divergence_of_coe_eq hn₁ hn₂ heq.symm] at h
    exact absurd h (lt_irrefl 0)
  · rw [pairStatistic_of_lt hn₁ hn₂ hgt] at h
    linarith [divergence_nonneg s₁ f₁ s₂ f₂]

end Cslib.MachineLearning.Bandit.TrackAndStop
