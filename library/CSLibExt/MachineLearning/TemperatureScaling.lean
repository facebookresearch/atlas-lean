/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Discriminative.LogisticRegression

/-!
# Temperature scaling

A classifier, or a language model answering a question with several choices, gives logits, and its
confidences can be too high or too low. A usual correction divides all the logits by one number, the
temperature `τ`, fitted on held-out examples by minimizing the log-loss. For `τ > 0` write `β =
1/τ`. We allow every real `β`. The examples `i` have weights `w i` (a law when they are nonnegative
with sum `1`), logits `z i k` for the classes `k` of a finite nonempty set, and labels `y i`; the
confidences are `p_β(k | i) = e^{β z i k} / ∑ j, e^{β z i j}` (`tempProb`) and the log-loss is
`L(β) = -∑ i, w i log p_β(y i | i)` (`tempLoss`), the weighted sum of the cross-entropies of the
labels along the lines `β ↦ β z i` of scaled logits. Its derivative `L'(β) = ∑ i, w i (∑ k, p_β(k |
i) z i k - z i (y i))` (`hasDerivAt_tempLoss`) comes from the derivative of the cross-entropy along
a line.

* `hasDerivAt_and_strictConvexOn_tempLoss`: the second derivative of `L` is the weighted sum of the
  per-example logit variances, and `L` is strictly convex when the weights are nonnegative and some
  example of positive weight has unequal logits.
* `isMinOn_tempLoss_iff` (nonnegative weights): `β*` minimizes `L` over all real numbers exactly
  when the weighted sums of label logits and expected logits agree. A unique minimizer exists if
  some positive-weight label logit is not largest and some positive-weight label logit is not
  smallest. If some example of positive weight has unequal logits, a minimizer is positive exactly
  when the weighted sum of label logits exceeds the weighted sum of class-average logits. When every
  positive-weight label logit is largest, `L` never increases. For a positive minimizer `β*`, the
  corresponding temperature is `1/β*`.
* `tempLoss_excess_eq` (weights of any sign): `L(β) - L(β₀)` is the weighted sum of the relative
  entropies of the confidences at `β₀` from those at `β`, plus `(β - β₀) L'(β₀)`, which vanishes
  when the weighted sums of the logits of the labels and of the expected logits agree at `β₀`.
* `tempProb_le_tempProb_iff`: a positive temperature keeps the order of the classes of every
  example, so the predicted class does not change.
* `isMinOn_tempLoss_example`: at the best temperature the confidences can still be wrong. The two
  groups of binary examples have equal total weight. The group with logit gap `1` is right half of
  the time and the group with gap `2` with frequency `53/60`. At the best inverse temperature `log
  2`, the respective confidences are `2/3`, too high, and `4/5`, too low.

The examples are fixed: nothing is said about new examples, and one number serves for all the
examples.

## Proof outline

* `-log p_β(k | i) = log ∑ j, e^{β z i j} - β z i k` is the cross-entropy of the label; its
  derivative along the line `β ↦ β z i` is the expected logit minus the logit of the label, and the
  derivative of the expected logit is the variance.
* The identity of the excess loss is algebra on `log p_β(k | i)`. With nonnegative weights the
  relative entropies are nonnegative, so a zero of `L'` is a minimum; a minimum is a zero of
  `L'`.
* For nonnegative weights each term of the loss is nonnegative, and the two conditions give `L(β) ≥
  c |β|` for some `c > 0`, so a minimum on a sufficiently large interval is global; strict convexity
  gives uniqueness. With positive variance `L'` increases strictly, and `β* > 0` exactly when `L'(0)
  < 0`, where the expected logits are the average logits.
* In the example, `p_{log 2} = 2/3` and `4/5`, and the first-order condition is
  `1/3 + 4/5 = 1/4 + 2 · 53/120`.

## References

* C. Guo, G. Pleiss, Y. Sun and K. Q. Weinberger, *On Calibration of Modern Neural Networks*, ICML
  2017, Section 4.2 and Supplementary Section S2, Claim 1 (not read; unverified), for temperature
  scaling.
-/

@[expose] public section

open Real Cslib.MachineLearning.LogisticRegression

namespace Cslib.MachineLearning.TemperatureScaling

variable {ι κ : Type*} [Fintype κ]

/-! ### Definitions -/

/-- **Confidence of a class at an inverse temperature.** Let examples $i$ have real logits $z_i(k)$
for the classes $k$ of a finite set. For a real number $\beta$, the inverse temperature, the
confidence of the class $k$ on the example $i$ is $$p_\beta(k \mid i) = \frac{e^{\beta
z_i(k)}}{\sum_j e^{\beta z_i(j)}},$$ the softmax of the scaled logits $\beta z_i$.

Source: For positive inverse temperature this is the temperature-scaled softmax of C. Guo, G.
Pleiss, Y. Sun and K. Q. Weinberger, *On Calibration of Modern Neural Networks*, ICML 2017 (not
read; unverified). Here the inverse temperature may be any real number. -/
noncomputable def tempProb (z : ι → κ → ℝ) (β : ℝ) (i : ι) (k : κ) : ℝ :=
  softmax (fun j ↦ β * z i j) k

/-- **Log-loss of the labels at an inverse temperature.** Let finitely many examples $i$ have real
weights $w_i$, logits $z_i(k)$ for the classes $k$ of a finite set, and labels $y_i$. For a real
number $\beta$, the inverse temperature, $$L(\beta) = \sum_i w_i \Bigl(\log \sum_k e^{\beta
z_i(k)} - \beta z_i(y_i)\Bigr),$$ the weighted sum of the cross-entropies of the labels for the
scaled logits $\beta z_i$; it is $-\sum_i w_i \log p_\beta(y_i \mid i)$ with $p_\beta(k \mid i) =
e^{\beta z_i(k)} / \sum_j e^{\beta z_i(j)}$.

Source: For equal positive weights and positive inverse temperature this is, up to normalization,
the fitting objective of C. Guo, G. Pleiss, Y. Sun and K. Q. Weinberger, *On Calibration of Modern
Neural Networks*, ICML 2017 (not read; unverified). Here both the weights and the inverse
temperature may be arbitrary real numbers. -/
noncomputable def tempLoss [Fintype ι] (w : ι → ℝ) (z : ι → κ → ℝ) (y : ι → κ) (β : ℝ) : ℝ :=
  ∑ i, w i * crossEntropy (y i) (fun k ↦ β * z i k)

section Loss

variable [Nonempty κ]

/-! ### Lemmas on one example -/

-- The confidences are positive.
private theorem tempProb_pos (z : ι → κ → ℝ) (β : ℝ) (i : ι) (k : κ) : 0 < tempProb z β i k :=
  softmax_pos _ k

-- The confidences of one example have sum `1`.
private theorem sum_tempProb (z : ι → κ → ℝ) (β : ℝ) (i : ι) : ∑ k, tempProb z β i k = 1 :=
  sum_softmax _

-- The variance of the logits under the confidences, in two forms.
private theorem sum_mul_sub_sq (z : ι → κ → ℝ) (β : ℝ) (i : ι) :
    ∑ k, tempProb z β i k * (z i k - ∑ j, tempProb z β i j * z i j) ^ 2 =
      ∑ k, z i k ^ 2 * tempProb z β i k - (∑ k, z i k * tempProb z β i k) ^ 2 := by
  have h1 := sum_tempProb z β i
  have hm : ∑ k, z i k * tempProb z β i k = ∑ k, tempProb z β i k * z i k :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hm]
  set m := ∑ k, tempProb z β i k * z i k with hmdef
  have e : ∀ k, tempProb z β i k * (z i k - m) ^ 2 =
      z i k ^ 2 * tempProb z β i k - 2 * m * (tempProb z β i k * z i k) +
        m ^ 2 * tempProb z β i k := fun k ↦ by ring
  rw [Finset.sum_congr rfl fun k _ ↦ e k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← hmdef, h1]
  ring

-- The derivative of the expected logit is the variance of the logits.
private theorem hasDerivAt_expectedLogit (z : ι → κ → ℝ) (i : ι) (β : ℝ) :
    HasDerivAt (fun b ↦ ∑ k, tempProb z b i k * z i k)
      (∑ k, tempProb z β i k * (z i k - ∑ j, tempProb z β i j * z i j) ^ 2) β := by
  have h := hasDerivAt_dotProduct_softmax (z i) (0 : κ → ℝ) one_ne_zero β
  rw [sum_mul_sub_sq]
  have hf : (fun b ↦ ∑ k, tempProb z b i k * z i k) =
      fun q : ℝ ↦ z i ⬝ᵥ softmax (fun j ↦ (q * z i j + (0 : κ → ℝ) j) / 1) := by
    funext q
    simp only [dotProduct, tempProb, Pi.zero_apply, add_zero, div_one]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hf]
  convert h using 1
  simp only [tempProb, Pi.zero_apply, add_zero, div_one]

-- The variance is positive when the logits of the example are not all equal.
private theorem variance_pos (z : ι → κ → ℝ) (β : ℝ) {i : ι} {k j : κ} (h : z i k ≠ z i j) :
    0 < ∑ k, tempProb z β i k * (z i k - ∑ j, tempProb z β i j * z i j) ^ 2 := by
  set m := ∑ j, tempProb z β i j * z i j
  have hne : z i k ≠ m ∨ z i j ≠ m := by
    by_contra hc
    push Not at hc
    exact h (hc.1.trans hc.2.symm)
  have hnn : ∀ l ∈ Finset.univ, 0 ≤ tempProb z β i l * (z i l - m) ^ 2 :=
    fun l _ ↦ mul_nonneg (tempProb_pos z β i l).le (sq_nonneg _)
  rcases hne with hk | hj
  · exact Finset.sum_pos' hnn ⟨k, Finset.mem_univ _,
      mul_pos (tempProb_pos z β i k) (pow_pos (abs_pos.2 (sub_ne_zero.2 hk)) 2 |>.trans_eq
        (sq_abs _))⟩
  · exact Finset.sum_pos' hnn ⟨j, Finset.mem_univ _,
      mul_pos (tempProb_pos z β i j) (pow_pos (abs_pos.2 (sub_ne_zero.2 hj)) 2 |>.trans_eq
        (sq_abs _))⟩

-- The relative entropy of the confidences at `β₀` from those at `β`, on one example.
private theorem sum_mul_log_div (z : ι → κ → ℝ) (β₀ β : ℝ) (i : ι) :
    ∑ k, tempProb z β₀ i k * log (tempProb z β₀ i k / tempProb z β i k) =
      (β₀ - β) * ∑ k, tempProb z β₀ i k * z i k + logSumExp (fun j ↦ β * z i j) -
        logSumExp (fun j ↦ β₀ * z i j) := by
  have e : ∀ k, tempProb z β₀ i k * log (tempProb z β₀ i k / tempProb z β i k) =
      (β₀ - β) * (tempProb z β₀ i k * z i k) +
        (logSumExp (fun j ↦ β * z i j) - logSumExp (fun j ↦ β₀ * z i j)) * tempProb z β₀ i k := by
    intro k
    rw [log_div (tempProb_pos z β₀ i k).ne' (tempProb_pos z β i k).ne', tempProb, tempProb,
      log_softmax, log_softmax]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ e k, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_tempProb]
  ring

-- The relative entropy of two laws of full support is nonnegative.
private theorem sum_mul_log_div_nonneg (z : ι → κ → ℝ) (β₀ β : ℝ) (i : ι) :
    0 ≤ ∑ k, tempProb z β₀ i k * log (tempProb z β₀ i k / tempProb z β i k) := by
  have h : ∀ k, tempProb z β₀ i k - tempProb z β i k ≤
      tempProb z β₀ i k * log (tempProb z β₀ i k / tempProb z β i k) := by
    intro k
    have hp := tempProb_pos z β₀ i k
    have hq := tempProb_pos z β i k
    have hl := log_le_sub_one_of_pos (div_pos hq hp)
    rw [log_div hq.ne' hp.ne'] at hl
    rw [log_div hp.ne' hq.ne']
    have : tempProb z β₀ i k * (tempProb z β i k / tempProb z β₀ i k - 1) =
        tempProb z β i k - tempProb z β₀ i k := by field_simp
    nlinarith
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ h k
  rw [Finset.sum_sub_distrib, sum_tempProb, sum_tempProb, sub_self] at this
  exact this

omit [Nonempty κ] in
-- The log-sum-exp of the scaled logits is at least each scaled logit.
private theorem le_logSumExp_mul (z : ι → κ → ℝ) (β : ℝ) (i : ι) (k : κ) :
    β * z i k ≤ logSumExp (fun j ↦ β * z i j) := by
  rw [logSumExp, ← log_exp (β * z i k)]
  exact log_le_log (exp_pos _) (Finset.single_le_sum (f := fun j ↦ exp (β * z i j))
    (fun j _ ↦ (exp_pos _).le) (Finset.mem_univ k))

omit [Nonempty κ] in
-- At `β = 0` the expected logit is the average logit.
private theorem sum_tempProb_zero_mul (z : ι → κ → ℝ) (i : ι) :
    ∑ k, tempProb z 0 i k * z i k = (∑ k, z i k) / Fintype.card κ := by
  simp only [tempProb, softmax, zero_mul, exp_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

variable [Fintype ι]

omit [Nonempty κ] in
-- The loss as a sum of log-sum-exp terms, by the definition of the cross-entropy.
private theorem tempLoss_eq (w : ι → ℝ) (z : ι → κ → ℝ) (y : ι → κ) :
    tempLoss w z y = fun β ↦ ∑ i, w i * (logSumExp (fun j ↦ β * z i j) - β * z i (y i)) := rfl

/-- **The derivative of the log-loss in the inverse temperature is the weighted sum of the
expected logits minus the label logits.** Let finitely many examples $i$ have real weights $w_i$,
logits $z_i(k)$ for the classes $k$ of a finite nonempty set, and labels $y_i$. For a real number
$\beta$, the inverse temperature, let $p_\beta(k \mid i) = e^{\beta z_i(k)} / \sum_j e^{\beta
z_i(j)}$ be the confidence of the class $k$ on the example $i$, and $L(\beta) = -\sum_i w_i \log
p_\beta(y_i \mid i)$ the log-loss of the labels. Then $L$ is differentiable at every real number
$\beta$, with derivative $$L'(\beta) = \sum_i w_i \Bigl(\sum_k p_\beta(k \mid i) z_i(k) -
z_i(y_i)\Bigr).$$ The weights may have any sign.

Source: derived here. Temperature scaling, the division of all the logits by one number fitted by
minimizing the log-loss on held-out examples, is from C. Guo, G. Pleiss, Y. Sun and K. Q.
Weinberger, *On Calibration of Modern Neural Networks*, ICML 2017 (not read; unverified). -/
theorem hasDerivAt_tempLoss (w : ι → ℝ) (z : ι → κ → ℝ) (y : ι → κ) (β : ℝ) :
    HasDerivAt (tempLoss w z y) (∑ i, w i * (∑ k, tempProb z β i k * z i k - z i (y i))) β := by
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.const_mul (w i) ?_
  have hline := hasDerivAt_crossEntropy_line (y i) (fun k ↦ β * z i k) (z i)
  have h := HasDerivAt.comp_sub_const β β (by rw [sub_self]; exact hline)
  have hf : (fun x ↦ crossEntropy (y i) ((fun k ↦ β * z i k) + (x - β) • z i)) =
      fun x ↦ crossEntropy (y i) (fun k ↦ x * z i k) := by
    funext x
    congr 1
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hf] at h
  exact h

/-- **The second derivative of the log-loss in the inverse temperature is the weighted sum of the
per-example logit variances. The loss is strictly convex for nonnegative weights if some example of
positive weight has unequal logits.** Let finitely many examples $i$ have weights $w_i$, logits
$z_i(k)$ for the classes $k$ of a finite nonempty set, and labels $y_i$. For a real number $\beta$,
the inverse temperature, let $p_\beta(k \mid i) = e^{\beta z_i(k)} / \sum_j e^{\beta z_i(j)}$ be the
confidence of the class $k$ on the example $i$, $L(\beta) = -\sum_i w_i \log p_\beta(y_i \mid i)$
the log-loss of the labels, and $L'(\beta) = \sum_i w_i \bigl(\sum_k p_\beta(k \mid i) z_i(k) -
z_i(y_i)\bigr)$ its derivative. Then:

1. $L'$ is differentiable at every $\beta$, with derivative $\sum_i w_i \sum_k p_\beta(k \mid i)
   \bigl(z_i(k) - m_\beta(i)\bigr)^2$, where $m_\beta(i) = \sum_j p_\beta(j \mid i) z_i(j)$: the
   weighted sum of the per-example logit variances;
2. if the weights are nonnegative and some example $i$ with $w_i > 0$ has logits that are not
   all equal, $L$ is strictly convex.

The weights may have any sign in item 1.

Source: derived here. Temperature scaling, the division of all the logits by one number fitted by
minimizing the log-loss on held-out examples, is from C. Guo, G. Pleiss, Y. Sun and K. Q.
Weinberger, *On Calibration of Modern Neural Networks*, ICML 2017 (not read; unverified). -/
theorem hasDerivAt_and_strictConvexOn_tempLoss (w : ι → ℝ) (z : ι → κ → ℝ) (y : ι → κ) :
    (∀ β, HasDerivAt (fun b ↦ ∑ i, w i * (∑ k, tempProb z b i k * z i k - z i (y i)))
      (∑ i, w i * ∑ k, tempProb z β i k * (z i k - ∑ j, tempProb z β i j * z i j) ^ 2) β) ∧
    ((∀ i, 0 ≤ w i) → (∃ i, 0 < w i ∧ ∃ k j, z i k ≠ z i j) →
      StrictConvexOn ℝ Set.univ (tempLoss w z y)) := by
  have h2 : ∀ β, HasDerivAt (fun b ↦ ∑ i, w i * (∑ k, tempProb z b i k * z i k - z i (y i)))
      (∑ i, w i * ∑ k, tempProb z β i k * (z i k - ∑ j, tempProb z β i j * z i j) ^ 2) β :=
    fun β ↦ HasDerivAt.fun_sum fun i _ ↦
      (((hasDerivAt_expectedLogit z i β).sub_const (z i (y i))).const_mul (w i))
  have hderiv : deriv (tempLoss w z y) =
      fun β ↦ ∑ i, w i * (∑ k, tempProb z β i k * z i k - z i (y i)) :=
    funext fun β ↦ (hasDerivAt_tempLoss w z y β).deriv
  have hcont : Continuous (tempLoss w z y) :=
    continuous_iff_continuousAt.2 fun β ↦ (hasDerivAt_tempLoss w z y β).continuousAt
  refine ⟨h2, fun hw ⟨i, hi, k, j, hkj⟩ ↦ ?_⟩
  refine StrictMono.strictConvexOn_univ_of_deriv hcont ?_
  rw [hderiv]
  refine strictMono_of_hasDerivAt_pos h2 fun β ↦ ?_
  refine Finset.sum_pos' (fun l _ ↦ mul_nonneg (hw l) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (tempProb_pos z β l k).le (sq_nonneg _))) ⟨i, Finset.mem_univ _, ?_⟩
  exact mul_pos hi (variance_pos z β hkj)


/-- **The excess log-loss of another temperature is the weighted sum of the relative entropies,
plus a first-order term that vanishes when the weighted sums of the logits of the labels and of the
expected logits agree.**
Let finitely many examples $i$ have weights $w_i$, logits $z_i(k)$ for the classes $k$ of a finite
nonempty set, and labels $y_i$. For a real number $\beta$, the inverse temperature, let
$p_\beta(k \mid i) = e^{\beta z_i(k)} / \sum_j e^{\beta z_i(j)}$ be the confidence of the class $k$
on the example $i$, and $L(\beta) = -\sum_i w_i \log p_\beta(y_i \mid i)$ the log-loss of the
labels. For real numbers $\beta_0$ and $\beta$:

1. $L(\beta) - L(\beta_0) = \sum_i w_i \mathrm{KL}\bigl(p_{\beta_0}(\cdot \mid i) \,\|\,
   p_\beta(\cdot \mid i)\bigr) + (\beta - \beta_0) L'(\beta_0)$, where
   $\mathrm{KL}(p \,\|\, q) = \sum_k p(k) \log (p(k)/q(k))$ and
   $L'(\beta_0) = \sum_i w_i \bigl(\sum_k p_{\beta_0}(k \mid i) z_i(k) - z_i(y_i)\bigr)$;
2. if $\sum_i w_i \sum_k p_{\beta_0}(k \mid i) z_i(k) = \sum_i w_i z_i(y_i)$, then
   $L(\beta) - L(\beta_0) = \sum_i w_i \mathrm{KL}\bigl(p_{\beta_0}(\cdot \mid i) \,\|\,
   p_\beta(\cdot \mid i)\bigr)$.

The weights may have any sign.

Source: derived here. Temperature scaling, the division of all the logits by one number fitted by
minimizing the log-loss on held-out examples, is from C. Guo, G. Pleiss, Y. Sun and K. Q.
Weinberger, *On Calibration of Modern Neural Networks*, ICML 2017 (not read; unverified). -/
theorem tempLoss_excess_eq (w : ι → ℝ) (z : ι → κ → ℝ) (y : ι → κ) (β₀ β : ℝ) :
    tempLoss w z y β - tempLoss w z y β₀ =
        ∑ i, w i * ∑ k, tempProb z β₀ i k * log (tempProb z β₀ i k / tempProb z β i k) +
          (β - β₀) * ∑ i, w i * (∑ k, tempProb z β₀ i k * z i k - z i (y i)) ∧
    (∑ i, w i * ∑ k, tempProb z β₀ i k * z i k = ∑ i, w i * z i (y i) →
      tempLoss w z y β - tempLoss w z y β₀ =
        ∑ i, w i * ∑ k, tempProb z β₀ i k * log (tempProb z β₀ i k / tempProb z β i k)) := by
  have h1 : tempLoss w z y β - tempLoss w z y β₀ =
      ∑ i, w i * ∑ k, tempProb z β₀ i k * log (tempProb z β₀ i k / tempProb z β i k) +
        (β - β₀) * ∑ i, w i * (∑ k, tempProb z β₀ i k * z i k - z i (y i)) := by
    rw [tempLoss_eq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_mul_log_div]
    ring
  refine ⟨h1, fun hfoc ↦ ?_⟩
  have h0 : ∑ i, w i * (∑ k, tempProb z β₀ i k * z i k - z i (y i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hfoc, sub_self]
  rw [h1, h0, mul_zero, add_zero]

/-- **For nonnegative weights, a real inverse temperature minimizes log-loss exactly when the
weighted sums of label logits and expected logits agree.** Let finitely many examples $i$ have
weights $w_i$, logits $z_i(k)$ for the classes $k$ of a finite nonempty set, and labels $y_i$. For a
real number $\beta$, the inverse temperature, let $p_\beta(k \mid i) = e^{\beta z_i(k)} / \sum_j
e^{\beta z_i(j)}$ be the confidence of the class $k$ on the example $i$, and $L(\beta) = -\sum_i w_i
\log p_\beta(y_i \mid i)$ the log-loss of the labels. Let the weights be nonnegative (a law when
their sum is $1$). Then:

1. $\beta^*$ minimizes $L$ over all real numbers if and only if
   $\sum_i w_i \sum_k p_{\beta^*}(k \mid i) z_i(k) = \sum_i w_i z_i(y_i)$;
2. if some example $i$ with $w_i > 0$ has a label whose logit is not the largest one,
   $z_i(y_i) < z_i(k)$ for some $k$, and some example $i'$ with $w_{i'} > 0$ has a label whose
   logit is not the smallest one, $z_{i'}(k') < z_{i'}(y_{i'})$ for some $k'$, then $L$ has
   exactly one minimizer;
3. if some example $i$ with $w_i > 0$ has logits that are not all equal, a minimizer $\beta^*$
   of $L$ is positive if and only if $\sum_i w_i \bar z_i < \sum_i w_i z_i(y_i)$, where
   $\bar z_i$ is the average of the logits $z_i(k)$ over the classes;
4. if every example $i$ with $w_i > 0$ has a label of largest logit, $L$ is nonincreasing.

The equality is between weighted sums, without any normalization of the weights. For a minimizer
$\beta^* > 0$, the corresponding temperature is $1/\beta^*$.

Source: For equal positive weights and positive temperature, the equality in item 1 at the fitted
temperature appears in C. Guo, G. Pleiss, Y. Sun and K. Q. Weinberger, *On Calibration of Modern
Neural Networks*, ICML 2017, Supplementary Section S2, Claim 1 (not read; unverified), in the link
with entropy maximization. Derived here: the equivalence for nonnegative weights and all real
inverse temperatures, and items 2 to 4. -/
theorem isMinOn_tempLoss_iff {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (z : ι → κ → ℝ) (y : ι → κ) :
    (∀ β, IsMinOn (tempLoss w z y) Set.univ β ↔
      ∑ i, w i * ∑ k, tempProb z β i k * z i k = ∑ i, w i * z i (y i)) ∧
    ((∃ i, 0 < w i ∧ ∃ k, z i (y i) < z i k) → (∃ i, 0 < w i ∧ ∃ k, z i k < z i (y i)) →
      ∃! β, IsMinOn (tempLoss w z y) Set.univ β) ∧
    ((∃ i, 0 < w i ∧ ∃ k j, z i k ≠ z i j) → ∀ β, IsMinOn (tempLoss w z y) Set.univ β →
      (0 < β ↔ ∑ i, w i * ((∑ k, z i k) / Fintype.card κ) < ∑ i, w i * z i (y i))) ∧
    ((∀ i, 0 < w i → ∀ k, z i k ≤ z i (y i)) → Antitone (tempLoss w z y)) := by
  have hd1 := hasDerivAt_tempLoss w z y
  obtain ⟨hd2, hstrict⟩ := hasDerivAt_and_strictConvexOn_tempLoss w z y
  have hfoc : ∀ β, ∑ i, w i * (∑ k, tempProb z β i k * z i k - z i (y i)) = 0 ↔
      ∑ i, w i * ∑ k, tempProb z β i k * z i k = ∑ i, w i * z i (y i) := fun β ↦ by
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  have hmin : ∀ β, IsMinOn (tempLoss w z y) Set.univ β ↔
      ∑ i, w i * ∑ k, tempProb z β i k * z i k = ∑ i, w i * z i (y i) := by
    intro β
    constructor
    · intro h
      exact (hfoc β).1 ((h.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (hd1 β))
    · intro h
      refine isMinOn_univ_iff.2 fun β' ↦ ?_
      have h1 := (tempLoss_excess_eq w z y β β').2 h
      have h2 : 0 ≤ ∑ i, w i * ∑ k, tempProb z β i k * log (tempProb z β i k / tempProb z β' i k) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sum_mul_log_div_nonneg z β β' i)
      linarith
  -- the loss is at least each of its terms, and each term is nonnegative
  have hlow : ∀ β i, w i * (logSumExp (fun j ↦ β * z i j) - β * z i (y i)) ≤ tempLoss w z y β := by
    intro β i
    rw [tempLoss_eq]
    exact Finset.single_le_sum (f := fun i ↦ w i * (logSumExp (fun j ↦ β * z i j) - β * z i (y i)))
      (fun j _ ↦ mul_nonneg (hw j) (sub_nonneg.2 (le_logSumExp_mul z β j (y j))))
      (Finset.mem_univ i)
  have hL0 : ∀ β, 0 ≤ tempLoss w z y β := fun β ↦ by
    rw [tempLoss_eq]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hw j) (sub_nonneg.2 (le_logSumExp_mul z β j (y j)))
  refine ⟨hmin, fun ⟨i₁, hi₁, k₁, hk₁⟩ ⟨i₂, hi₂, k₂, hk₂⟩ ↦ ?_, fun hvar β hβ ↦ ?_, fun hy ↦ ?_⟩
  · -- the loss grows at least linearly in `|β|`, so a minimum exists on a large interval
    set c₁ := w i₁ * (z i₁ k₁ - z i₁ (y i₁)) with hc₁def
    set c₂ := w i₂ * (z i₂ (y i₂) - z i₂ k₂) with hc₂def
    have hc₁ : 0 < c₁ := mul_pos hi₁ (sub_pos.2 hk₁)
    have hc₂ : 0 < c₂ := mul_pos hi₂ (sub_pos.2 hk₂)
    have hpos : ∀ β, 0 ≤ β → β * c₁ ≤ tempLoss w z y β := fun β hβ ↦ by
      refine le_trans ?_ (hlow β i₁)
      have := le_logSumExp_mul z β i₁ k₁
      rw [hc₁def]
      nlinarith [hw i₁]
    have hneg : ∀ β, β ≤ 0 → -β * c₂ ≤ tempLoss w z y β := fun β hβ ↦ by
      refine le_trans ?_ (hlow β i₂)
      have := le_logSumExp_mul z β i₂ k₂
      rw [hc₂def]
      nlinarith [hw i₂]
    set c := min c₁ c₂ with hcdef
    have hc : 0 < c := lt_min hc₁ hc₂
    set R := tempLoss w z y 0 / c + 1 with hRdef
    have hR : 0 < R := by have := hL0 0; positivity
    have hRc : R * c = tempLoss w z y 0 + c := by rw [hRdef]; field_simp
    have hcont : Continuous (tempLoss w z y) :=
      continuous_iff_continuousAt.2 fun β ↦ (hd1 β).continuousAt
    obtain ⟨β₀, hβ₀mem, hβ₀⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.2 (by linarith : -R ≤ R)) hcont.continuousOn
    have h0mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR.le⟩
    have hglob : IsMinOn (tempLoss w z y) Set.univ β₀ := by
      refine isMinOn_univ_iff.2 fun x ↦ ?_
      by_cases hx : x ∈ Set.Icc (-R) R
      · exact hβ₀ hx
      · have h0 : tempLoss w z y β₀ ≤ tempLoss w z y 0 := hβ₀ h0mem
        rcases not_and_or.1 hx with hx | hx
        · push Not at hx
          have h1 := hneg x (by linarith)
          have h2 : -x * c ≤ -x * c₂ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
          have h3 : R * c < -x * c := mul_lt_mul_of_pos_right (by linarith) hc
          linarith
        · push Not at hx
          have h1 := hpos x (by linarith)
          have h2 : x * c ≤ x * c₁ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
          have h3 : R * c < x * c := mul_lt_mul_of_pos_right hx hc
          linarith
    exact ⟨β₀, hglob, fun β hβ ↦ (hstrict hw ⟨i₁, hi₁, _, _, hk₁.ne⟩).eq_of_isMinOn hβ hglob
      trivial trivial⟩
  · -- the derivative is increasing and vanishes at the minimum
    obtain ⟨i, hi, k, j, hkj⟩ := hvar
    have hsm : StrictMono fun b ↦ ∑ i, w i * (∑ k, tempProb z b i k * z i k - z i (y i)) := by
      refine strictMono_of_hasDerivAt_pos hd2 fun b ↦ ?_
      refine Finset.sum_pos' (fun l _ ↦ mul_nonneg (hw l) (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (tempProb_pos z b l k).le (sq_nonneg _))) ⟨i, Finset.mem_univ _, ?_⟩
      exact mul_pos hi (variance_pos z b hkj)
    have hd0 := (hfoc β).2 ((hmin β).1 hβ)
    rw [← hsm.lt_iff_lt, hd0]
    simp only [sum_tempProb_zero_mul, mul_sub, Finset.sum_sub_distrib, sub_neg]
  · -- the derivative is nonpositive when every label has a largest logit
    refine antitone_of_hasDerivAt_nonpos hd1 fun β ↦ Finset.sum_nonpos fun i _ ↦ ?_
    rcases (hw i).lt_or_eq with hi | hi
    · refine mul_nonpos_of_nonneg_of_nonpos hi.le (sub_nonpos.2 ?_)
      calc ∑ k, tempProb z β i k * z i k ≤ ∑ k, tempProb z β i k * z i (y i) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hy i hi k)
              (tempProb_pos z β i k).le
        _ = z i (y i) := by rw [← Finset.sum_mul, sum_tempProb, one_mul]
    · rw [← hi, zero_mul]


end Loss

/-- **Weights of the example of temperature scaling.** The examples $0, 1, 2, 3$ have two classes
$0$ and $1$. Their weights are $1/4$, $1/4$, $53/120$ and $7/120$, respectively.

Source: introduced here. -/
noncomputable def exampleWeights : Fin 4 → ℝ := ![1 / 4, 1 / 4, 53 / 120, 7 / 120]

/-- **Logits of the example of temperature scaling.** For classes $(0, 1)$, examples $0$ and $1$
have logits $(0, 1)$ and examples $2$ and $3$ have logits $(0, 2)$.

Source: introduced here. -/
noncomputable def exampleLogits : Fin 4 → Fin 2 → ℝ := ![![0, 1], ![0, 1], ![0, 2], ![0, 2]]

/-- **Labels of the example of temperature scaling.** Examples $0$ and $2$ have label $1$ and
examples $1$ and $3$ have label $0$.

Source: introduced here. -/
def exampleLabels : Fin 4 → Fin 2 := ![1, 0, 1, 0]

-- For `β > 0` the confidences are in the order of the logits.
private theorem tempProb_le_iff_le (z : ι → κ → ℝ) {β : ℝ} (hβ : 0 < β) (i : ι) (k j : κ) :
    tempProb z β i k ≤ tempProb z β i j ↔ z i k ≤ z i j := by
  have hS : 0 < ∑ l, exp (β * z i l) :=
    Finset.sum_pos (fun l _ ↦ exp_pos _) ⟨k, Finset.mem_univ k⟩
  rw [tempProb, tempProb, softmax, softmax, div_le_div_iff_of_pos_right hS, exp_le_exp,
    mul_le_mul_iff_right₀ hβ]

/-- **A positive temperature keeps the order of the classes.** Let an example have logits
$z(k)$ for the classes $k$ of a finite set, and for a real number $\beta$ let
$p_\beta(k) = e^{\beta z(k)} / \sum_j e^{\beta z(j)}$. For $\beta > 0$ and classes $k$ and $j$,
$p_\beta(k) \le p_\beta(j)$ if and only if $p_1(k) \le p_1(j)$: the classes are in the same order
as without the temperature, and the predicted class does not change.

Source: that a positive temperature does not change the predicted class, and so not the accuracy, is
stated without proof in C. Guo, G. Pleiss, Y. Sun and K. Q. Weinberger, *On Calibration of Modern
Neural Networks*, ICML 2017, Section 4.2 (not read; unverified). Derived here: this statement for
the order of all the classes, and its proof. -/
theorem tempProb_le_tempProb_iff (z : ι → κ → ℝ) {β : ℝ} (hβ : 0 < β) (i : ι) (k j : κ) :
    tempProb z β i k ≤ tempProb z β i j ↔ tempProb z 1 i k ≤ tempProb z 1 i j := by
  rw [tempProb_le_iff_le z hβ, tempProb_le_iff_le z one_pos]

/-- **At the best temperature the confidences can still be wrong: too high on some examples and
too low on others.** Consider examples $0, 1, 2, 3$, with two classes $0$ and $1$:

* the first two have the logits $(0, 1)$, the labels $1$ and $0$ and the weights $1/4$ and
  $1/4$, so that the label is the class of the larger logit half of the time;
* the last two have the logits $(0, 2)$, the labels $1$ and $0$ and the weights $53/120$ and
  $7/120$, so that the label is the class of the larger logit with frequency $53/60$.

For a real number $\beta$, the inverse temperature, let
$p_\beta(k \mid i) = e^{\beta z_i(k)} / \sum_j e^{\beta z_i(j)}$ and
$L(\beta) = -\sum_i w_i \log p_\beta(y_i \mid i)$. Then:

1. $\log 2$ minimizes $L$ over all real numbers;
2. no other real number minimizes $L$;
3. $p_{\log 2}(1 \mid i) = 2/3$ for the first two examples;
4. $p_{\log 2}(1 \mid i) = 4/5$ for the last two;
5. the weight of the first example is $1/2$ of that of the first two;
6. the weight of the third example is $53/60$ of that of the last two.

So at the best temperature the confidence $2/3$ is too high for examples right half of the time,
and the confidence $4/5$ is too low for examples right with frequency $53/60$.

Source: derived here. Temperature scaling, the division of all the logits by one number fitted by
minimizing the log-loss on held-out examples, is from C. Guo, G. Pleiss, Y. Sun and K. Q.
Weinberger, *On Calibration of Modern Neural Networks*, ICML 2017 (not read; unverified). -/
theorem isMinOn_tempLoss_example :
    IsMinOn (tempLoss exampleWeights exampleLogits exampleLabels) Set.univ (log 2) ∧
    (∀ β, IsMinOn (tempLoss exampleWeights exampleLogits exampleLabels) Set.univ β →
      β = log 2) ∧
    tempProb exampleLogits (log 2) 0 1 = 2 / 3 ∧ tempProb exampleLogits (log 2) 2 1 = 4 / 5 ∧
    exampleWeights 0 / (exampleWeights 0 + exampleWeights 1) = 1 / 2 ∧
    exampleWeights 2 / (exampleWeights 2 + exampleWeights 3) = 53 / 60 := by
  have hw : ∀ i, 0 ≤ exampleWeights i := by
    intro i
    fin_cases i <;> norm_num [exampleWeights]
  have e1 : exp (log 2) = 2 := exp_log two_pos
  have e2 : exp (log 2 * 2) = 4 := by
    rw [mul_two, exp_add, e1]
    norm_num
  -- the confidences at `β = log 2`
  have hp : ∀ i k, tempProb exampleLogits (log 2) i k =
      ![![1 / 3, 2 / 3], ![1 / 3, 2 / 3], ![1 / 5, 4 / 5], ![1 / 5, 4 / 5]] i k := by
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp [tempProb, softmax, exampleLogits, Fin.sum_univ_two, e1, e2] <;> norm_num
  have h := isMinOn_tempLoss_iff hw exampleLogits exampleLabels
  have hfoc : ∑ i, exampleWeights i * ∑ k, tempProb exampleLogits (log 2) i k *
      exampleLogits i k = ∑ i, exampleWeights i * exampleLogits i (exampleLabels i) := by
    simp only [hp, Fin.sum_univ_four, Fin.sum_univ_two]
    norm_num [exampleWeights, exampleLogits, exampleLabels]
  have hmin := (h.1 (log 2)).2 hfoc
  obtain ⟨β₀, -, huniq⟩ := h.2.1 ⟨1, by norm_num [exampleWeights], 1, by
      norm_num [exampleLogits, exampleLabels]⟩
    ⟨0, by norm_num [exampleWeights], 0, by norm_num [exampleLogits, exampleLabels]⟩
  refine ⟨hmin, fun β hβ ↦ (huniq β hβ).trans (huniq _ hmin).symm, ?_, ?_, ?_, ?_⟩
  · rw [hp]
    rfl
  · rw [hp]
    rfl
  · norm_num [exampleWeights]
  · norm_num [exampleWeights]

end Cslib.MachineLearning.TemperatureScaling
