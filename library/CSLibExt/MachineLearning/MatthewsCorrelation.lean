/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic

/-!
# The square of the Matthews correlation is informedness times markedness

For a binary confusion table with nonnegative counts, true positives $TP$, false positives $FP$,
false negatives $FN$ and true negatives $TN$, and positive margins, the Matthews correlation
coefficient is the correlation of the label and the prediction under the empirical law of the pairs.
Its square is the product of the informedness $J$, the true positive rate plus the true negative
rate minus one, and the markedness $MK$, the positive plus the negative predictive value minus one.
Each of the three is positive, zero or negative exactly as $TP \cdot TN - FP \cdot FN$ is, so they
vanish together, exactly when the prediction is independent of the label. The Matthews correlation
lies in $[-1, 1]$, with $1$ exactly when $FP = FN = 0$ and $-1$ exactly when $TP = TN = 0$. All of
this but the range holds as an identity for real entries with positive margins, with the normalized
weights of the table in place of the empirical law.

* `law`, `label`, `prediction`: the normalized weights of the pairs (label, prediction), which are
  the empirical law for nonnegative counts, and the two indicators.
* `mcc`, `informedness`, `markedness`: the three numbers.
* `mcc_eq_correlation`, `mcc_sq_eq_mul`, `sign_eq`: the covariance over the square root of the
  product of the variances, the square, and the signs.
* `mcc_mem_Icc`: the range for nonnegative counts, with its endpoints.
* `mcc_eq_zero_iff`: the value $0$ exactly when every weight is the product of its marginal weights.

**Reading.** For $TP = 40$, $FP = 10$, $FN = 20$, $TN = 30$, the informedness is $5/12$, the
markedness $2/5$, and the Matthews correlation $1/\sqrt 6$, whose square is their product $1/6$
(tests).

## References

* B. W. Matthews, *Comparison of the predicted and observed secondary structure of T4 phage
  lysozyme*, Biochimica et Biophysica Acta 405 (1975), 442–451.
* D. M. W. Powers, *Evaluation: from precision, recall and F-measure to ROC, informedness,
  markedness and correlation*, Journal of Machine Learning Technologies 2 (2011), 37–63.
-/

@[expose] public section

namespace Cslib.MachineLearning.MatthewsCorrelation

open Real MathlibExt.Probability.FiniteProbability

/-- **The normalized weights of the pairs (label, prediction).** For the entries $TP$, $FP$, $FN$,
$TN$ of a binary confusion table (true positives, false positives, false negatives and true
negatives), the weight of each pair (label, prediction) on the Booleans: $TP/N$ for (true, true),
$FP/N$ for (false, true), $FN/N$ for (true, false) and $TN/N$ for (false, false), with
$N = TP + FP + FN + TN$. For nonnegative entries of positive total it is the empirical law of the
pairs. Lean's division by $0$ gives $0$ when a denominator vanishes; the theorems assume the margins
$TP + FP$, $TP + FN$, $TN + FP$ and $TN + FN$ positive.

Source: derived here. -/
noncomputable def law (tp fp fn tn : ℝ) : Bool × Bool → ℝ
  | (true, true) => tp / (tp + fp + fn + tn)
  | (false, true) => fp / (tp + fp + fn + tn)
  | (true, false) => fn / (tp + fp + fn + tn)
  | (false, false) => tn / (tp + fp + fn + tn)

/-- **The label as a number.** For a pair (label, prediction) of Booleans, $1$ when the label is
true and $0$ otherwise.

Source: derived here. -/
def label (z : Bool × Bool) : ℝ := if z.1 then 1 else 0

/-- **The prediction as a number.** For a pair (label, prediction) of Booleans, $1$ when the
prediction is true and $0$ otherwise.

Source: derived here. -/
def prediction (z : Bool × Bool) : ℝ := if z.2 then 1 else 0

/-- **The Matthews correlation coefficient.** For the counts $TP$, $FP$, $FN$, $TN$ of a binary
confusion table (true positives, false positives, false negatives and true negatives), the number

$$\mathrm{MCC} = \frac{TP \cdot TN - FP \cdot FN}{\sqrt{(TP + FP)(TP + FN)(TN + FP)(TN + FN)}}.$$

Lean's division by $0$ gives $0$ when a denominator vanishes; the theorems assume the margins
$TP + FP$, $TP + FN$, $TN + FP$ and $TN + FN$ positive.

Source: in substance, B. W. Matthews, *Comparison of the predicted and observed secondary structure
of T4 phage lysozyme*, Biochimica et Biophysica Acta 405 (1975), 442–451. -/
noncomputable def mcc (tp fp fn tn : ℝ) : ℝ :=
  (tp * tn - fp * fn) / √((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))

/-- **Informedness.** For the counts $TP$, $FP$, $FN$, $TN$ of a binary confusion table (true
positives, false positives, false negatives and true negatives), the true positive rate plus the
true negative rate minus one, $J = TP/(TP + FN) + TN/(TN + FP) - 1$. Lean's division by $0$ gives
$0$ when a denominator vanishes; the theorems assume the margins $TP + FP$, $TP + FN$, $TN + FP$ and
$TN + FN$ positive.

Source: in substance, D. M. W. Powers, *Evaluation: from precision, recall and F-measure to ROC,
informedness, markedness and correlation*, Journal of Machine Learning Technologies 2 (2011), 37–63.
-/
noncomputable def informedness (tp fp fn tn : ℝ) : ℝ := tp / (tp + fn) + tn / (tn + fp) - 1

/-- **Markedness.** For the counts $TP$, $FP$, $FN$, $TN$ of a binary confusion table (true
positives, false positives, false negatives and true negatives), the positive predictive value plus
the negative predictive value minus one, $MK = TP/(TP + FP) + TN/(TN + FN) - 1$. Lean's division by
$0$ gives $0$ when a denominator vanishes; the theorems assume the margins $TP + FP$, $TP + FN$,
$TN + FP$ and $TN + FN$ positive.

Source: in substance, D. M. W. Powers, *Evaluation: from precision, recall and F-measure to ROC,
informedness, markedness and correlation*, Journal of Machine Learning Technologies 2 (2011), 37–63.
-/
noncomputable def markedness (tp fp fn tn : ℝ) : ℝ := tp / (tp + fp) + tn / (tn + fn) - 1

variable {tp fp fn tn : ℝ}

-- The sign of a quotient by a positive number is the sign of the numerator.
private lemma sign_div_pos {x s : ℝ} (hs : 0 < s) : SignType.sign (x / s) = SignType.sign x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [sign_neg h, sign_neg (div_neg_of_neg_of_pos h hs)]
  · rw [h, zero_div]
  · rw [sign_pos h, sign_pos (div_pos h hs)]

-- The square root of the product of the margins is positive.
private lemma sqrt_margins_pos (h1 : 0 < tp + fp) (h2 : 0 < tp + fn) (h3 : 0 < tn + fp)
    (h4 : 0 < tn + fn) : 0 < √((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)) :=
  Real.sqrt_pos.2 (by positivity)

-- The informedness in closed form.
private lemma informedness_eq (h2 : 0 < tp + fn) (h3 : 0 < tn + fp) :
    informedness tp fp fn tn = (tp * tn - fp * fn) / ((tp + fn) * (tn + fp)) := by
  rw [informedness]
  field_simp
  ring

-- The markedness in closed form.
private lemma markedness_eq (h1 : 0 < tp + fp) (h4 : 0 < tn + fn) :
    markedness tp fp fn tn = (tp * tn - fp * fn) / ((tp + fp) * (tn + fn)) := by
  rw [markedness]
  field_simp
  ring

-- The product of the margins minus the square of `TP·TN − FP·FN` is a sum of nonnegative terms.
private lemma margins_sub_sq :
    (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) - (tp * tn - fp * fn) ^ 2 =
      4 * (tp * fp * fn * tn) + (tp * tn + fp * fn) * (tp * fp + fn * tn + tp * fn + fp * tn) +
        (tp * fn + fp * tn) * (tp * fp + fn * tn) := by
  ring

-- The expectations, covariance and variances of the label and the prediction.
private lemma moments (h1 : 0 < tp + fp) (h4 : 0 < tn + fn) :
    covariance (law tp fp fn tn) label prediction =
        (tp * tn - fp * fn) / (tp + fp + fn + tn) ^ 2 ∧
      variance (law tp fp fn tn) label = (tp + fn) * (fp + tn) / (tp + fp + fn + tn) ^ 2 ∧
      variance (law tp fp fn tn) prediction =
        (tp + fp) * (fn + tn) / (tp + fp + fn + tn) ^ 2 := by
  have hN0 : tp + fp + fn + tn ≠ 0 := by linarith
  have hE1 : expectation (law tp fp fn tn) label = (tp + fn) / (tp + fp + fn + tn) := by
    simp only [expectation, Fintype.sum_prod_type, Fintype.sum_bool, law, label, ↓reduceIte,
      Bool.false_eq_true]
    field_simp
    ring
  have hE2 : expectation (law tp fp fn tn) prediction = (tp + fp) / (tp + fp + fn + tn) := by
    simp only [expectation, Fintype.sum_prod_type, Fintype.sum_bool, law, prediction,
      ↓reduceIte, Bool.false_eq_true]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [covariance, hE1, hE2]
    simp only [expectation, Fintype.sum_prod_type, Fintype.sum_bool, law, label, prediction,
      ↓reduceIte, Bool.false_eq_true]
    field_simp
    ring
  · simp only [variance, hE1]
    simp only [expectation, Fintype.sum_prod_type, Fintype.sum_bool, law, label, ↓reduceIte,
      Bool.false_eq_true]
    field_simp
    ring
  · simp only [variance, hE2]
    simp only [expectation, Fintype.sum_prod_type, Fintype.sum_bool, law, prediction,
      ↓reduceIte, Bool.false_eq_true]
    field_simp
    ring

/-- **For positive margins, the Matthews correlation is the covariance of the label and the
prediction divided by the square root of the product of their variances, with the normalized weights
of the table.** For real entries $TP$, $FP$, $FN$, $TN$ of a binary confusion table with the margins
$TP + FP$, $TP + FN$, $TN + FP$ and $TN + FN$ positive, the Matthews correlation equals the
covariance of the label and the prediction divided by the square root of the product of their
variances, computed with the normalized weights of the pairs. For nonnegative counts these weights
are the empirical law of the pairs, and the quotient is the correlation of the label and the
prediction.

Source: in substance, B. W. Matthews, *Comparison of the predicted and observed secondary structure
of T4 phage lysozyme*, Biochimica et Biophysica Acta 405 (1975), 442–451. -/
theorem mcc_eq_correlation (h1 : 0 < tp + fp) (h2 : 0 < tp + fn) (h3 : 0 < tn + fp)
    (h4 : 0 < tn + fn) :
    mcc tp fp fn tn = covariance (law tp fp fn tn) label prediction /
      √(variance (law tp fp fn tn) label * variance (law tp fp fn tn) prediction) := by
  obtain ⟨hcov, hv1, hv2⟩ := moments h1 h4
  have hN0 : 0 < tp + fp + fn + tn := by linarith
  have hprod : (tp + fn) * (fp + tn) / (tp + fp + fn + tn) ^ 2 *
      ((tp + fp) * (fn + tn) / (tp + fp + fn + tn) ^ 2) =
      (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) / ((tp + fp + fn + tn) ^ 2) ^ 2 := by
    field_simp
    ring
  rw [hcov, hv1, hv2, hprod, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity),
    mcc]
  have := sqrt_margins_pos h1 h2 h3 h4
  field_simp

/-- **For positive margins, the square of the Matthews correlation is informedness times
markedness.** For real entries $TP$, $FP$, $FN$, $TN$ of a binary confusion table with the margins
$TP + FP$, $TP + FN$, $TN + FP$ and $TN + FN$ positive, $\mathrm{MCC}^2 = J \cdot MK$, with $J$ the
informedness and $MK$ the markedness.

Source: in substance, D. M. W. Powers, *Evaluation: from precision, recall and F-measure to ROC,
informedness, markedness and correlation*, Journal of Machine Learning Technologies 2 (2011), 37–63.
-/
theorem mcc_sq_eq_mul (h1 : 0 < tp + fp) (h2 : 0 < tp + fn) (h3 : 0 < tn + fp)
    (h4 : 0 < tn + fn) :
    mcc tp fp fn tn ^ 2 = informedness tp fp fn tn * markedness tp fp fn tn := by
  rw [informedness_eq h2 h3, markedness_eq h1 h4, mcc, div_pow,
    Real.sq_sqrt (by positivity)]
  field_simp

/-- **For positive margins, the Matthews correlation, informedness and markedness have the sign of
$TP \cdot TN - FP \cdot FN$.** For real entries $TP$, $FP$, $FN$, $TN$ of a binary confusion table
with the margins $TP + FP$, $TP + FN$, $TN + FP$ and $TN + FN$ positive, each of the three is
positive, zero or negative exactly as $TP \cdot TN - FP \cdot FN$ is.

Source: in substance, D. M. W. Powers, *Evaluation: from precision, recall and F-measure to ROC,
informedness, markedness and correlation*, Journal of Machine Learning Technologies 2 (2011), 37–63.
-/
theorem sign_eq (h1 : 0 < tp + fp) (h2 : 0 < tp + fn) (h3 : 0 < tn + fp)
    (h4 : 0 < tn + fn) :
    SignType.sign (mcc tp fp fn tn) = SignType.sign (tp * tn - fp * fn) ∧
      SignType.sign (informedness tp fp fn tn) = SignType.sign (tp * tn - fp * fn) ∧
      SignType.sign (markedness tp fp fn tn) = SignType.sign (tp * tn - fp * fn) := by
  refine ⟨sign_div_pos (sqrt_margins_pos h1 h2 h3 h4), ?_, ?_⟩
  · rw [informedness_eq h2 h3]
    exact sign_div_pos (by positivity)
  · rw [markedness_eq h1 h4]
    exact sign_div_pos (by positivity)

-- Two nonnegative numbers of sum `0` are both `0`.
private lemma eq_zero_of_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) :
    x = 0 ∧ y = 0 :=
  ⟨by linarith, by linarith⟩

-- A product `x * y = 0` with `x > 0` forces `y = 0`.
private lemma eq_zero_of_mul {x y : ℝ} (hx : 0 < x) (h : x * y = 0) : y = 0 :=
  (mul_eq_zero.1 h).resolve_left hx.ne'

-- A product `x * y = 0` with `y > 0` forces `x = 0`.
private lemma eq_zero_of_mul' {x y : ℝ} (hy : 0 < y) (h : x * y = 0) : x = 0 :=
  (mul_eq_zero.1 h).resolve_right hy.ne'

/-- **For nonnegative counts with positive margins, the Matthews correlation lies in $[-1, 1]$,
with $1$ exactly when $FP = FN = 0$ and $-1$ exactly when $TP = TN = 0$.** For nonnegative counts
$TP$, $FP$, $FN$, $TN$ of a binary confusion table with the margins positive,
$-1 \le \mathrm{MCC} \le 1$, $\mathrm{MCC} = 1$ exactly when $FP = FN = 0$, and $\mathrm{MCC} = -1$
exactly when $TP = TN = 0$.

Source: in substance, B. W. Matthews, *Comparison of the predicted and observed secondary structure
of T4 phage lysozyme*, Biochimica et Biophysica Acta 405 (1975), 442–451. -/
theorem mcc_mem_Icc (htp : 0 ≤ tp) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) (htn : 0 ≤ tn)
    (h1 : 0 < tp + fp) (h2 : 0 < tp + fn) (h3 : 0 < tn + fp) (h4 : 0 < tn + fn) :
    mcc tp fp fn tn ∈ Set.Icc (-1) 1 ∧ (mcc tp fp fn tn = 1 ↔ fp = 0 ∧ fn = 0) ∧
      (mcc tp fp fn tn = -1 ↔ tp = 0 ∧ tn = 0) := by
  have hs := sqrt_margins_pos h1 h2 h3 h4
  have hgap := margins_sub_sq (tp := tp) (fp := fp) (fn := fn) (tn := tn)
  have hA : 0 ≤ 4 * (tp * fp * fn * tn) := by positivity
  have hB : 0 ≤ (tp * tn + fp * fn) * (tp * fp + fn * tn + tp * fn + fp * tn) := by positivity
  have hC : 0 ≤ (tp * fn + fp * tn) * (tp * fp + fn * tn) := by positivity
  generalize hD : (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) = D at hs hgap
  generalize hΔ : tp * tn - fp * fn = Δ at hgap
  have hmcc : mcc tp fp fn tn = Δ / √D := by rw [mcc, hD, hΔ]
  have hD0 : 0 ≤ D := by rw [← hD]; positivity
  have hle : Δ ^ 2 ≤ D := by linarith
  have habs : |Δ| ≤ √D := Real.abs_le_sqrt hle
  -- equality in `Δ² ≤ D` forces `(TP·FN + FP·TN)(TP·FP + FN·TN) = 0`
  have heq : Δ ^ 2 = D → (tp * fn + fp * tn) * (tp * fp + fn * tn) = 0 := fun h => by linarith
  have hpq := mul_nonneg htp hfn
  have hpr := mul_nonneg hfp htn
  have hps := mul_nonneg htp hfp
  have hpt := mul_nonneg hfn htn
  refine ⟨⟨?_, ?_⟩, ⟨fun h => ?_, fun ⟨hfp0, hfn0⟩ => ?_⟩, ⟨fun h => ?_, fun ⟨htp0, htn0⟩ => ?_⟩⟩
  · rw [hmcc, le_div_iff₀ hs]
    linarith [neg_abs_le Δ]
  · rw [hmcc, div_le_one hs]
    linarith [le_abs_self Δ]
  · rw [hmcc, div_eq_one_iff_eq hs.ne'] at h
    have hΔ0 : 0 < Δ := h ▸ hs
    have hz := heq (by rw [h, Real.sq_sqrt hD0])
    have hpos : 0 < tp * tn := by have := mul_nonneg hfp hfn; linarith
    have htp0 : 0 < tp := lt_of_le_of_ne htp fun h0 => by rw [← h0, zero_mul] at hpos; linarith
    have htn0 : 0 < tn := lt_of_le_of_ne htn fun h0 => by rw [← h0, mul_zero] at hpos; linarith
    rcases mul_eq_zero.1 hz with hz | hz
    · obtain ⟨ha, hb⟩ := eq_zero_of_add hpq hpr hz
      exact ⟨eq_zero_of_mul' htn0 hb, eq_zero_of_mul htp0 ha⟩
    · obtain ⟨ha, hb⟩ := eq_zero_of_add hps hpt hz
      exact ⟨eq_zero_of_mul htp0 ha, eq_zero_of_mul' htn0 hb⟩
  · have htp0 : 0 < tp := by rw [hfn0] at h2; linarith
    have htn0 : 0 < tn := by rw [hfp0] at h3; linarith
    rw [mcc, hfp0, hfn0]
    simp only [add_zero, mul_zero, sub_zero]
    rw [show tp * tp * tn * tn = (tp * tn) ^ 2 by ring, Real.sqrt_sq (by positivity),
      div_self (by positivity)]
  · rw [hmcc, div_eq_iff hs.ne', neg_one_mul] at h
    have hΔ0 : Δ < 0 := by rw [h]; linarith
    have hz := heq (by rw [h, neg_sq, Real.sq_sqrt hD0])
    have hpos : 0 < fp * fn := by have := mul_nonneg htp htn; linarith
    have hfp0 : 0 < fp := lt_of_le_of_ne hfp fun h0 => by rw [← h0, zero_mul] at hpos; linarith
    have hfn0 : 0 < fn := lt_of_le_of_ne hfn fun h0 => by rw [← h0, mul_zero] at hpos; linarith
    rcases mul_eq_zero.1 hz with hz | hz
    · obtain ⟨ha, hb⟩ := eq_zero_of_add hpq hpr hz
      exact ⟨eq_zero_of_mul' hfn0 ha, eq_zero_of_mul hfp0 hb⟩
    · obtain ⟨ha, hb⟩ := eq_zero_of_add hps hpt hz
      exact ⟨eq_zero_of_mul' hfp0 ha, eq_zero_of_mul hfn0 hb⟩
  · have hfp0 : 0 < fp := by rw [htp0] at h1; linarith
    have hfn0 : 0 < fn := by rw [htp0] at h2; linarith
    rw [mcc, htp0, htn0]
    simp only [zero_add, zero_mul, zero_sub]
    rw [show fp * fn * fp * fn = (fp * fn) ^ 2 by ring, Real.sqrt_sq (by positivity),
      neg_div, div_self (by positivity)]

-- The weight of a pair minus the product of its marginal weights is `± (TP·TN − FP·FN)/N²`.
private lemma law_sub_mul (h1 : 0 < tp + fp) (h4 : 0 < tn + fn) (a b : Bool) :
    law tp fp fn tn (a, b) - (∑ b', law tp fp fn tn (a, b')) * (∑ a', law tp fp fn tn (a', b)) =
      (if a = b then 1 else -1) * ((tp * tn - fp * fn) / (tp + fp + fn + tn) ^ 2) := by
  have hN0 : tp + fp + fn + tn ≠ 0 := by linarith
  simp only [Fintype.sum_bool]
  cases a <;> cases b <;> simp only [law, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
    field_simp <;> ring

/-- **For positive margins, the Matthews correlation vanishes exactly when the normalized weight
of each pair is the product of its two marginal weights.** For real entries $TP$, $FP$, $FN$, $TN$
of a binary confusion table with the margins $TP + FP$, $TP + FN$, $TN + FP$ and $TN + FN$ positive,
$\mathrm{MCC} = 0$ exactly when the weight of each pair (label, prediction) is the product of its
two marginal weights. For nonnegative counts this says that the label and the prediction are
independent under the empirical law of the pairs.

Source: in substance, B. W. Matthews, *Comparison of the predicted and observed secondary structure
of T4 phage lysozyme*, Biochimica et Biophysica Acta 405 (1975), 442–451. -/
theorem mcc_eq_zero_iff (h1 : 0 < tp + fp) (h2 : 0 < tp + fn) (h3 : 0 < tn + fp)
    (h4 : 0 < tn + fn) :
    mcc tp fp fn tn = 0 ↔ ∀ a b : Bool, law tp fp fn tn (a, b) =
      (∑ b', law tp fp fn tn (a, b')) * (∑ a', law tp fp fn tn (a', b)) := by
  have hs := sqrt_margins_pos h1 h2 h3 h4
  have hN0 : 0 < tp + fp + fn + tn := by linarith
  rw [mcc, div_eq_zero_iff, or_iff_left hs.ne']
  constructor
  · intro h a b
    have := law_sub_mul h1 h4 a b
    rw [h, zero_div, mul_zero] at this
    linarith
  · intro h
    have := law_sub_mul h1 h4 true true
    rw [h true true, sub_self] at this
    simp only [↓reduceIte, one_mul] at this
    have h0 := this.symm
    rw [div_eq_zero_iff] at h0
    exact h0.resolve_right (by positivity)

end Cslib.MachineLearning.MatthewsCorrelation
