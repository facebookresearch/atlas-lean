/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Under label shift, an invertible confusion matrix recovers the test label weights

When only the frequencies of the labels change between training and test data, can they be recovered
from a classifier's predictions on test data? A fixed classifier $h$ maps a finite set of inputs to
a finite set of labels. Training and test data have the same conditional weights $K(x \mid y)$ of an
input given a label, and label weights $p$ and $q$, with $p(y) > 0$ for every label; when
$K(\cdot \mid y)$, $p$ and $q$ are probability laws, this is label shift. Let
$C(\hat y, y) = \sum_{x : h(x) = \hat y} K(x \mid y) p(y)$ be the confusion matrix on training data,
$\mu(\hat y) = \sum_{x : h(x) = \hat y} \sum_y K(x \mid y) q(y)$ the weights of the predictions on
test data, and $w(y) = q(y)/p(y)$.

* `confusion`, `predLaw`: the confusion matrix $C$ and the weights $\mu$ of the predictions.
* `predLaw_eq_mulVec`: $\mu = C w$.
* `identify`: if $C$ is invertible, $w = C^{-1} \mu$, and two test label weights with the same
  weights of predictions are equal.
* `weighted_risk`: for every predictor and every loss, the training risk weighted by $w(y)$ is the
  test risk.
* `predLaw_const`: for a constant classifier and conditional weights of total $1$, any two test
  label weights of the same total give the same weights of predictions, and with at least two labels
  the confusion matrix has determinant $0$.

**Reading.** For two labels with training law $(1/2, 1/2)$ and a classifier of sensitivity $9/10$
and specificity $4/5$, a share $3/10$ of positive predictions on test data forces the test share
$1/7$ of positive labels, and $w = (12/7, 2/7)$ on the negative and the positive label.

## References

* Z. C. Lipton, Y.-X. Wang and A. J. Smola, *Detecting and correcting for label shift with black box
  predictors*, ICML 2018.
* M. Saerens, P. Latinne and C. Decaestecker, *Adjusting the outputs of a classifier to new a priori
  probabilities: a simple procedure*, Neural Computation 14 (2002).
* H. Shimodaira, *Improving predictive inference under covariate shift by weighting the
  log-likelihood function*, Journal of Statistical Planning and Inference 90 (2000).
* W. J. Rogan and B. Gladen, *Estimating prevalence from the results of a screening test*, American
  Journal of Epidemiology 107 (1978).
-/

@[expose] public section

namespace Cslib.MachineLearning.LabelShift

open Finset Matrix

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- **The confusion matrix of a classifier.** For conditional weights $K(x \mid y)$ of an input $x$
given a label $y$, label weights $p$ and a classifier $h$ from inputs to labels, the matrix
$C(\hat y, y) = \sum_{x : h(x) = \hat y} K(x \mid y) p(y)$. When $K(\cdot \mid y)$ and $p$ are
probability laws, $C(\hat y, y)$ is the probability that the classifier predicts $\hat y$ and the
label is $y$.

Source: notation introduced here; in substance, the confusion matrix of Z. C. Lipton, Y.-X. Wang and
A. J. Smola, *Detecting and correcting for label shift with black box predictors*, ICML 2018. -/
noncomputable def confusion (K : X → Y → ℝ) (p : Y → ℝ) (h : X → Y) : Matrix Y Y ℝ :=
  fun ŷ y => ∑ x, if h x = ŷ then K x y * p y else 0

/-- **The weights of the predictions of a classifier.** For conditional weights $K(x \mid y)$ of an
input $x$ given a label $y$, label weights $q$ and a classifier $h$ from inputs to labels, the
weights $\mu(\hat y) = \sum_{x : h(x) = \hat y} \sum_y K(x \mid y) q(y)$. When $K(\cdot \mid y)$ and
$q$ are probability laws, $\mu(\hat y)$ is the probability that the classifier predicts $\hat y$.

Source: notation introduced here; in substance, the distribution of predictions of Z. C. Lipton,
Y.-X. Wang and A. J. Smola, *Detecting and correcting for label shift with black box predictors*,
ICML 2018. -/
noncomputable def predLaw (K : X → Y → ℝ) (q : Y → ℝ) (h : X → Y) : Y → ℝ :=
  fun ŷ => ∑ x, ∑ y, if h x = ŷ then K x y * q y else 0

/-- **When training and test data have the same conditional weights of the input given the label and
every label has a positive training weight, the weights of the test predictions are the training
confusion matrix applied to the ratios of the label weights.** Let training and test data on finite
sets have the weights $K(x \mid y) p(y)$ and $K(x \mid y) q(y)$ of an input $x$ and a label $y$,
with $p(y) > 0$ for every label. For every classifier $h$,
$\mu(\hat y) = \sum_y C(\hat y, y) \, q(y)/p(y)$, where $C$ is the confusion matrix on training data
and $\mu$ the weights of the predictions on test data.

Source: in substance, Z. C. Lipton, Y.-X. Wang and A. J. Smola, *Detecting and correcting for label
shift with black box predictors*, ICML 2018; derived here: this statement. -/
theorem predLaw_eq_mulVec {K : X → Y → ℝ} {p : Y → ℝ} (hp : ∀ y, 0 < p y) (q : Y → ℝ)
    (h : X → Y) :
    predLaw K q h = confusion K p h *ᵥ fun y => q y / p y := by
  funext ŷ
  simp only [predLaw, confusion, mulVec, dotProduct, sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have := (hp y).ne'
  split_ifs
  · field_simp
  · simp

/-- **When training and test data have the same conditional weights of the input given the label and
every label has a positive training weight, an invertible training confusion matrix determines the
test label weights from the weights of the test predictions.** Let training and test data on finite
sets have the weights $K(x \mid y) p(y)$ and $K(x \mid y) q(y)$ of an input $x$ and a label $y$,
with $p(y) > 0$ for every label, and let $h$ be a classifier whose confusion matrix $C$ on training
data has a nonzero determinant. Then $q(y)/p(y) = (C^{-1} \mu)(y)$ for every label, where $\mu$
denotes the weights of the predictions on test data, and all test label weights $q'$ with the same
weights of predictions as $q$ are equal to $q$.

Source: in substance, Z. C. Lipton, Y.-X. Wang and A. J. Smola, *Detecting and correcting for label
shift with black box predictors*, ICML 2018, and M. Saerens, P. Latinne and C. Decaestecker,
*Adjusting the outputs of a classifier to new a priori probabilities: a simple procedure*, Neural
Computation 14 (2002); for two classes, W. J. Rogan and B. Gladen, *Estimating prevalence from the
results of a screening test*, American Journal of Epidemiology 107 (1978). Derived here: this
statement. -/
theorem identify {K : X → Y → ℝ} {p : Y → ℝ} (hp : ∀ y, 0 < p y) (q : Y → ℝ) {h : X → Y}
    (hdet : IsUnit (confusion K p h).det) :
    (fun y => q y / p y) = (confusion K p h)⁻¹ *ᵥ predLaw K q h ∧
      ∀ q' : Y → ℝ, predLaw K q' h = predLaw K q h → q' = q := by
  have key : ∀ q : Y → ℝ, (fun y => q y / p y) = (confusion K p h)⁻¹ *ᵥ predLaw K q h :=
    fun q => by rw [predLaw_eq_mulVec hp, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  refine ⟨key q, fun q' hq' => funext fun y => ?_⟩
  have h1 : q' y / p y = q y / p y := congrFun ((key q').trans (hq' ▸ (key q).symm)) y
  rwa [div_left_inj₀ (hp y).ne'] at h1

omit [DecidableEq Y] in
/-- **When training and test data have the same conditional weights of the input given the label and
every label has a positive training weight, the training risk weighted by the ratio of the label
weights is the test risk, for every predictor and every loss.** Let training and test data on finite
sets have the weights $K(x \mid y) p(y)$ and $K(x \mid y) q(y)$ of an input $x$ and a label $y$,
with $p(y) > 0$ for every label. For every predictor $f$ with values in any set and every real loss
$\ell$, with $w(y) = q(y)/p(y)$,

$$
\sum_{x, y} K(x \mid y) p(y) w(y) \ell(f(x), y) = \sum_{x, y} K(x \mid y) q(y) \ell(f(x), y).
$$

Source: in substance, the importance weighting of H. Shimodaira, *Improving predictive inference
under covariate shift by weighting the log-likelihood function*, Journal of Statistical Planning and
Inference 90 (2000), with the weights of Z. C. Lipton, Y.-X. Wang and A. J. Smola, *Detecting and
correcting for label shift with black box predictors*, ICML 2018; derived here: this statement. -/
theorem weighted_risk {Z : Type*} {K : X → Y → ℝ} {p : Y → ℝ} (hp : ∀ y, 0 < p y) (q : Y → ℝ)
    (f : X → Z) (ℓ : Z → Y → ℝ) :
    ∑ x, ∑ y, K x y * p y * (q y / p y) * ℓ (f x) y = ∑ x, ∑ y, K x y * q y * ℓ (f x) y := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have := (hp y).ne'
  field_simp

/-- **For a constant classifier and conditional weights of total $1$, any two test label weights of
the same total give the same weights of predictions, and with at least two labels the confusion
matrix has determinant $0$.** Let $K(x \mid y)$ be conditional weights of an input given a label
with $\sum_x K(x \mid y) = 1$ for every label, and let the classifier predict the label $\hat y_0$
at every input. Then any two test label weights $q$ and $q'$ with $\sum_y q(y) = \sum_y q'(y)$ give
the same weights of predictions; and for every label weights $p$ and every label $y_1 \ne \hat y_0$,
the confusion matrix has determinant $0$.

Source: derived here. -/
theorem predLaw_const {K : X → Y → ℝ} (hK : ∀ y, ∑ x, K x y = 1) (ŷ₀ : Y) :
    (∀ q q' : Y → ℝ, ∑ y, q y = ∑ y, q' y →
      predLaw K q (fun _ => ŷ₀) = predLaw K q' (fun _ => ŷ₀)) ∧
      ∀ (p : Y → ℝ) (y₁ : Y), y₁ ≠ ŷ₀ → (confusion K p fun _ => ŷ₀).det = 0 := by
  -- the predictions are all at `ŷ₀`, with total weight `∑ q`
  have hμ : ∀ q : Y → ℝ, predLaw K q (fun _ => ŷ₀) = fun ŷ => if ŷ₀ = ŷ then ∑ y, q y else 0 := by
    intro q
    funext ŷ
    simp only [predLaw]
    split_ifs with h
    · rw [Finset.sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_mul, hK, one_mul]
    · simp
  refine ⟨fun q q' hq => by rw [hμ, hμ, hq], fun p y₁ hy => ?_⟩
  exact det_eq_zero_of_row_eq_zero y₁ fun y => by simp [confusion, Ne.symm hy]

end Cslib.MachineLearning.LabelShift
