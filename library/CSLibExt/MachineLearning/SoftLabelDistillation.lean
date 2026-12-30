/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# With a fixed loss and an i.i.d. sample, true soft labels keep the risk unbiased with less variance

For a finite set of inputs with law $\mu$, a finite set of labels with true conditional law
$p(\cdot \mid x)$, $N \ge 1$ independent pairs $(X_k, Y_k)$ of law $\mu \otimes p$, and a loss
$f(x, y)$ fixed before the sample, such as the log-loss $-\log q(y \mid x)$ of a predictor $q > 0$
fixed before the sample, the hard-label empirical risk is $\frac1N \sum_k f(X_k, Y_k)$, and the
soft-label empirical risk with a teacher $t(\cdot \mid x)$ is
$\frac1N \sum_k \sum_y t(y \mid X_k) f(X_k, y)$. Both estimate the risk $R = \mathbb{E} f(X, Y)$.
With the true conditional law as teacher both empirical risks are unbiased and the soft one has
the smaller variance, smaller by $\frac1N \mathbb{E}_X[\mathrm{Var}_{p(\cdot \mid X)} f(X, \cdot)]$.
For the gradients in the logits of the log-loss of softmax predictions, the variances summed over
the coordinates differ by $\frac1N \mathbb{E}_X[1 - \sum_y p(y \mid X)^2]$.

For an imperfect teacher, let $b = \mathbb{E}_X \sum_y (t - p)(y \mid X) f(X, y)$, let $V_t$ be
the variance over $X$ of $\sum_y t(y \mid X) f(X, y)$ and $V_{\mathrm{hard}}$ the variance of
$f(X, Y)$. The mean squared errors about $R$ are $b^2 + V_t/N$ for the soft risk and
$V_{\mathrm{hard}}/N$ for the hard one. For $b \ne 0$ the soft risk has the smaller mean squared
error exactly when $N < (V_{\mathrm{hard}} - V_t)/b^2$, which can hold only when
$V_{\mathrm{hard}} > V_t$.

* `jointLaw`, `hardRisk`, `softRisk`: the law of a pair and both empirical risks.
* `logitGradient`: the coordinates of the gradient of the log-loss in the logits.
* `empirical_risks`: the means and the mean squared errors of both empirical risks, for every
  teacher.
* `true_teacher`: with the true conditional law as teacher, the same mean and the variance gap.
* `imperfect_teacher`: for $b \ne 0$, the sample sizes at which soft labels are better, and
  $|b| \le M \, \mathbb{E}_X \|t(\cdot \mid X) - p(\cdot \mid X)\|_1$ when $|f| \le M$.
* `soft_gradient`: the soft gradient is $q - p$, and the summed variance gap of the gradients.

## Conventions

Laws are real weight vectors, with expectation and variance as finite sums. The weights $\mu$ and
$p(\cdot \mid x)$ sum to $1$, and they are nonnegative where the sign of a variance is used. The
teacher $t$ can be any real weights: the formulas need no condition on it. The sample of size $N$
has the weight $\prod_k \mu(x_k) p(y_k \mid x_k)$.

## References

* A. K. Menon, A. S. Rawat, S. J. Reddi, S. Kim and S. Kumar, *A statistical perspective on
  distillation*, ICML 2021.
* G. Hinton, O. Vinyals and J. Dean, *Distilling the knowledge in a neural network*, NIPS 2014
  Deep Learning Workshop.
* C. R. Rao, *Information and the accuracy attainable in the estimation of statistical
  parameters*, Bull. Calcutta Math. Soc. 37 (1945), 81–91.
* D. Blackwell, *Conditional expectation and unbiased sequential estimation*, Ann. Math.
  Statist. 18 (1947), 105–110.
-/

@[expose] public section

namespace Cslib.MachineLearning.SoftLabelDistillation

open Finset MathlibExt.Probability.FiniteProbability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **The law of an input–label pair.** For a law $\mu$ on the inputs and conditional laws
$p(\cdot \mid x)$ on the labels, the weight $\mu(x) p(y \mid x)$ of the pair $(x, y)$.

Source: introduced here, as notation. -/
noncomputable def jointLaw (μ : X → ℝ) (p : X → Y → ℝ) (z : X × Y) : ℝ := μ z.1 * p z.1 z.2

/-- **Hard-label empirical risk.** For a loss $f$ and a sample $(x_k, y_k)_{k < N}$ of pairs, the
mean $\frac1N \sum_k f(x_k, y_k)$ of the losses at the observed labels.

Source: introduced here, as notation. -/
noncomputable def hardRisk (f : X → Y → ℝ) {N : ℕ} (ω : Fin N → X × Y) : ℝ :=
  sampleMean fun k => f (ω k).1 (ω k).2

/-- **Soft-label empirical risk.** For a teacher $t(\cdot \mid x)$, a loss $f$ and a sample of
pairs, the mean $\frac1N \sum_k \sum_y t(y \mid x_k) f(x_k, y)$, which uses the inputs only.

Source: G. Hinton, O. Vinyals and J. Dean, *Distilling the knowledge in a neural network*, NIPS
2014 Deep Learning Workshop, for training on the soft labels of a teacher; A. K. Menon,
A. S. Rawat, S. J. Reddi, S. Kim and S. Kumar, *A statistical perspective on distillation*, ICML
2021, for this risk. -/
noncomputable def softRisk (t f : X → Y → ℝ) {N : ℕ} (ω : Fin N → X × Y) : ℝ :=
  sampleMean fun k => ∑ y, t (ω k).1 y * f (ω k).1 y

-- The mean squared error of the sample mean of an i.i.d. sample about any target `c`.
private theorem mse_sampleMean {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∑ a, w a = 1)
    {N : ℕ} (hN : 0 < N) (g : α → ℝ) (c : ℝ) :
    expectation (fun ω : Fin N → α => ∏ k, w (ω k))
        (fun ω => (sampleMean (fun k => g (ω k)) - c) ^ 2) =
      (expectation w g - c) ^ 2 + variance w g / N := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hS : (fun ω : Fin N → α => (sampleMean (fun k => g (ω k)) - c) ^ 2) = fun ω =>
      ((N : ℝ) ^ 2)⁻¹ * ∑ k, ∑ l, g (ω k) * g (ω l) +
        (-2 * c) * sampleMean (fun k => g (ω k)) + c ^ 2 := by
    funext ω
    rw [sampleMean_eq_sum_div, ← Finset.sum_mul_sum, Fintype.card_fin]
    field_simp
    ring
  have hkl : ∀ k l : Fin N, expectation (fun ω : Fin N → α => ∏ j, w (ω j))
      (fun ω => g (ω k) * g (ω l)) =
      expectation w g * expectation w g + if k = l then variance w g else 0 := by
    intro k l
    by_cases h : k = l
    · subst h
      rw [expectation_pi_eval hw k fun a => g a * g a, variance_eq_sub hw]
      simp only [sq, ite_true]
      ring
    · rw [expectation_pi_eval_mul_eval hw h g g]
      simp [h]
  rw [hS, expectation_add, expectation_add, expectation_const_mul, expectation_sum,
    expectation_const_mul, expectation_sampleMean hw, expectation_const (sum_pi_prod_eq_one hw)]
  simp_rw [expectation_sum, hkl]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fintype.card_fin]
  field_simp
  ring

-- A function of the input alone has the same mean under the joint law as under `μ`.
private theorem expectation_jointLaw_fst {μ : X → ℝ} {p : X → Y → ℝ}
    (hp : ∀ x, ∑ y, p x y = 1) (G : X → ℝ) :
    expectation (jointLaw μ p) (fun z => G z.1) = expectation μ G := by
  simp only [expectation, jointLaw, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hp x, one_mul]

-- The mean of a function under the joint law, input by input.
private theorem expectation_jointLaw (μ : X → ℝ) (p : X → Y → ℝ) (f : X → Y → ℝ) :
    expectation (jointLaw μ p) (fun z => f z.1 z.2) = ∑ x, μ x * ∑ y, p x y * f x y := by
  simp only [expectation, jointLaw, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

-- The joint law has total mass `1`.
private theorem sum_jointLaw {μ : X → ℝ} {p : X → Y → ℝ} (hμ : ∑ x, μ x = 1)
    (hp : ∀ x, ∑ y, p x y = 1) : ∑ z, jointLaw μ p z = 1 := by
  simpa [expectation] using expectation_jointLaw_fst (μ := μ) hp (fun _ => (1 : ℝ)) |>.trans
    (by simp [expectation, hμ])

/-- **Means and mean squared errors of both empirical risks.** Let $\mu$ be weights on a finite
set of inputs summing to $1$, $p(\cdot \mid x)$ weights on a finite set of labels summing to $1$
for each $x$, $t$ and $f$ any real functions of $(x, y)$, and $N \ge 1$. Under the weight
$\prod_k \mu(x_k) p(y_k \mid x_k)$ of the samples of $N$ pairs, with
$R = \sum_x \mu(x) \sum_y p(y \mid x) f(x, y)$ and
$b = \sum_x \mu(x) \sum_y (t - p)(y \mid x) f(x, y)$: the hard risk has mean $R$, the soft risk
has mean $R + b$, and their mean squared errors about $R$ are $V_{\mathrm{hard}}/N$ and
$b^2 + V_t/N$, with $V_{\mathrm{hard}}$ the variance of $f$ under the law of a pair and $V_t$ the
variance under $\mu$ of $x \mapsto \sum_y t(y \mid x) f(x, y)$.

Source: A. K. Menon, A. S. Rawat, S. J. Reddi, S. Kim and S. Kumar, *A statistical perspective on
distillation*, ICML 2021, in substance; derived here: these exact formulas. -/
theorem empirical_risks {μ : X → ℝ} {p : X → Y → ℝ} (hμ : ∑ x, μ x = 1)
    (hp : ∀ x, ∑ y, p x y = 1) (t f : X → Y → ℝ) {N : ℕ} (hN : 0 < N) :
    expectation (fun ω : Fin N → X × Y => ∏ k, jointLaw μ p (ω k)) (hardRisk f) =
        ∑ x, μ x * ∑ y, p x y * f x y ∧
    expectation (fun ω : Fin N → X × Y => ∏ k, jointLaw μ p (ω k)) (softRisk t f) =
        ∑ x, μ x * ∑ y, p x y * f x y + ∑ x, μ x * ∑ y, (t x y - p x y) * f x y ∧
    expectation (fun ω : Fin N → X × Y => ∏ k, jointLaw μ p (ω k))
        (fun ω => (hardRisk f ω - ∑ x, μ x * ∑ y, p x y * f x y) ^ 2) =
      variance (jointLaw μ p) (fun z => f z.1 z.2) / N ∧
    expectation (fun ω : Fin N → X × Y => ∏ k, jointLaw μ p (ω k))
        (fun ω => (softRisk t f ω - ∑ x, μ x * ∑ y, p x y * f x y) ^ 2) =
      (∑ x, μ x * ∑ y, (t x y - p x y) * f x y) ^ 2 +
        variance μ (fun x => ∑ y, t x y * f x y) / N := by
  have hw := sum_jointLaw hμ hp
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set R := ∑ x, μ x * ∑ y, p x y * f x y
  set b := ∑ x, μ x * ∑ y, (t x y - p x y) * f x y
  have hR : expectation (jointLaw μ p) (fun z => f z.1 z.2) = R := expectation_jointLaw μ p f
  -- the soft per-example loss depends on the input alone
  have hT : expectation (jointLaw μ p) (fun z => ∑ y, t z.1 y * f z.1 y) = R + b := by
    rw [expectation_jointLaw_fst hp (fun x => ∑ y, t x y * f x y)]
    simp only [expectation, R, b, ← Finset.sum_add_distrib, ← mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun y _ => by ring
  have hVT : variance (jointLaw μ p) (fun z => ∑ y, t z.1 y * f z.1 y) =
      variance μ (fun x => ∑ y, t x y * f x y) := by
    simp only [variance]
    rw [expectation_jointLaw_fst hp (fun x => ∑ y, t x y * f x y),
      expectation_jointLaw_fst hp (fun x => (∑ y, t x y * f x y -
        expectation μ (fun x => ∑ y, t x y * f x y)) ^ 2)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (expectation_sampleMean hw (fun z => f z.1 z.2)).trans hR
  · exact (expectation_sampleMean hw (fun z => ∑ y, t z.1 y * f z.1 y)).trans hT
  · have h := mse_sampleMean hw hN (fun z => f z.1 z.2) R
    rw [hR, sub_self] at h
    simpa [hardRisk] using h
  · have h := mse_sampleMean hw hN (fun z => ∑ y, t z.1 y * f z.1 y) R
    rw [hT, hVT, add_sub_cancel_left] at h
    simpa [softRisk] using h

/-- **With the true conditional law as teacher, both empirical risks are unbiased and the soft one
has the smaller variance.** Let $\mu \ge 0$ be weights on a finite set of inputs summing to $1$,
$p(\cdot \mid x) \ge 0$ weights on a finite set of labels summing to $1$ for each $x$, $f$ a
real function of $(x, y)$ and $N \ge 1$. Under the weight of the samples of $N$ independent pairs,
the soft risk with teacher $p$ has the same mean as the hard risk, and the variance of the hard
risk exceeds that of the soft risk by

$$\frac1N \sum_x \mu(x) \, \mathrm{Var}_{p(\cdot \mid x)} f(x, \cdot) \ge 0.$$

Source: A. K. Menon, A. S. Rawat, S. J. Reddi, S. Kim and S. Kumar, *A statistical perspective on
distillation*, ICML 2021, in substance; the variance comparison also follows from the
Rao–Blackwell squared-error decomposition, conditioning on the inputs: C. R. Rao, *Information
and the accuracy attainable in the estimation of statistical parameters*, Bull. Calcutta Math.
Soc. 37 (1945), 81–91, and D. Blackwell, *Conditional expectation and unbiased sequential
estimation*, Ann. Math. Statist. 18 (1947), 105–110. -/
theorem true_teacher {μ : X → ℝ} {p : X → Y → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ : ∑ x, μ x = 1)
    (hp0 : ∀ x y, 0 ≤ p x y) (hp : ∀ x, ∑ y, p x y = 1) (f : X → Y → ℝ) {N : ℕ} (hN : 0 < N) :
    expectation (fun ω : Fin N → X × Y => ∏ k, jointLaw μ p (ω k)) (softRisk p f) =
        expectation (fun ω : Fin N → X × Y => ∏ k, jointLaw μ p (ω k)) (hardRisk f) ∧
    variance (fun ω : Fin N → X × Y => ∏ k, jointLaw μ p (ω k)) (hardRisk f) -
        variance (fun ω : Fin N → X × Y => ∏ k, jointLaw μ p (ω k)) (softRisk p f) =
      expectation μ (fun x => variance (p x) (f x)) / N ∧
    0 ≤ expectation μ (fun x => variance (p x) (f x)) := by
  obtain ⟨h1, h2, h3, h4⟩ := empirical_risks hμ hp p f hN
  have hb : ∑ x, μ x * ∑ y, (p x y - p x y) * f x y = 0 := by simp
  rw [hb, add_zero] at h2
  rw [hb] at h4
  have hw := sum_jointLaw hμ hp
  -- the variance gap is the mean conditional variance
  have hgap : variance (jointLaw μ p) (fun z => f z.1 z.2) -
      variance μ (fun x => ∑ y, p x y * f x y) = expectation μ (fun x => variance (p x) (f x)) := by
    rw [variance_eq_sub hw, variance_eq_sub hμ, expectation_jointLaw μ p (fun x y => f x y ^ 2),
      expectation_jointLaw μ p f]
    have hm : expectation μ (fun x => ∑ y, p x y * f x y) = ∑ x, μ x * ∑ y, p x y * f x y := rfl
    rw [hm]
    simp only [expectation, variance_eq_sub (hp _), mul_sub, Finset.sum_sub_distrib]
    ring
  have hv1 : variance (fun ω : Fin N → X × Y => ∏ k, jointLaw μ p (ω k)) (hardRisk f) =
      variance (jointLaw μ p) (fun z => f z.1 z.2) / N := by
    rw [← h3]; unfold variance; rw [h1]
  have hv2 : variance (fun ω : Fin N → X × Y => ∏ k, jointLaw μ p (ω k)) (softRisk p f) =
      variance μ (fun x => ∑ y, p x y * f x y) / N := by
    rw [← zero_add (_ / _), ← zero_pow two_ne_zero, ← h4]; unfold variance; rw [h2]
  refine ⟨h2.trans h1.symm, ?_, ?_⟩
  · rw [hv1, hv2, ← hgap, sub_div]
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hμ0 x) (variance_nonneg (hp0 x) _)

/-- **For an imperfect teacher, soft labels have the smaller mean squared error exactly below a
sample size.** With the hypotheses and notation of the means and mean squared errors above,
and $b \ne 0$: the soft risk has the smaller mean squared error about $R$ exactly when

$$N < \frac{V_{\mathrm{hard}} - V_t}{b^2},$$

so for some $N \ge 1$ only when $V_{\mathrm{hard}} > V_t$. Moreover, if $|f| \le M$ and
$\mu \ge 0$, then $|b| \le M \sum_x \mu(x) \sum_y |t(y \mid x) - p(y \mid x)|$.

Source: A. K. Menon, A. S. Rawat, S. J. Reddi, S. Kim and S. Kumar, *A statistical perspective on
distillation*, ICML 2021, in substance, for the trade-off between the bias of the teacher and the
variance; derived here: the exact crossing sample size. -/
theorem imperfect_teacher {μ : X → ℝ} {p : X → Y → ℝ} (hμ : ∑ x, μ x = 1)
    (hp : ∀ x, ∑ y, p x y = 1) (t f : X → Y → ℝ) {N : ℕ} (hN : 0 < N)
    (hb : ∑ x, μ x * ∑ y, (t x y - p x y) * f x y ≠ 0) :
    (expectation (fun ω : Fin N → X × Y => ∏ k, jointLaw μ p (ω k))
          (fun ω => (softRisk t f ω - ∑ x, μ x * ∑ y, p x y * f x y) ^ 2) <
        expectation (fun ω : Fin N → X × Y => ∏ k, jointLaw μ p (ω k))
          (fun ω => (hardRisk f ω - ∑ x, μ x * ∑ y, p x y * f x y) ^ 2) ↔
      (N : ℝ) < (variance (jointLaw μ p) (fun z => f z.1 z.2) -
        variance μ (fun x => ∑ y, t x y * f x y)) /
          (∑ x, μ x * ∑ y, (t x y - p x y) * f x y) ^ 2) ∧
    ∀ M, (∀ x y, |f x y| ≤ M) → (∀ x, 0 ≤ μ x) →
      |∑ x, μ x * ∑ y, (t x y - p x y) * f x y| ≤
        M * ∑ x, μ x * ∑ y, |t x y - p x y| := by
  obtain ⟨-, -, h3, h4⟩ := empirical_risks hμ hp t f hN
  refine ⟨?_, fun M hM hμ0 => ?_⟩
  · rw [h3, h4]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hb2 : 0 < (∑ x, μ x * ∑ y, (t x y - p x y) * f x y) ^ 2 := by positivity
    rw [lt_div_iff₀ hb2, ← sub_pos, ← sub_pos (b := (N : ℝ) * _)]
    constructor <;> intro h
    · have : 0 < ((variance (jointLaw μ p) fun z => f z.1 z.2) / N -
          ((∑ x, μ x * ∑ y, (t x y - p x y) * f x y) ^ 2 +
            variance μ (fun x => ∑ y, t x y * f x y) / N)) * N := mul_pos h hN0
      have e : ((variance (jointLaw μ p) fun z => f z.1 z.2) / N -
          ((∑ x, μ x * ∑ y, (t x y - p x y) * f x y) ^ 2 +
            variance μ (fun x => ∑ y, t x y * f x y) / N)) * N =
          variance (jointLaw μ p) (fun z => f z.1 z.2) -
            variance μ (fun x => ∑ y, t x y * f x y) -
              N * (∑ x, μ x * ∑ y, (t x y - p x y) * f x y) ^ 2 := by
        field_simp
        ring
      linarith
    · have e : (variance (jointLaw μ p) fun z => f z.1 z.2) / N -
          ((∑ x, μ x * ∑ y, (t x y - p x y) * f x y) ^ 2 +
            variance μ (fun x => ∑ y, t x y * f x y) / N) =
          (variance (jointLaw μ p) (fun z => f z.1 z.2) -
            variance μ (fun x => ∑ y, t x y * f x y) -
              N * (∑ x, μ x * ∑ y, (t x y - p x y) * f x y) ^ 2) / N := by
        field_simp
        ring
      rw [e]
      exact div_pos h hN0
  · calc |∑ x, μ x * ∑ y, (t x y - p x y) * f x y|
        ≤ ∑ x, |μ x * ∑ y, (t x y - p x y) * f x y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, μ x * (M * ∑ y, |t x y - p x y|) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (hμ0 x)]
          refine mul_le_mul_of_nonneg_left ?_ (hμ0 x)
          calc |∑ y, (t x y - p x y) * f x y| ≤ ∑ y, |(t x y - p x y) * f x y| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ y, M * |t x y - p x y| := Finset.sum_le_sum fun y _ => by
                rw [abs_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right (hM x y) (abs_nonneg _)
            _ = M * ∑ y, |t x y - p x y| := by rw [Finset.mul_sum]
      _ = M * ∑ x, μ x * ∑ y, |t x y - p x y| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring

/-- **Coordinates of the gradient in the logits.** For predicted laws $q(\cdot \mid x)$, the
coordinate $(x_0, l)$ at a pair $(x, y)$: $q(l \mid x_0) - 1\{y = l\}$ if $x = x_0$, and $0$
otherwise. For $q(\cdot \mid x_0)$ the softmax of logits $z(x_0)$, this is the derivative of the
log-loss $-\log q(y \mid x_0)$ in the logit $z(x_0)_l$.

Source: introduced here, as notation. -/
noncomputable def logitGradient [DecidableEq X] [DecidableEq Y] (q : X → Y → ℝ) (x₀ : X) (l : Y)
    (x : X) (y : Y) : ℝ :=
  if x = x₀ then q x₀ l - if y = l then 1 else 0 else 0

-- The variance of `c - 1{y = l}` under a law `r` is `r l - r l ^ 2`.
private theorem variance_sub_indicator [DecidableEq Y] {r : Y → ℝ} (hr : ∑ y, r y = 1)
    (c : ℝ) (l : Y) : variance r (fun y => c - if y = l then 1 else 0) = r l - r l ^ 2 := by
  rw [variance_eq_sub hr]
  have h1 : expectation r (fun y => c - if y = l then 1 else 0) = c - r l := by
    simp [expectation, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hr]
  have h2 : expectation r (fun y => (c - if y = l then 1 else 0) ^ 2) =
      c ^ 2 - 2 * c * r l + r l := by
    have : ∀ y, r y * (c - if y = l then 1 else 0) ^ 2 =
        r y * c ^ 2 - 2 * c * (if y = l then r y else 0) + (if y = l then r y else 0) := by
      intro y; split_ifs <;> ring
    simp only [expectation, this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hr, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [h1, h2]
  ring

/-- **The soft gradient is the conditional mean of the hard one, with a smaller summed variance.**
Let $\mu \ge 0$ be weights on a finite set of inputs summing to $1$, $p(\cdot \mid x) \ge 0$
weights on a finite set of labels summing to $1$ for each $x$, $q$ any real function of $(x, y)$
and $N \ge 1$. With the true conditional law as teacher, the soft gradient coordinate is
$q(l \mid x_0) - p(l \mid x_0)$ at the inputs $x = x_0$ and $0$ elsewhere, and the variances of
the coordinates of the hard empirical gradient exceed those of the soft one, summed over all
coordinates, by

$$\frac1N \sum_x \mu(x) \Bigl(1 - \sum_y p(y \mid x)^2\Bigr).$$

Source: derived here. -/
theorem soft_gradient [DecidableEq X] [DecidableEq Y] {μ : X → ℝ} {p : X → Y → ℝ}
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ : ∑ x, μ x = 1) (hp0 : ∀ x y, 0 ≤ p x y)
    (hp : ∀ x, ∑ y, p x y = 1) (q : X → Y → ℝ) {N : ℕ} (hN : 0 < N) :
    (∀ x₀ l x, ∑ y, p x y * logitGradient q x₀ l x y =
        if x = x₀ then q x₀ l - p x₀ l else 0) ∧
    ∑ x₀, ∑ l, (variance (fun ω : Fin N → X × Y => ∏ k, jointLaw μ p (ω k))
          (hardRisk (logitGradient q x₀ l)) -
        variance (fun ω : Fin N → X × Y => ∏ k, jointLaw μ p (ω k))
          (softRisk p (logitGradient q x₀ l))) =
      expectation μ (fun x => 1 - ∑ y, p x y ^ 2) / N := by
  refine ⟨fun x₀ l x => ?_, ?_⟩
  · unfold logitGradient
    split_ifs with h
    · subst h
      simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp]
    · simp
  -- the conditional variance of each coordinate
  have hv : ∀ x₀ l x, variance (p x) (logitGradient q x₀ l x) =
      if x = x₀ then p x₀ l - p x₀ l ^ 2 else 0 := by
    intro x₀ l x
    unfold logitGradient
    split_ifs with h
    · subst h
      exact variance_sub_indicator (hp x) _ _
    · simp [variance, expectation]
  simp_rw [fun x₀ l => (true_teacher hμ0 hμ hp0 hp (logitGradient q x₀ l) hN).2.1, hv]
  simp only [expectation, ← Finset.sum_div, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp x]

end Cslib.MachineLearning.SoftLabelDistillation
