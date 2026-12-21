/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Cross-fitted semi-supervised estimator of a mean

In semi-supervised inference of a mean, $n$ labeled observations $(X_i, Y_i)$ come with $m$
further covariate vectors whose outcomes are missing, and the target is the mean $\theta = E(Y)$ of
the outcome. The cross-fitted estimator of Zhang and Bradic splits the labeled and the unlabeled
observations into $K$ folds. For each fold, it adds the average residual of the fold's labeled
outcomes to a linear prediction at the fold's covariate mean, with coefficients estimated from the
labeled observations outside the fold, and it averages the $K$ fold estimates.

## Main definitions

- `crossFittedMean`: the cross-fitted semi-supervised estimator $\hat\theta$.

## Main results

- `foldEstimate_eq`: each fold estimate is the fold's mean outcome plus a correction,
  $\hat\theta^{(k)} = \bar Y_{I_k} + (\hat\mu^{(k)} - \bar{\tilde X}_{I_k})^\top \hat\beta^{(-k)}$.
- `sub_foldEstimate_eq`: for every $\theta$ and $\beta^*$, the error $\theta - \hat\theta^{(k)}$
  splits as $t_1 + t_2 + t_3$.
- `integral_crossFittedMean`: on a probability space, the estimator is exactly unbiased when
  $K \ge 1$, every labeled fold is nonempty, the covariates have a common mean, the labeled
  outcomes have mean $\theta$, the covariates, outcomes and coefficients are integrable, and each
  fold's coefficients are independent of each of the fold's covariate vectors.
- `integral_eq_augment_dotProduct`: on a probability space, if $\beta^*$ minimizes
  $E(Y - \tilde X^\top\beta)^2$ for square-integrable $X$ and $Y$, then
  $E(Y) = E(\tilde X)^\top\beta^*$.

## Notes

The undocumented helpers `augment`, `foldCovariateMean` and `foldEstimate` are the augmented
covariate $\tilde X = (1, X^\top)^\top$, the fold's covariate mean $\hat\mu^{(k)}$ and the fold
estimate $\hat\theta^{(k)}$ that `crossFittedMean` averages. `integral_crossFittedMean` takes its
probability measure as `_hP`: it is the source's setting, under which $E$ is an expectation, and
the computation uses only the other hypotheses. Not stated here: the source's
asymptotic results (root-$n$ consistency, asymptotic normality with variance
$\sigma_\varepsilon^2 + \tau b^2$, and the confidence interval) and the conditions they use.

## References

- Y. Zhang and J. Bradic, "High-dimensional semi-supervised learning: in search of optimal
  inference of the mean", arXiv:1902.00772v2 (2026): Section 2.1, the linear contrast
  $\theta = \tilde\mu^\top\beta^*$, the terms $t_1$, $t_2$ and $t_3$, Eq. (1) and the aggregated
  estimator after it.
- Y. Zhang and J. Bradic, "High-dimensional semi-supervised learning: in search of optimal
  inference of the mean", Biometrika 109(2) (2022), 387–403, doi:10.1093/biomet/asab042
  (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.SemiSupervisedMean

open Matrix Finset MeasureTheory ProbabilityTheory

variable {n m q K : ℕ}

-- The augmented covariate `X̃ = (1, Xᵀ)ᵀ` of a covariate `X ∈ ℝ^q`.
@[nolint docBlame]
def augment (x : Fin q → ℝ) : Fin (q + 1) → ℝ := vecCons 1 x

-- The covariate mean `μ̂` over a labeled fold `I` and an unlabeled fold `I'`: the average of the
-- augmented covariates over both, `0` when both are empty.
@[nolint docBlame]
noncomputable def foldCovariateMean (XL : Fin n → Fin q → ℝ) (XU : Fin m → Fin q → ℝ)
    (I : Finset (Fin n)) (I' : Finset (Fin m)) : Fin (q + 1) → ℝ :=
  ((I.card + I'.card : ℕ) : ℝ)⁻¹ • (∑ i ∈ I, augment (XL i) + ∑ j ∈ I', augment (XU j))

-- The fold estimate `θ̂⁽ᵏ⁾ = μ̂ᵀ b + |I|⁻¹ ∑_{i ∈ I} (Y i - X̃ᵢᵀ b)` for a labeled fold `I`, an
-- unlabeled fold `I'` and coefficients `b`.
@[nolint docBlame]
noncomputable def foldEstimate (XL : Fin n → Fin q → ℝ) (Y : Fin n → ℝ)
    (XU : Fin m → Fin q → ℝ) (I : Finset (Fin n)) (I' : Finset (Fin m))
    (b : Fin (q + 1) → ℝ) : ℝ :=
  foldCovariateMean XL XU I I' ⬝ᵥ b + (∑ i ∈ I, (Y i - augment (XL i) ⬝ᵥ b)) / I.card

/-- **Cross-fitted semi-supervised estimator of a mean.** Let $p \ge 1$. Let
$X_1, \dots, X_n \in \mathbb R^{p-1}$ and $Y_1, \dots, Y_n \in \mathbb R$ be the covariates and the
outcomes of $n$ labeled observations, and $X_{n+1}, \dots, X_{n+m} \in \mathbb R^{p-1}$ the
covariates of $m$ unlabeled observations, and write
$\tilde X_i = (1, X_i^\top)^\top \in \mathbb R^p$. Let $K \in \mathbb N$, let $I_1, \dots, I_K$ be
sets of labeled indices in $\{1, \dots, n\}$ and $I'_1, \dots, I'_K$ sets of unlabeled indices in
$\{n + 1, \dots, n + m\}$, let $J_k = I_k \cup I'_k$, and for each $k$ let
$\hat\beta^{(-k)} \in \mathbb R^p$ be any vector. The fold estimates and the cross-fitted
semi-supervised estimator are

$$\hat\theta^{(k)} = \hat\mu^{(k)\top}\hat\beta^{(-k)}
  + \frac{1}{|I_k|}\sum_{i \in I_k}\big(Y_i - \tilde X_i^\top\hat\beta^{(-k)}\big), \qquad
  \hat\mu^{(k)} = \frac{1}{|J_k|}\sum_{i \in J_k}\tilde X_i, \qquad
  \hat\theta = \frac1K\sum_{k=1}^{K}\hat\theta^{(k)},$$

where an average over an empty set, and $\hat\theta$ when $K = 0$, are read as $0$.

Source: Y. Zhang and J. Bradic, "High-dimensional semi-supervised learning: in search of optimal
inference of the mean", arXiv:1902.00772v2 (2026), Section 2.1, Eq. (1) and the aggregated
estimator after it, which are stated there for folds $I_k$ of size $N$ that split the labeled
observations, folds $I'_k$ that split the unlabeled ones, $|J_k| = M$, and estimates
$\hat\beta^{(-k)}$ of the best linear coefficients computed from the labeled observations outside
$I_k$; the folds and coefficients here are arbitrary, and the conventions for empty sets and for
$K = 0$ are made explicit here. -/
noncomputable def crossFittedMean (XL : Fin n → Fin q → ℝ) (Y : Fin n → ℝ)
    (XU : Fin m → Fin q → ℝ) (I : Fin K → Finset (Fin n)) (I' : Fin K → Finset (Fin m))
    (β : Fin K → Fin (q + 1) → ℝ) : ℝ :=
  (∑ k, foldEstimate XL Y XU (I k) (I' k) (β k)) / K

/-- **The fold estimate as a corrected mean outcome.** Let $p \ge 1$, let
$X_1, \dots, X_n \in \mathbb R^{p-1}$ and $Y_1, \dots, Y_n \in \mathbb R$ be the covariates and the
outcomes of $n$ labeled observations and $X_{n+1}, \dots, X_{n+m} \in \mathbb R^{p-1}$ the
covariates of $m$ unlabeled observations, and write
$\tilde X_i = (1, X_i^\top)^\top \in \mathbb R^p$. For a fold $k$ with a set $I$ of labeled indices
in $\{1, \dots, n\}$, a set $I'$ of unlabeled indices in $\{n + 1, \dots, n + m\}$ and a vector
$b \in \mathbb R^p$ of coefficients, let

$$\hat\mu = \frac{1}{|I \cup I'|}\sum_{i \in I \cup I'}\tilde X_i, \qquad
  \hat\theta^{(k)} = \hat\mu^\top b + \frac{1}{|I|}\sum_{i \in I}\big(Y_i - \tilde X_i^\top b\big),
  \qquad \bar Y_I = \frac{1}{|I|}\sum_{i \in I} Y_i, \qquad
  \bar{\tilde X}_I = \frac{1}{|I|}\sum_{i \in I}\tilde X_i,$$

where an average over an empty set is read as $0$; $\hat\theta^{(k)}$ is the fold estimate of the
cross-fitted semi-supervised estimator. Then

$$\hat\theta^{(k)} = \bar Y_I + (\hat\mu - \bar{\tilde X}_I)^\top b.$$

Source: Y. Zhang and J. Bradic, "High-dimensional semi-supervised learning: in search of optimal
inference of the mean", arXiv:1902.00772v2 (2026), Section 2.1 (Eq. (1), stated there for the
folds of the cross-fitted estimator, and the estimator for a known covariate mean, written there as
the mean outcome plus a correction along the coefficient estimate); the form for every fold and
every $b$, with the fold's covariate mean in place of the known one, is derived here. -/
theorem foldEstimate_eq (XL : Fin n → Fin q → ℝ) (Y : Fin n → ℝ) (XU : Fin m → Fin q → ℝ)
    (I : Finset (Fin n)) (I' : Finset (Fin m)) (b : Fin (q + 1) → ℝ) :
    foldEstimate XL Y XU I I' b = (∑ i ∈ I, Y i) / I.card +
      (foldCovariateMean XL XU I I' - (I.card : ℝ)⁻¹ • ∑ i ∈ I, augment (XL i)) ⬝ᵥ b := by
  rw [foldEstimate, sub_dotProduct, smul_dotProduct, sum_dotProduct, Finset.sum_sub_distrib,
    smul_eq_mul]
  ring

/-- **The error of a fold estimate in three terms.** Let $p \ge 1$, let
$X_1, \dots, X_n \in \mathbb R^{p-1}$ and $Y_1, \dots, Y_n \in \mathbb R$ be the covariates and the
outcomes of $n$ labeled observations and $X_{n+1}, \dots, X_{n+m} \in \mathbb R^{p-1}$ the
covariates of $m$ unlabeled observations, and write
$\tilde X_i = (1, X_i^\top)^\top \in \mathbb R^p$. For a fold $k$ with a set $I$ of labeled indices
in $\{1, \dots, n\}$, a set $I'$ of unlabeled indices in $\{n + 1, \dots, n + m\}$ and a vector
$b \in \mathbb R^p$ of coefficients, let

$$\hat\mu = \frac{1}{|I \cup I'|}\sum_{i \in I \cup I'}\tilde X_i, \qquad
  \hat\theta^{(k)} = \hat\mu^\top b + \frac{1}{|I|}\sum_{i \in I}\big(Y_i - \tilde X_i^\top b\big),
  \qquad \bar Y_I = \frac{1}{|I|}\sum_{i \in I} Y_i, \qquad
  \bar{\tilde X}_I = \frac{1}{|I|}\sum_{i \in I}\tilde X_i,$$

where an average over an empty set is read as $0$; $\hat\theta^{(k)}$ is the fold estimate of the
cross-fitted semi-supervised estimator. Then for all
$\theta \in \mathbb R$ and $\beta^* \in \mathbb R^p$,

$$\theta - \hat\theta^{(k)} = t_1 + t_2 + t_3, \qquad t_1 = \theta - \bar Y_I, \quad
  t_2 = (\bar{\tilde X}_I - \hat\mu)^\top(b - \beta^*), \quad
  t_3 = (\bar{\tilde X}_I - \hat\mu)^\top\beta^*.$$

Source: Y. Zhang and J. Bradic, "High-dimensional semi-supervised learning: in search of optimal
inference of the mean", arXiv:1902.00772v2 (2026), Section 2.1 (the terms $t_1$, $t_2$ and $t_3$
for the estimator without cross-fitting), which are stated there for the full labeled and
unlabeled samples, the mean $\theta = E(Y)$ and the best linear coefficients $\beta^*$; the identity
for every fold, every $\theta$ and every $\beta^*$ is derived here. -/
theorem sub_foldEstimate_eq (XL : Fin n → Fin q → ℝ) (Y : Fin n → ℝ) (XU : Fin m → Fin q → ℝ)
    (I : Finset (Fin n)) (I' : Finset (Fin m)) (θ : ℝ) (βs b : Fin (q + 1) → ℝ) :
    θ - foldEstimate XL Y XU I I' b =
      (θ - (∑ i ∈ I, Y i) / I.card) +
        ((I.card : ℝ)⁻¹ • ∑ i ∈ I, augment (XL i) - foldCovariateMean XL XU I I') ⬝ᵥ (b - βs) +
        ((I.card : ℝ)⁻¹ • ∑ i ∈ I, augment (XL i) - foldCovariateMean XL XU I I') ⬝ᵥ βs := by
  rw [foldEstimate_eq]
  simp only [sub_dotProduct, dotProduct_sub]
  ring

private theorem augment_dotProduct (x : Fin q → ℝ) (b : Fin (q + 1) → ℝ) :
    augment x ⬝ᵥ b = b 0 + ∑ c, x c * b c.succ := by
  rw [augment, cons_dotProduct]
  simp [vecHead, vecTail, dotProduct]

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem integral_augment_dotProduct {Z : Ω → Fin q → ℝ} {B : Ω → Fin (q + 1) → ℝ}
    {μX : Fin q → ℝ} (hZ : ∀ c, Integrable (fun ω => Z ω c) P)
    (hμ : ∀ c, ∫ ω, Z ω c ∂P = μX c) (hB : ∀ c, Integrable (fun ω => B ω c) P)
    (hind : IndepFun Z B P) :
    Integrable (fun ω => augment (Z ω) ⬝ᵥ B ω) P ∧
      ∫ ω, augment (Z ω) ⬝ᵥ B ω ∂P = (∫ ω, B ω 0 ∂P) + ∑ c, μX c * ∫ ω, B ω c.succ ∂P := by
  have hind' : ∀ c, IndepFun (fun ω => Z ω c) (fun ω => B ω c.succ) P := fun c =>
    hind.comp (measurable_pi_apply c) (measurable_pi_apply c.succ)
  have hprod : ∀ c, Integrable (fun ω => Z ω c * B ω c.succ) P := fun c =>
    (hind' c).integrable_mul (hZ c) (hB c.succ)
  have hsum : Integrable (fun ω => ∑ c, Z ω c * B ω c.succ) P :=
    integrable_finsetSum _ fun c _ => hprod c
  simp_rw [augment_dotProduct]
  refine ⟨(hB 0).add hsum, ?_⟩
  rw [integral_add (hB 0) hsum, integral_finsetSum _ fun c _ => hprod c]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [(hind' c).integral_fun_mul_eq_mul_integral (hZ c).aestronglyMeasurable
    (hB c.succ).aestronglyMeasurable, hμ c]

private theorem integral_foldEstimate {XL : Fin n → Ω → Fin q → ℝ} {Y : Fin n → Ω → ℝ}
    {XU : Fin m → Ω → Fin q → ℝ} {B : Ω → Fin (q + 1) → ℝ} {I : Finset (Fin n)}
    {I' : Finset (Fin m)} {θ : ℝ} {μX : Fin q → ℝ} (hI : I.Nonempty)
    (hY : ∀ i, Integrable (Y i) P) (hYθ : ∀ i, ∫ ω, Y i ω ∂P = θ)
    (hXL : ∀ i c, Integrable (fun ω => XL i ω c) P)
    (hXU : ∀ j c, Integrable (fun ω => XU j ω c) P)
    (hμL : ∀ i c, ∫ ω, XL i ω c ∂P = μX c) (hμU : ∀ j c, ∫ ω, XU j ω c ∂P = μX c)
    (hB : ∀ c, Integrable (fun ω => B ω c) P) (hindL : ∀ i ∈ I, IndepFun (XL i) B P)
    (hindU : ∀ j ∈ I', IndepFun (XU j) B P) :
    Integrable (fun ω => foldEstimate (fun i => XL i ω) (fun i => Y i ω) (fun j => XU j ω) I I'
      (B ω)) P ∧
      ∫ ω, foldEstimate (fun i => XL i ω) (fun i => Y i ω) (fun j => XU j ω) I I' (B ω) ∂P = θ := by
  set A := (∫ ω, B ω 0 ∂P) + ∑ c, μX c * ∫ ω, B ω c.succ ∂P with hA
  have hL : ∀ i ∈ I, Integrable (fun ω => augment (XL i ω) ⬝ᵥ B ω) P ∧
      ∫ ω, augment (XL i ω) ⬝ᵥ B ω ∂P = A := fun i hi =>
    integral_augment_dotProduct (hXL i) (hμL i) hB (hindL i hi)
  have hU : ∀ j ∈ I', Integrable (fun ω => augment (XU j ω) ⬝ᵥ B ω) P ∧
      ∫ ω, augment (XU j ω) ⬝ᵥ B ω ∂P = A := fun j hj =>
    integral_augment_dotProduct (hXU j) (hμU j) hB (hindU j hj)
  have hfold : ∀ ω, foldEstimate (fun i => XL i ω) (fun i => Y i ω) (fun j => XU j ω) I I' (B ω) =
      ((I.card + I'.card : ℕ) : ℝ)⁻¹ * (∑ i ∈ I, augment (XL i ω) ⬝ᵥ B ω +
        ∑ j ∈ I', augment (XU j ω) ⬝ᵥ B ω) +
        (∑ i ∈ I, (Y i ω - augment (XL i ω) ⬝ᵥ B ω)) / I.card := by
    intro ω
    rw [foldEstimate, foldCovariateMean, smul_dotProduct, add_dotProduct, sum_dotProduct,
      sum_dotProduct, smul_eq_mul]
  simp_rw [hfold]
  have hsL : Integrable (fun ω => ∑ i ∈ I, augment (XL i ω) ⬝ᵥ B ω) P :=
    integrable_finsetSum _ fun i hi => (hL i hi).1
  have hsU : Integrable (fun ω => ∑ j ∈ I', augment (XU j ω) ⬝ᵥ B ω) P :=
    integrable_finsetSum _ fun j hj => (hU j hj).1
  have hR : ∀ i ∈ I, Integrable (fun ω => Y i ω - augment (XL i ω) ⬝ᵥ B ω) P :=
    fun i hi => (hY i).sub (hL i hi).1
  have hsR : Integrable (fun ω => ∑ i ∈ I, (Y i ω - augment (XL i ω) ⬝ᵥ B ω)) P :=
    integrable_finsetSum _ hR
  have h1 : Integrable (fun ω => ((I.card + I'.card : ℕ) : ℝ)⁻¹ *
      (∑ i ∈ I, augment (XL i ω) ⬝ᵥ B ω + ∑ j ∈ I', augment (XU j ω) ⬝ᵥ B ω)) P :=
    (hsL.add hsU).const_mul _
  have h2 : Integrable (fun ω => (∑ i ∈ I, (Y i ω - augment (XL i ω) ⬝ᵥ B ω)) / I.card) P :=
    hsR.div_const _
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_const_mul, integral_div, integral_add hsL hsU,
    integral_finsetSum _ fun i hi => (hL i hi).1,
    integral_finsetSum _ fun j hj => (hU j hj).1,
    integral_finsetSum _ hR]
  have hRi : ∀ i ∈ I, ∫ ω, (Y i ω - augment (XL i ω) ⬝ᵥ B ω) ∂P = θ - A := fun i hi => by
    rw [integral_sub (hY i) (hL i hi).1, hYθ i, (hL i hi).2]
  rw [Finset.sum_congr rfl fun i hi => (hL i hi).2, Finset.sum_congr rfl fun j hj => (hU j hj).2,
    Finset.sum_congr rfl hRi]
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_add]
  have hc : (I.card : ℝ) ≠ 0 := by exact_mod_cast hI.card_pos.ne'
  have hc' : (I.card : ℝ) + I'.card ≠ 0 := by positivity
  field_simp
  ring

/-- **Exact unbiasedness of the cross-fitted semi-supervised estimator.** Let $(\Omega, P)$ be a
probability space, with $E$ the expectation under $P$, let $p \ge 1$ and $K \ge 1$, let
$X_1, \dots, X_{n+m} : \Omega \to \mathbb R^{p-1}$, $Y_1, \dots, Y_n : \Omega \to \mathbb R$ and
$\hat\beta^{(-1)}, \dots, \hat\beta^{(-K)} : \Omega \to \mathbb R^p$ be random variables, the
covariates and outcomes of $n$ labeled observations, the covariates of $m$ unlabeled observations
and the coefficients of $K$ folds, and write $\tilde X_i = (1, X_i^\top)^\top$. Let
$I_1, \dots, I_K$ be nonempty sets of labeled indices in $\{1, \dots, n\}$ and $I'_1, \dots, I'_K$
sets of unlabeled indices in $\{n + 1, \dots, n + m\}$, let $J_k = I_k \cup I'_k$, and let

$$\hat\theta = \frac1K\sum_{k=1}^{K}\hat\theta^{(k)}, \qquad
  \hat\theta^{(k)} = \hat\mu^{(k)\top}\hat\beta^{(-k)}
  + \frac{1}{|I_k|}\sum_{i \in I_k}\big(Y_i - \tilde X_i^\top\hat\beta^{(-k)}\big), \qquad
  \hat\mu^{(k)} = \frac{1}{|J_k|}\sum_{i \in J_k}\tilde X_i,$$

the cross-fitted semi-supervised estimator, at each outcome $\omega \in \Omega$. Suppose that the
$Y_i$ and the coordinates of every $X_i$ and every $\hat\beta^{(-k)}$ are integrable, that for some
$\mu \in \mathbb R^{p-1}$ and $\theta \in \mathbb R$, $E(X_i) = \mu$ for every $i$ and
$E(Y_i) = \theta$ for every labeled $i$, and that $\hat\beta^{(-k)}$ is independent of $X_i$ for
every $k$ and every $i \in J_k$. Then $E(\hat\theta) = \theta$.

Source: Y. Zhang and J. Bradic, "High-dimensional semi-supervised learning: in search of optimal
inference of the mean", arXiv:1902.00772v2 (2026), Section 2.1 (after Eq. (1), the estimator is
unbiased for $\theta$ in finite samples), which is stated there for independent and identically
distributed observations and estimates $\hat\beta^{(-k)}$ computed from the labeled observations
outside $I_k$; the conditions (a common covariate mean, outcomes of mean $\theta$, integrability,
nonempty folds and the independence of $\hat\beta^{(-k)}$ from each covariate vector of its fold)
are made explicit here. The probability space is the source's setting; the computation uses only
the conditions listed. -/
theorem integral_crossFittedMean [_hP : IsProbabilityMeasure P] {XL : Fin n → Ω → Fin q → ℝ}
    {Y : Fin n → Ω → ℝ}
    {XU : Fin m → Ω → Fin q → ℝ} {β : Fin K → Ω → Fin (q + 1) → ℝ}
    {I : Fin K → Finset (Fin n)} {I' : Fin K → Finset (Fin m)} {θ : ℝ} {μX : Fin q → ℝ}
    (hK : 0 < K) (hI : ∀ k, (I k).Nonempty)
    (hY : ∀ i, Integrable (Y i) P) (hYθ : ∀ i, ∫ ω, Y i ω ∂P = θ)
    (hXL : ∀ i c, Integrable (fun ω => XL i ω c) P)
    (hXU : ∀ j c, Integrable (fun ω => XU j ω c) P)
    (hμL : ∀ i c, ∫ ω, XL i ω c ∂P = μX c) (hμU : ∀ j c, ∫ ω, XU j ω c ∂P = μX c)
    (hβ : ∀ k c, Integrable (fun ω => β k ω c) P)
    (hindL : ∀ k, ∀ i ∈ I k, IndepFun (XL i) (β k) P)
    (hindU : ∀ k, ∀ j ∈ I' k, IndepFun (XU j) (β k) P) :
    ∫ ω, crossFittedMean (fun i => XL i ω) (fun i => Y i ω) (fun j => XU j ω) I I'
      (fun k => β k ω) ∂P = θ := by
  have hk : ∀ k, _ := fun k => integral_foldEstimate (B := β k) (hI k) hY hYθ hXL hXU hμL hμU
    (hβ k) (hindL k) (hindU k)
  simp only [crossFittedMean]
  rw [integral_div, integral_finsetSum _ fun k _ => (hk k).1,
    Finset.sum_congr rfl fun k _ => (hk k).2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  field_simp

/-- **The mean outcome through the best linear coefficients.** Let $(\Omega, P)$ be a probability
space, let $X : \Omega \to \mathbb R^{p-1}$ and $Y : \Omega \to \mathbb R$ be square-integrable
(every coordinate of $X$), write $\tilde X = (1, X^\top)^\top$, and let $\beta^* \in \mathbb R^p$
minimize $E(Y - \tilde X^\top\beta)^2$ over $\beta \in \mathbb R^p$. Then
$E(Y) = E(\tilde X)^\top\beta^*$.

Source: Y. Zhang and J. Bradic, "High-dimensional semi-supervised learning: in search of optimal
inference of the mean", arXiv:1902.00772v2 (2026), Section 2.1 (the population slope
$\beta^* = \arg\min_\beta E(Y - \beta_1 - X^\top\beta_{-1})^2$ and the linear contrast
$\theta = \tilde\mu^\top\beta^*$), which are stated there for independent and identically
distributed pairs $(X_i, Y_i)$ with $X_i \in \mathbb R^{p-1}$ and $Y_i \in \mathbb R$, without a
linear model for $E(Y \mid X)$; the statement for square-integrable $X$ and $Y$ and any minimizer is
derived here. -/
theorem integral_eq_augment_dotProduct [IsProbabilityMeasure P] {X : Ω → Fin q → ℝ} {Y : Ω → ℝ}
    {βs : Fin (q + 1) → ℝ}
    (hX : ∀ c, MemLp (fun ω => X ω c) 2 P) (hY : MemLp Y 2 P)
    (hmin : ∀ b : Fin (q + 1) → ℝ, ∫ ω, (Y ω - augment (X ω) ⬝ᵥ βs) ^ 2 ∂P ≤
      ∫ ω, (Y ω - augment (X ω) ⬝ᵥ b) ^ 2 ∂P) :
    ∫ ω, Y ω ∂P = augment (fun c => ∫ ω, X ω c ∂P) ⬝ᵥ βs := by
  have hlin : MemLp (fun ω => augment (X ω) ⬝ᵥ βs) 2 P := by
    simp_rw [augment_dotProduct]
    exact (memLp_const _).add (memLp_finsetSum _ fun c _ => (hX c).mul_const _)
  set ε : Ω → ℝ := fun ω => Y ω - augment (X ω) ⬝ᵥ βs with hε
  have hεL : MemLp ε 2 P := hY.sub hlin
  have hεi : Integrable ε P := hεL.integrable one_le_two
  have hε2 : Integrable (fun ω => ε ω ^ 2) P := hεL.integrable_sq
  have hshift : ∀ t : ℝ, ∀ ω, Y ω - augment (X ω) ⬝ᵥ (βs + Pi.single 0 t) = ε ω - t := by
    intro t ω
    rw [dotProduct_add, dotProduct_single, hε]
    simp [augment]
    ring
  have hquad : ∀ t : ℝ, 0 ≤ -2 * t * ∫ ω, ε ω ∂P + t ^ 2 := by
    intro t
    have h := hmin (βs + Pi.single 0 t)
    simp_rw [hshift t] at h
    have hexp : ∀ ω, (ε ω - t) ^ 2 = ε ω ^ 2 + (-2 * t * ε ω + t ^ 2) := fun ω => by ring
    simp_rw [hexp] at h
    have h3 : Integrable (fun ω => -2 * t * ε ω) P := hεi.const_mul _
    have h4 : Integrable (fun ω => -2 * t * ε ω + t ^ 2) P := h3.add (integrable_const _)
    rw [integral_add hε2 h4, integral_add h3 (integrable_const _), integral_const_mul,
      integral_const] at h
    simp only [probReal_univ, smul_eq_mul, one_mul] at h
    linarith
  have hzero : ∫ ω, ε ω ∂P = 0 := by
    have h := hquad (∫ ω, ε ω ∂P)
    nlinarith [sq_nonneg (∫ ω, ε ω ∂P)]
  have hY' : ∫ ω, Y ω ∂P = ∫ ω, augment (X ω) ⬝ᵥ βs ∂P := by
    have h := integral_sub (hY.integrable one_le_two) (hlin.integrable one_le_two)
    rw [← hε] at h
    linarith [hzero ▸ h]
  rw [hY']
  simp_rw [augment_dotProduct]
  rw [integral_add (integrable_const _)
      (integrable_finsetSum _ fun c _ => ((hX c).integrable one_le_two).mul_const _),
    integral_const, integral_finsetSum _ fun c _ => ((hX c).integrable one_le_two).mul_const _]
  simp only [probReal_univ, smul_eq_mul, one_mul, integral_mul_const]

end Probability

end Domains.Biology.StatisticalGenetics.SemiSupervisedMean
