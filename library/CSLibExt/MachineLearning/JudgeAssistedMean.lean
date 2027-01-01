/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.LeaveOneOutBaseline
public import MathlibExt.Probability.FiniteProbability

/-!
# Judge-assisted means

The quality `θ = E Y` of a model is wanted. A human label `Y` is costly, while the score `f` of an
automatic judge is cheap and may be wrong. With `n` labelled draws, which also have a judge score,
and `N` further draws with a judge score only, all independent, the estimate with weight `λ` is

`θ̂_λ = (λ/N) ∑_j f(x̃_j) + (1/n) ∑_i (Y(x_i) - λ f(x_i))` (`judgeEstimate`).

The draws take values in a finite type `Ω` (answers, or answers with their labels when labels are
noisy), with real weights `p` of sum `1`, a law when they are nonnegative; expectations are the
finite sums weighted by `∏_i p(x_i) ∏_j p(x̃_j)`, and `expectation`, `variance` and `covariance`
are those of `MathlibExt.Probability.FiniteProbability`.

* `sum_prod_mul_judgeEstimate` (for `n, N ≥ 1`): for every weight the estimate is right on
  average, whatever the judge; its mean squared error is
  `judgeVariance λ = (Var Y - 2λ Cov(Y, f) + λ² Var f)/n + λ² Var f/N`; with `λ = 0` it is
  `Var Y/n`, that of the labels alone; and used with the weight `1` the judge lowers it exactly
  when `(1 + n/N) Var f < 2 Cov(Y, f)` and increases it exactly when
  `(1 + n/N) Var f > 2 Cov(Y, f)`.
* `judgeVariance_optimal` (for `n ≥ 1` and `Var f > 0`): `judgeVariance` has exactly one
  minimizer, `λ* = Cov(Y, f)/((1 + n/N) Var f)`, with the value
  `(Var Y - Cov(Y, f)²/((1 + n/N) Var f))/n`; so at the best weight the judge never increases the
  variance and lowers it exactly when its covariance with the label is not `0`.

The best weight depends on the unknown `Cov(Y, f)` and `Var f`; replacing it by an estimate is not
treated.

## Proof outline

* The estimate minus `θ` is `A(x̃) + B(x)`, with `A = (λ/N) ∑_j (f(x̃_j) - E f)` and
  `B = (1/n) ∑_i (Y - λ f - E(Y - λ f))(x_i)`, both of mean `0`. The double sum over the two
  independent samples factors, so the cross term vanishes, and each square is the variance of a
  mean of independent draws (`sum_prod_smul_apply` and `sum_prod_smul_smul_apply` of
  `LeaveOneOutBaseline`): `λ² Var f/N` and `Var(Y - λ f)/n`.
* `judgeVariance λ = (Var Y - 2λ Cov + λ² c)/n` with `c = (1 + n/N) Var f`, and completing the
  square gives `judgeVariance λ = (Var Y - Cov²/c)/n + c (λ - λ*)²/n`.

## References

* A. N. Angelopoulos, S. Bates, C. Fannjiang, M. I. Jordan and T. Zrnic, *Prediction-Powered
  Inference*, Science 382, 2023 (not read; unverified)
-/

@[expose] public section

open Finset MathlibExt.Probability.FiniteProbability

namespace Cslib.MachineLearning.JudgeAssistedMean

variable {Ω : Type*} [Fintype Ω]

/-! ### Definitions -/

-- The estimate `(λ/N) ∑_j f(x̃_j) + (1/n) ∑_i (Y(x_i) - λ f(x_i))` from `n` labelled draws `x` and
-- `N` judged draws `x̃`.
@[nolint docBlame]
noncomputable def judgeEstimate {n N : ℕ} (Y f : Ω → ℝ) (lam : ℝ) (x : Fin n → Ω)
    (x' : Fin N → Ω) : ℝ :=
  lam / N * ∑ j, f (x' j) + 1 / n * ∑ i, (Y (x i) - lam * f (x i))

-- The variance `(Var Y - 2λ Cov(Y, f) + λ² Var f)/n + λ² Var f/N` of the estimate.
@[nolint docBlame]
noncomputable def judgeVariance (n N : ℕ) (p Y f : Ω → ℝ) (lam : ℝ) : ℝ :=
  (variance p Y - 2 * lam * covariance p Y f + lam ^ 2 * variance p f) / n +
    lam ^ 2 * variance p f / N

/-! ### Independent draws -/

section Tuples

variable {T : Type*} [Fintype T]

open Cslib.MachineLearning.LeaveOneOutBaseline

-- The weights of independent draws add up to `1`.
private theorem sum_prod_eq_one (π : T → ℝ) (hπ : ∑ z, π z = 1) {n : ℕ} :
    ∑ y : Fin n → T, ∏ k, π (y k) = 1 := by
  rw [← Fintype.prod_sum (fun _ ↦ π)]
  simp [hπ]

-- The expectation of a function of one draw.
private theorem sum_prod_mul_apply (π : T → ℝ) (hπ : ∑ z, π z = 1) {n : ℕ} (F : T → ℝ)
    (i : Fin n) : ∑ y : Fin n → T, (∏ k, π (y k)) * F (y i) = ∑ z, π z * F z := by
  have := sum_prod_smul_apply π hπ F i
  simpa only [smul_eq_mul] using this

-- For real functions `F_j` of mean `0`, `E (∑_j F_j(y_j))² = ∑_j E F_j²`.
private theorem sum_prod_mul_sq_sum (π : T → ℝ) (hπ : ∑ z, π z = 1) {n : ℕ} (F : Fin n → T → ℝ)
    (hF : ∀ j, ∑ u, π u * F j u = 0) :
    ∑ y : Fin n → T, (∏ k, π (y k)) * (∑ j, F j (y j)) ^ 2 = ∑ j, ∑ u, π u * F j u ^ 2 := by
  have hexp : ∀ y : Fin n → T, (∑ j, F j (y j)) ^ 2 = ∑ j, ∑ k, F j (y j) * F k (y k) :=
    fun y ↦ by rw [sq, sum_mul_sum]
  simp only [hexp, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_comm, ← add_sum_erase _ _ (mem_univ j)]
  have hj : ∑ y : Fin n → T, (∏ i, π (y i)) * (F j (y j) * F j (y j)) = ∑ u, π u * F j u ^ 2 := by
    have := sum_prod_smul_apply π hπ (fun u ↦ F j u ^ 2) j
    simp only [smul_eq_mul] at this
    rw [← this]
    exact sum_congr rfl fun y _ ↦ by ring
  have hoff : ∑ k ∈ univ.erase j, ∑ y : Fin n → T, (∏ i, π (y i)) * (F j (y j) * F k (y k)) = 0 :=
    sum_eq_zero fun k hk ↦ by
      have := sum_prod_smul_smul_apply π hπ (F j) (F k) (ne_of_mem_erase hk).symm
      simp only [smul_eq_mul] at this
      rw [show ∑ y : Fin n → T, (∏ i, π (y i)) * (F j (y j) * F k (y k)) =
        ∑ y : Fin n → T, (∏ i, π (y i)) * (F j (y j) * F k (y k)) from rfl, this, hF j, zero_mul]
  rw [hj, hoff, add_zero]

-- The mean of `n` independent draws of a function `D` of mean `0` has mean `0` and second moment
-- `E D² / n`.
private theorem sum_prod_mul_average (π : T → ℝ) (hπ : ∑ z, π z = 1) {n : ℕ} (hn : 1 ≤ n)
    (D : T → ℝ) (hD : ∑ u, π u * D u = 0) :
    ∑ y : Fin n → T, (∏ k, π (y k)) * (1 / (n : ℝ) * ∑ j, D (y j)) = 0 ∧
    ∑ y : Fin n → T, (∏ k, π (y k)) * (1 / (n : ℝ) * ∑ j, D (y j)) ^ 2 =
      (∑ u, π u * D u ^ 2) / n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  constructor
  · have e : ∀ y : Fin n → T, (∏ k, π (y k)) * (1 / (n : ℝ) * ∑ j, D (y j)) =
        1 / (n : ℝ) * ∑ j, (∏ k, π (y k)) * D (y j) := fun y ↦ by
      rw [mul_left_comm, mul_sum]
    rw [sum_congr rfl fun y _ ↦ e y, ← mul_sum, sum_comm,
      sum_congr rfl fun j _ ↦ sum_prod_mul_apply π hπ D j, hD, sum_const_zero, mul_zero]
  · have h := sum_prod_mul_sq_sum π hπ (n := n) (fun _ ↦ D) fun _ ↦ hD
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    calc ∑ y : Fin n → T, (∏ k, π (y k)) * (1 / (n : ℝ) * ∑ j, D (y j)) ^ 2
        = (1 / (n : ℝ)) ^ 2 * ∑ y : Fin n → T, (∏ k, π (y k)) * (∑ j, D (y j)) ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ ↦ by ring
      _ = _ := by
          rw [h]
          field_simp

end Tuples

/-! ### The variance as a function of the weight -/

-- The variance with the term of the judged draws over the denominator `n`.
private theorem judgeVariance_eq {n N : ℕ} (hn : 1 ≤ n) (p Y f : Ω → ℝ) (lam : ℝ) :
    judgeVariance n N p Y f lam = (variance p Y - 2 * lam * covariance p Y f +
      lam ^ 2 * ((1 + (n : ℝ) / N) * variance p f)) / n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold judgeVariance
  by_cases hN : (N : ℝ) = 0
  · simp only [hN, div_zero, add_zero, one_mul]
  · field_simp
    ring

/-- **For every weight the judge-assisted estimate is right on average, whatever the judge.** Let
$\Omega$ be a finite set with real weights $p$ of sum $1$ (a law when they are nonnegative), and
let $Y$ (the human label) and $f$ (the score of a judge) be real functions on $\Omega$. For a
function $g$ write $\mathbb E g = \sum_x p(x) g(x)$, and let $\operatorname{Var} g =
\mathbb E (g - \mathbb E g)^2$ and $\operatorname{Cov}(Y, f) = \mathbb E (Y - \mathbb E Y)(f -
\mathbb E f)$, the variance and the covariance for nonnegative weights. Let $n, N \ge 1$; draw
$x_1, \dots, x_n$ (with a label and a score) and $\tilde x_1, \dots, \tilde x_N$ (with a score
only) independently with weights $p$: an expectation over the draws is the sum over all of them
weighted by $\prod_i p(x_i) \prod_j p(\tilde x_j)$. For a weight $\lambda$ let
$$\hat\theta_\lambda = \frac{\lambda}{N} \sum_{j=1}^{N} f(\tilde x_j) +
  \frac1n \sum_{i=1}^{n} \bigl(Y(x_i) - \lambda f(x_i)\bigr), \qquad
  V(\lambda) = \frac{\operatorname{Var} Y - 2\lambda \operatorname{Cov}(Y, f) +
  \lambda^2 \operatorname{Var} f}{n} + \frac{\lambda^2 \operatorname{Var} f}{N}.$$
Then:

1. the mean of $\hat\theta_\lambda$ is $\mathbb E Y$;
2. the mean of $(\hat\theta_\lambda - \mathbb E Y)^2$ is $V(\lambda)$;
3. $V(0) = \operatorname{Var} Y / n$, the value for the labels alone;
4. $V(1) < V(0)$ if and only if $(1 + n/N) \operatorname{Var} f < 2 \operatorname{Cov}(Y, f)$;
5. $V(0) < V(1)$ if and only if $2 \operatorname{Cov}(Y, f) < (1 + n/N) \operatorname{Var} f$.

So, used with the weight $1$, the judge can increase the variance: this happens exactly when
$(1 + n/N) \operatorname{Var} f > 2 \operatorname{Cov}(Y, f)$.

Source: derived here. Background: A. N. Angelopoulos, S. Bates, C. Fannjiang, M. I. Jordan and
T. Zrnic, *Prediction-Powered Inference*, Science 382, 2023 (not read; unverified). -/
theorem sum_prod_mul_judgeEstimate {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) {p : Ω → ℝ}
    (hp : ∑ x, p x = 1) (Y f : Ω → ℝ) (lam : ℝ) :
    ∑ x : Fin n → Ω, ∑ x' : Fin N → Ω, (∏ i, p (x i)) * (∏ j, p (x' j)) *
        judgeEstimate Y f lam x x' = expectation p Y ∧
    ∑ x : Fin n → Ω, ∑ x' : Fin N → Ω, (∏ i, p (x i)) * (∏ j, p (x' j)) *
        (judgeEstimate Y f lam x x' - expectation p Y) ^ 2 = judgeVariance n N p Y f lam ∧
    judgeVariance n N p Y f 0 = variance p Y / n ∧
    (judgeVariance n N p Y f 1 < judgeVariance n N p Y f 0 ↔
      (1 + (n : ℝ) / N) * variance p f < 2 * covariance p Y f) ∧
    (judgeVariance n N p Y f 0 < judgeVariance n N p Y f 1 ↔
      2 * covariance p Y f < (1 + (n : ℝ) / N) * variance p f) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  set mY := expectation p Y
  set mf := expectation p f
  -- the two parts of the estimate minus its mean
  set A : (Fin N → Ω) → ℝ := fun x' ↦ 1 / (N : ℝ) * ∑ j, lam * (f (x' j) - mf)
  set B : (Fin n → Ω) → ℝ := fun x ↦
    1 / (n : ℝ) * ∑ i, (Y (x i) - lam * f (x i) - (mY - lam * mf))
  have hsplit : ∀ x x', judgeEstimate Y f lam x x' - mY = A x' + B x := fun x x' ↦ by
    simp only [judgeEstimate, A, B, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum]
    field_simp
    ring
  have hmean : ∀ x x', judgeEstimate Y f lam x x' = mY + (A x' + B x) := fun x x' ↦ by
    rw [← hsplit]
    ring
  -- the two parts have mean `0`
  have hDf : ∑ u, p u * (lam * (f u - mf)) = 0 := by
    simp only [mul_sub, mul_left_comm _ lam, ← mul_sum, sum_sub_distrib, ← sum_mul, hp, one_mul]
    simp only [mf, expectation, mul_comm (p _), sub_self]
  have hDY : ∑ u, p u * (Y u - lam * f u - (mY - lam * mf)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul, mul_left_comm _ lam, ← mul_sum]
    simp only [mY, mf, expectation]
    ring
  obtain ⟨hA0, hA2⟩ := sum_prod_mul_average p hp hN _ hDf
  obtain ⟨hB0, hB2⟩ := sum_prod_mul_average p hp hn _ hDY
  have hw := sum_prod_eq_one p hp (n := n)
  have hw' := sum_prod_eq_one p hp (n := N)
  -- the second moments of the two parts
  have hVf : variance p f = ∑ u, p u * (f u - mf) ^ 2 := rfl
  have hVY : variance p Y = ∑ u, p u * (Y u - mY) ^ 2 := rfl
  have hC : covariance p Y f = ∑ u, p u * ((Y u - mY) * (f u - mf)) := rfl
  have hvf : ∑ u, p u * (lam * (f u - mf)) ^ 2 = lam ^ 2 * variance p f := by
    rw [hVf, mul_sum]
    exact sum_congr rfl fun u _ ↦ by ring
  have hvY : ∑ u, p u * (Y u - lam * f u - (mY - lam * mf)) ^ 2 =
      variance p Y - 2 * lam * covariance p Y f + lam ^ 2 * variance p f := by
    rw [hVf, hVY, hC, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun u _ ↦ by ring
  -- expectations over the two independent samples
  have hfactor : ∀ (g : (Fin n → Ω) → ℝ) (h : (Fin N → Ω) → ℝ),
      ∑ x : Fin n → Ω, ∑ x' : Fin N → Ω, (∏ i, p (x i)) * (∏ j, p (x' j)) * (g x * h x') =
        (∑ x : Fin n → Ω, (∏ i, p (x i)) * g x) * ∑ x' : Fin N → Ω, (∏ j, p (x' j)) * h x' := by
    intro g h
    rw [sum_mul_sum]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun x' _ ↦ by ring
  have h1 : ∀ x x', A x' + B x = 1 * A x' + B x * 1 := fun x x' ↦ by ring
  have hE : ∑ x : Fin n → Ω, ∑ x' : Fin N → Ω, (∏ i, p (x i)) * (∏ j, p (x' j)) *
      judgeEstimate Y f lam x x' = mY := by
    simp only [hmean, mul_add, sum_add_distrib]
    have e1 := hfactor (fun _ ↦ 1) A
    have e2 := hfactor B (fun _ ↦ 1)
    simp only [mul_one, one_mul] at e1 e2
    rw [e1, e2, hA0, hB0, hw, hw']
    have e3 := hfactor (fun _ ↦ 1) (fun _ ↦ mY)
    simp only [one_mul, mul_one] at e3
    rw [e3, ← sum_mul, hw, hw']
    ring
  have hV : ∑ x : Fin n → Ω, ∑ x' : Fin N → Ω, (∏ i, p (x i)) * (∏ j, p (x' j)) *
      (judgeEstimate Y f lam x x' - mY) ^ 2 = judgeVariance n N p Y f lam := by
    have e : ∀ x x', (judgeEstimate Y f lam x x' - mY) ^ 2 =
        1 * A x' ^ 2 + 2 * (B x * A x') + B x ^ 2 * 1 := fun x x' ↦ by rw [hsplit]; ring
    simp only [e, mul_add, sum_add_distrib]
    have e1 := hfactor (fun _ ↦ 1) (fun x' ↦ A x' ^ 2)
    have e2 := hfactor B A
    have e3 := hfactor (fun x ↦ B x ^ 2) (fun _ ↦ 1)
    have e2' : ∑ x : Fin n → Ω, ∑ x' : Fin N → Ω, (∏ i, p (x i)) * (∏ j, p (x' j)) *
        (2 * (B x * A x')) = 2 * ((∑ x : Fin n → Ω, (∏ i, p (x i)) * B x) *
          ∑ x' : Fin N → Ω, (∏ j, p (x' j)) * A x') := by
      rw [← e2, mul_sum]
      exact sum_congr rfl fun x _ ↦ by rw [mul_sum]; exact sum_congr rfl fun x' _ ↦ by ring
    rw [e1, e2', e3]
    simp only [mul_one]
    rw [hA0, hB0, hA2, hB2, hw, hw', hvf, hvY]
    unfold judgeVariance
    ring
  have hV0 : judgeVariance n N p Y f 0 = variance p Y / n := by
    simp [judgeVariance]
  have hdiff : judgeVariance n N p Y f 1 - judgeVariance n N p Y f 0 =
      ((1 + (n : ℝ) / N) * variance p f - 2 * covariance p Y f) / n := by
    rw [judgeVariance_eq hn, judgeVariance_eq hn]
    ring
  refine ⟨hE, hV, hV0, ?_, ?_⟩
  · rw [← sub_neg, hdiff, div_neg_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h (not_lt.2 hn0.le)
      · linarith
    · intro h
      exact Or.inr ⟨by linarith, hn0⟩
  · rw [← sub_pos, hdiff, div_pos_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · linarith
      · exact absurd h (not_lt.2 hn0.le)
    · intro h
      exact Or.inl ⟨by linarith, hn0⟩

/-- **At the best weight the judge never increases the variance.** Let $\Omega$ be a finite set
with real weights $p$, and let $Y$ (a human label) and $f$ (the score of a judge) be real functions
on $\Omega$. Write $\mathbb E g = \sum_x p(x) g(x)$,
$\operatorname{Var} g = \mathbb E (g - \mathbb E g)^2$ and
$\operatorname{Cov}(Y, f) = \mathbb E (Y - \mathbb E Y)(f - \mathbb E f)$. Let $n \ge 1$ be the
number of draws with a label and a score and $N \ge 0$ the number of draws with a score only; a
quotient by $N = 0$ is read as $0$. Assume $\operatorname{Var} f > 0$, and for a weight $\lambda$
of the scores let
$$V(\lambda) = \frac{\operatorname{Var} Y - 2\lambda \operatorname{Cov}(Y, f) +
  \lambda^2 \operatorname{Var} f}{n} + \frac{\lambda^2 \operatorname{Var} f}{N}, \qquad
  \lambda^\star = \frac{\operatorname{Cov}(Y, f)}{(1 + n/N) \operatorname{Var} f}.$$
Then:

1. $V(\lambda^\star) \le V(\lambda)$ for every $\lambda$;
2. $V(\lambda) = V(\lambda^\star)$ if and only if $\lambda = \lambda^\star$;
3. $V(\lambda^\star) = \bigl(\operatorname{Var} Y - \operatorname{Cov}(Y, f)^2 /
   ((1 + n/N) \operatorname{Var} f)\bigr) / n$;
4. $V(\lambda^\star) < V(0)$ if and only if $\operatorname{Cov}(Y, f) \ne 0$.

So at the best weight the judge never increases the variance, and it lowers it exactly when its
covariance with the label is not $0$.

Source: derived here. Background: A. N. Angelopoulos, S. Bates, C. Fannjiang, M. I. Jordan and
T. Zrnic, *Prediction-Powered Inference*, Science 382, 2023 (not read; unverified). -/
theorem judgeVariance_optimal {n N : ℕ} (hn : 1 ≤ n) (p Y f : Ω → ℝ)
    (hf : 0 < variance p f) :
    (∀ lam, judgeVariance n N p Y f (covariance p Y f / ((1 + (n : ℝ) / N) * variance p f)) ≤
      judgeVariance n N p Y f lam) ∧
    (∀ lam, judgeVariance n N p Y f lam =
        judgeVariance n N p Y f (covariance p Y f / ((1 + (n : ℝ) / N) * variance p f)) ↔
      lam = covariance p Y f / ((1 + (n : ℝ) / N) * variance p f)) ∧
    judgeVariance n N p Y f (covariance p Y f / ((1 + (n : ℝ) / N) * variance p f)) =
      (variance p Y - covariance p Y f ^ 2 / ((1 + (n : ℝ) / N) * variance p f)) / n ∧
    (judgeVariance n N p Y f (covariance p Y f / ((1 + (n : ℝ) / N) * variance p f)) <
        judgeVariance n N p Y f 0 ↔ covariance p Y f ≠ 0) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : 0 < (1 + (n : ℝ) / N) * variance p f := by
    have : 0 ≤ (n : ℝ) / N := by positivity
    positivity
  set c := (1 + (n : ℝ) / N) * variance p f with hc
  set B := covariance p Y f
  set A := variance p Y
  -- completing the square
  have hsq : ∀ lam, judgeVariance n N p Y f lam =
      (A - B ^ 2 / c) / n + c * (lam - B / c) ^ 2 / n := fun lam ↦ by
    rw [judgeVariance_eq hn]
    field_simp
    ring
  have hmin : judgeVariance n N p Y f (B / c) = (A - B ^ 2 / c) / n := by
    rw [hsq]
    simp
  refine ⟨fun lam ↦ ?_, fun lam ↦ ?_, hmin, ?_⟩
  · rw [hmin, hsq lam]
    have : 0 ≤ c * (lam - B / c) ^ 2 / n := by positivity
    linarith
  · rw [hmin, hsq lam]
    constructor
    · intro h
      have h0 : c * (lam - B / c) ^ 2 / n = 0 := by linarith
      rcases div_eq_zero_iff.1 h0 with h0 | h0
      · rcases mul_eq_zero.1 h0 with h0 | h0
        · exact absurd h0 hk.ne'
        · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
      · exact absurd h0 hn0.ne'
    · intro h
      rw [h, sub_self]
      simp
  · rw [hmin, hsq 0]
    constructor
    · intro h hB
      rw [hB] at h
      simp at h
    · intro hB
      have : 0 < c * (0 - B / c) ^ 2 / n := by
        have : B / c ≠ 0 := div_ne_zero hB hk.ne'
        have : 0 < (0 - B / c) ^ 2 := by
          rw [zero_sub, neg_sq]
          positivity
        positivity
      linarith

end Cslib.MachineLearning.JudgeAssistedMean
