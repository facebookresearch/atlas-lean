/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Extr
public import MathlibExt.Probability.Statistics.GLM.IRLS
public import MathlibExt.Probability.Statistics.RegressionDiscontinuity

/-!
# Local polynomial estimators at a regression-discontinuity cutoff

For real data pairs $(X_i, Y_i)$ and a kernel $K$, the $p$-th order local polynomial estimators at
the cutoff $0$ are the weighted least-squares coefficients of a polynomial of degree $p$ fitted to
the data on each side of the cutoff, with weights $K_h(X_i) = K(X_i / h) / h$ for a bandwidth $h$.
Their intercepts and scaled higher coefficients give the local polynomial regression-discontinuity
estimators, the sharp RD estimator among them, and a fit of higher order with a pilot bandwidth
gives their bias-corrected versions.

## Main definitions

* `localPolynomialEstimators`: the one-sided least-squares coefficients
  $\hat\beta_{\pm,p}(h)$, wherever the minimizer is unique.
* `derivativeEstimate`, `rdEstimate`, `sharpRDEstimate`: the estimates
  $\hat\mu^{(\nu)}_{\pm,p}(h)$, the local polynomial RD estimators $\hat\tau_{\nu,p}(h)$ and the
  sharp RD estimator $\hat\tau_{\mathrm{SRD}}(h)$.
* `gram`, `moment`, `biasConstant`: the matrices $\Gamma_{\pm,p}(h)$, the vectors
  $\vartheta_{\pm,p,r}(h)$ and the bias constants $B_{\pm,\nu,p,r}(h)$.
* `biasCorrectedEstimate`, `sharpRDBiasCorrectedEstimate`: the bias-corrected estimators
  $\hat\tau^{\mathrm{bc}}_{0,p,q}(h, b)$ and $\hat\tau^{\mathrm{bc}}_{\mathrm{SRD}}(h, b)$.
* `sharpRDTarget`: the jump $\tau_{\mathrm{SRD}}$ of the regression function at the cutoff, which
  the sharp RD estimator estimates.

## Implementation notes

`localPolynomialEstimators` realizes the wanted statement of the same full name, with its
statement and docstring, so the declarations keep the namespace
`WantedExt.Economics.LocalPolynomialRegressionDiscontinuityWanted`. A side of the cutoff is a
Boolean, `true` for the right, $X_i \ge 0$, and `false` for the left, $X_i < 0$. The coefficients
are defined only where the least-squares objective has a unique minimizer: `FitAvailable` says
that $h > 0$ and the minimizer is unique, and every estimator takes such proofs for the fits it
uses, and, for the bias constants, the invertibility of $\Gamma_{\pm,p}(h)$. Vectors in
$\mathbb{R}^{q+1}$ are indexed from $0$ to $q$, so the unit vector $e_\nu$ has its one at index
$\nu$ and the coefficient of $x^{p+1}$ in a fit of order $q > p$ is its entry $p + 1$. The matrices
$\Gamma_{\pm,p}(h)$, the vectors $\vartheta_{\pm,p,r}(h)$ and the bias constants are defined for
any real function $K$ in place of the kernel; the estimators use the kernel. The least-squares
objective is main's weighted residual sum of squares
`MathlibExt.Probability.Statistics.GLM.IRLS.wrss`, and $X_p(h)' W_\pm(h) X_p(h)$ is its weighted
Gram matrix `MathlibExt.Probability.Statistics.GLM.IRLS.weightedGram`.

## References

* [S. Calonico, M. D. Cattaneo and R. Titiunik, *Robust nonparametric confidence intervals for
  regression-discontinuity designs* (Section 2 and Appendix A.1–A.2)][calonico2014robust]
  (not read; unverified)
-/

@[expose] public noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology Set

namespace WantedExt.Economics.LocalPolynomialRegressionDiscontinuityWanted

def kernel (κ : ℝ) (k : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u < 0 then (Icc 0 κ).indicator k (-u) else (Icc 0 κ).indicator k u

def bandwidthKernel (K : ℝ → ℝ) (h u : ℝ) : ℝ :=
  K (u / h) / h

def regressor (p : ℕ) (x : ℝ) : Fin (p + 1) → ℝ :=
  fun j => x ^ j.val

def unitVector (p : ℕ) (ν : Fin (p + 1)) : Fin (p + 1) → ℝ :=
  Pi.single ν 1

def sideWeight (K : ℝ → ℝ) (right : Bool) (h x : ℝ) : ℝ :=
  if (if right then 0 ≤ x else x < 0) then bandwidthKernel K h x else 0

def objective (n : ℕ) (X Y : Fin n → ℝ) (K : ℝ → ℝ)
    (right : Bool) (p : ℕ) (h : ℝ) (β : Fin (p + 1) → ℝ) : ℝ :=
  MathlibExt.Probability.Statistics.GLM.IRLS.wrss (Matrix.of fun i => regressor p (X i))
    (fun i => sideWeight K right h (X i)) Y β

def FitAvailable (n : ℕ) (X Y : Fin n → ℝ) (K : ℝ → ℝ)
    (right : Bool) (p : ℕ) (h : ℝ) : Prop :=
  0 < h ∧ ∃! β : Fin (p + 1) → ℝ, IsMinOn (objective n X Y K right p h) univ β

def FitFamily (n : ℕ) (X Y : Fin n → ℝ) (K : ℝ → ℝ) : Type :=
  (right : Bool) → (p : ℕ) → (h : ℝ) → FitAvailable n X Y K right p h →
    {β : Fin (p + 1) → ℝ // IsMinOn (objective n X Y K right p h) univ β}

-- The docstrings of `localPolynomialEstimators` and of the estimators describe these declarations.
attribute [nolint docBlame] kernel bandwidthKernel regressor unitVector sideWeight objective
  FitAvailable FitFamily

/-- **One-sided local polynomial least-squares coefficients at a cutoff.**

For $n>0$ real data pairs $(X_i,Y_i)$, fix $\kappa>0$ and a function $k$ bounded and nonnegative
on $[0,\kappa]$. Extend $k$ by zero and set $K(u)=k(|u|)$ and $K_h(u)=K(u/h)/h$ for $h>0$.
For each nonnegative integer $p$, put $r_p(x)=(1,x,\ldots,x^p)^\top$. For either side of zero,
let $I$ consist of the indices with $X_i\ge 0$ on the right or $X_i<0$ on the left.
Whenever the following objective has a unique minimizer over $\beta\in\mathbb R^{p+1}$,
the coefficient family selects that minimizer:
$$
\sum_{i\in I} K_h(X_i)\bigl(Y_i-r_p(X_i)^\top\beta\bigr)^2.
$$

Source: S. Calonico, M. D. Cattaneo and R. Titiunik,
"Robust nonparametric confidence intervals for regression-discontinuity designs",
Econometrica 82(6):2295–2326 (2014), Appendix A.1, pp. 2318–2319,
https://doi.org/10.3982/ECTA11757.
-/
def localPolynomialEstimators (n : ℕ) (_hn : 0 < n) (X Y : Fin n → ℝ)
    (κ : ℝ) (_hκ : 0 < κ) (k : ℝ → ℝ)
    (_hk_nonneg : ∀ u ∈ Icc 0 κ, 0 ≤ k u) (_hk_bounded : BddAbove (k '' Icc 0 κ)) :
    FitFamily n X Y (kernel κ k) :=
  fun _ _ _ H => ⟨H.2.exists.choose, H.2.exists.choose_spec⟩

section Estimators

variable (n : ℕ) (hn : 0 < n) (X Y : Fin n → ℝ) (κ : ℝ) (hκ : 0 < κ) (k : ℝ → ℝ)
  (hk_nonneg : ∀ u ∈ Icc 0 κ, 0 ≤ k u) (hk_bounded : BddAbove (k '' Icc 0 κ))

/-- **Local polynomial estimates at a cutoff.** For $n > 0$ real data pairs $(X_i, Y_i)$, fix
$\kappa > 0$ and a function $k$ bounded and nonnegative on $[0, \kappa]$, extend $k$ by zero, and
set $K(u) = k(|u|)$ and $K_h(u) = K(u / h) / h$ for a bandwidth $h > 0$. For an order $p$ and a
side of the cutoff $0$, the right ($X_i \ge 0$) or the left ($X_i < 0$), let
$\hat\beta_{\pm,p}(h) \in \mathbb{R}^{p+1}$ be the unique minimizer over $\beta$ of
$\sum_i \mathbf 1_\pm(X_i) K_h(X_i) \bigl(Y_i - r_p(X_i)'\beta\bigr)^2$, where
$r_p(x) = (1, x, \dots, x^p)'$ and $\mathbf 1_\pm$ is the indicator of the side
(`localPolynomialEstimators`). For $\nu \le p$, the estimate is

$$\hat\mu^{(\nu)}_{\pm,p}(h) = \nu!\, e_\nu' \hat\beta_{\pm,p}(h),$$

where $e_\nu$ is the unit vector of $\mathbb{R}^{p+1}$ with its one at index $\nu$, counting from
$0$; for $\nu = 0$ it is written $\hat\mu_{\pm,p}(h)$. The proof `H` says that $h > 0$ and that the
minimizer is unique.

Source: [S. Calonico, M. D. Cattaneo and R. Titiunik, *Robust nonparametric confidence intervals
for regression-discontinuity designs* (Section 2 and Appendix A.1–A.2)][calonico2014robust]
(not read; unverified). -/
def derivativeEstimate (right : Bool) (p : ℕ) (ν : Fin (p + 1)) (h : ℝ)
    (H : FitAvailable n X Y (kernel κ k) right p h) : ℝ :=
  (ν.val.factorial : ℝ) * dotProduct (unitVector p ν)
    (localPolynomialEstimators n hn X Y κ hκ k hk_nonneg hk_bounded right p h H).val

def meanEstimate (right : Bool) (p : ℕ) (h : ℝ)
    (H : FitAvailable n X Y (kernel κ k) right p h) : ℝ :=
  derivativeEstimate n hn X Y κ hκ k hk_nonneg hk_bounded right p 0 h H

/-- **Local polynomial regression-discontinuity estimator.** For $n > 0$ real data pairs
$(X_i, Y_i)$, fix $\kappa > 0$ and a function $k$ bounded and nonnegative on $[0, \kappa]$, extend
$k$ by zero, and set $K(u) = k(|u|)$ and $K_h(u) = K(u / h) / h$ for a bandwidth $h > 0$. For an
order $p$, let $\hat\beta_{+,p}(h)$ and $\hat\beta_{-,p}(h)$ be the $p$-th order local
polynomial least-squares coefficients from the right and from the left of the cutoff $0$
(`localPolynomialEstimators`), and for $\nu \le p$ let
$\hat\mu^{(\nu)}_{\pm,p}(h) = \nu!\, e_\nu' \hat\beta_{\pm,p}(h)$ (`derivativeEstimate`). When both
fits have unique minimizers, the $p$-th order local polynomial RD estimator is

$$\hat\tau_{\nu,p}(h) = \hat\mu^{(\nu)}_{+,p}(h) - \hat\mu^{(\nu)}_{-,p}(h).$$

The proof `H` says, for each side, that $h > 0$ and that the minimizer is unique.

Source: [S. Calonico, M. D. Cattaneo and R. Titiunik, *Robust nonparametric confidence intervals
for regression-discontinuity designs* (Section 2 and Appendix A.1–A.2)][calonico2014robust]
(not read; unverified). -/
def rdEstimate (p : ℕ) (ν : Fin (p + 1)) (h : ℝ)
    (H : ∀ right, FitAvailable n X Y (kernel κ k) right p h) : ℝ :=
  derivativeEstimate n hn X Y κ hκ k hk_nonneg hk_bounded true p ν h (H true) -
    derivativeEstimate n hn X Y κ hκ k hk_nonneg hk_bounded false p ν h (H false)

/-- **Sharp regression-discontinuity estimator.** For $n > 0$ real data pairs $(X_i, Y_i)$, fix
$\kappa > 0$ and a function $k$ bounded and nonnegative on $[0, \kappa]$, extend $k$ by zero, and
set $K(u) = k(|u|)$ and $K_h(u) = K(u / h) / h$ for a bandwidth $h > 0$. When the local-linear
fits from both sides of the cutoff $0$ have unique minimizers, the sharp RD estimator is

$$\hat\tau_{\mathrm{SRD}}(h) = \hat\tau_{0,1}(h) = \hat\mu_{+,1}(h) - \hat\mu_{-,1}(h),$$

the difference of the intercepts of the local-linear fits on the two sides, where $\hat\tau_{0,1}$
is the local polynomial RD estimator of order $1$ (`rdEstimate`). It estimates the jump of the
regression function at the cutoff (`sharpRDTarget`).

Source: [S. Calonico, M. D. Cattaneo and R. Titiunik, *Robust nonparametric confidence intervals
for regression-discontinuity designs* (Section 2)][calonico2014robust] (not read;
unverified). -/
def sharpRDEstimate (h : ℝ) (H : ∀ right, FitAvailable n X Y (kernel κ k) right 1 h) : ℝ :=
  rdEstimate n hn X Y κ hκ k hk_nonneg hk_bounded 1 0 h H

end Estimators

def weights (n : ℕ) (X : Fin n → ℝ) (K : ℝ → ℝ)
    (right : Bool) (h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => sideWeight K right h (X i))

def design (n : ℕ) (X : Fin n → ℝ) (p : ℕ)
    (h : ℝ) : Matrix (Fin n) (Fin (p + 1)) ℝ :=
  fun i => regressor p (X i / h)

def scaledPower (n : ℕ) (X : Fin n → ℝ) (r : ℕ)
    (h : ℝ) : Fin n → ℝ :=
  fun i => (X i / h) ^ r

-- The docstrings of `gram` and `moment` describe these declarations.
attribute [nolint docBlame] meanEstimate weights design scaledPower

/-- **Scaled Gram matrix of a one-sided fit.** For $n$ real data points $X_1, \dots, X_n$, a real
function $K$, a bandwidth $h$ and an order $p$, put $K_h(u) = K(u / h) / h$, let $W_+(h)$ and
$W_-(h)$ be the $n \times n$ diagonal matrices with entries $\mathbf 1(X_i \ge 0) K_h(X_i)$ and
$\mathbf 1(X_i < 0) K_h(X_i)$, and let $X_p(h)$ be the $n \times (p + 1)$ matrix with rows
$r_p(X_i / h)'$, where $r_p(x) = (1, x, \dots, x^p)'$. Then

$$\Gamma_{\pm,p}(h) = X_p(h)' W_\pm(h) X_p(h) / n.$$

The argument `right` chooses $W_+$ (`true`) or $W_-$ (`false`); for $n = 0$ the matrix is $0$.

Source: [S. Calonico, M. D. Cattaneo and R. Titiunik, *Robust nonparametric confidence intervals
for regression-discontinuity designs* (Appendix A.1–A.2)][calonico2014robust] (not read;
unverified). -/
def gram (n : ℕ) (X : Fin n → ℝ) (K : ℝ → ℝ)
    (right : Bool) (p : ℕ) (h : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (1 / (n : ℝ)) • MathlibExt.Probability.Statistics.GLM.IRLS.weightedGram (design n X p h)
    (fun i => sideWeight K right h (X i))

/-- **Scaled moment vector of a one-sided fit.** For $n$ real data points $X_1, \dots, X_n$, a real
function $K$, a bandwidth $h$, an order $p$ and an exponent $r$, put $K_h(u) = K(u / h) / h$, let
$W_+(h)$ and $W_-(h)$ be the $n \times n$ diagonal matrices with entries
$\mathbf 1(X_i \ge 0) K_h(X_i)$ and $\mathbf 1(X_i < 0) K_h(X_i)$, let $X_p(h)$ be the
$n \times (p + 1)$ matrix with rows $r_p(X_i / h)'$, where $r_p(x) = (1, x, \dots, x^p)'$, and let
$S_r(h)$ be the vector with entries $(X_i / h)^r$. Then

$$\vartheta_{\pm,p,r}(h) = X_p(h)' W_\pm(h) S_r(h) / n.$$

The argument `right` chooses $W_+$ (`true`) or $W_-$ (`false`); for $n = 0$ the vector is $0$.

Source: [S. Calonico, M. D. Cattaneo and R. Titiunik, *Robust nonparametric confidence intervals
for regression-discontinuity designs* (Appendix A.1–A.2)][calonico2014robust] (not read;
unverified). -/
def moment (n : ℕ) (X : Fin n → ℝ) (K : ℝ → ℝ)
    (right : Bool) (p r : ℕ) (h : ℝ) : Fin (p + 1) → ℝ :=
  (1 / (n : ℝ)) •
    (((design n X p h).transpose * weights n X K right h).mulVec (scaledPower n X r h))

/-- **Bias constant of a one-sided fit.** For $n > 0$ real data points $X_1, \dots, X_n$, a real
function $K$, a bandwidth $h > 0$, an order $p$, an index $\nu \le p$ and an exponent $r$, let
$\Gamma_{\pm,p}(h)$ be the scaled Gram matrix (`gram`) and $\vartheta_{\pm,p,r}(h)$ the scaled
moment vector (`moment`) of the fit from the right ($+$) or from the left ($-$) of the cutoff
$0$. When $\Gamma_{\pm,p}(h)$ is invertible, the bias constant is

$$B_{\pm,\nu,p,r}(h) = \nu!\, e_\nu' \Gamma_{\pm,p}(h)^{-1} \vartheta_{\pm,p,r}(h),$$

where $e_\nu$ is the unit vector of $\mathbb{R}^{p+1}$ with its one at index $\nu$, counting from
$0$.

Source: [S. Calonico, M. D. Cattaneo and R. Titiunik, *Robust nonparametric confidence intervals
for regression-discontinuity designs* (Appendix A.1–A.2)][calonico2014robust] (not read;
unverified). -/
def biasConstant (n : ℕ) (_hn : 0 < n) (X : Fin n → ℝ)
    (K : ℝ → ℝ) (right : Bool) (p : ℕ) (ν : Fin (p + 1)) (r : ℕ)
    (h : ℝ) (_hh : 0 < h) (_hΓ : IsUnit (gram n X K right p h).det) : ℝ :=
  (ν.val.factorial : ℝ) * dotProduct (unitVector p ν)
    ((gram n X K right p h)⁻¹.mulVec (moment n X K right p r h))

structure BiasCorrectionAvailable (n : ℕ) (X Y : Fin n → ℝ) (K : ℝ → ℝ)
    (p q : ℕ) (h b : ℝ) : Prop where
  mainFits : ∀ right, FitAvailable n X Y K right p h
  pilotFits : ∀ right, FitAvailable n X Y K right q b
  invertible : ∀ right, IsUnit (gram n X K right p h).det

section BiasCorrection

variable (n : ℕ) (hn : 0 < n) (X Y : Fin n → ℝ) (κ : ℝ) (hκ : 0 < κ) (k : ℝ → ℝ)
  (hk_nonneg : ∀ u ∈ Icc 0 κ, 0 ≤ k u) (hk_bounded : BddAbove (k '' Icc 0 κ))

def correctionBias (p q : ℕ) (hpq : p < q) (h b : ℝ)
    (H : BiasCorrectionAvailable n X Y (kernel κ k) p q h b) : ℝ :=
  let j : Fin (q + 1) := ⟨p + 1, Nat.succ_lt_succ hpq⟩
  (localPolynomialEstimators n hn X Y κ hκ k hk_nonneg hk_bounded true q b
      (H.pilotFits true)).val j *
      biasConstant n hn X (kernel κ k) true p 0 (p + 1) h (H.mainFits true).1
        (H.invertible true) -
    (localPolynomialEstimators n hn X Y κ hκ k hk_nonneg hk_bounded false q b
      (H.pilotFits false)).val j *
      biasConstant n hn X (kernel κ k) false p 0 (p + 1) h (H.mainFits false).1
        (H.invertible false)

/-- **Bias-corrected regression-discontinuity estimator.** For $n > 0$ real data pairs
$(X_i, Y_i)$, fix $\kappa > 0$ and a function $k$ bounded and nonnegative on $[0, \kappa]$, extend
$k$ by zero, and set $K(u) = k(|u|)$ and $K_h(u) = K(u / h) / h$ for a bandwidth $h > 0$. Let
$\hat\beta_{\pm,m}(h)$ be the $m$-th order local polynomial least-squares coefficients from the
right ($+$) or from the left ($-$) of the cutoff $0$ (`localPolynomialEstimators`),
$\hat\tau_{0,p}(h)$ the local polynomial RD estimator (`rdEstimate`) and $B_{\pm,0,p,p+1}(h)$ the
bias constants (`biasConstant`). For orders $p < q$, a main bandwidth $h$ and a pilot bandwidth
$b$, when the fits of order $p$ with bandwidth $h$ and of order $q$ with bandwidth $b$ have unique
minimizers on both sides and $\Gamma_{+,p}(h)$ and $\Gamma_{-,p}(h)$ are invertible, the
bias-corrected estimator is

$$\hat\tau^{\mathrm{bc}}_{0,p,q}(h, b) = \hat\tau_{0,p}(h) - h^{p + 1} \Bigl[
\bigl(e_{p+1}' \hat\beta_{+,q}(b)\bigr) B_{+,0,p,p+1}(h) -
\bigl(e_{p+1}' \hat\beta_{-,q}(b)\bigr) B_{-,0,p,p+1}(h) \Bigr],$$

where $e_{p+1}' \hat\beta_{\pm,q}(b)$ is the entry of $\hat\beta_{\pm,q}(b) \in \mathbb{R}^{q+1}$
at index $p + 1$, counting from $0$: the coefficient of $x^{p+1}$. The proof `H` holds the
uniqueness of the minimizers, $h > 0$, $b > 0$ and the invertibility.

Source: [S. Calonico, M. D. Cattaneo and R. Titiunik, *Robust nonparametric confidence intervals
for regression-discontinuity designs* (Section 2 and Appendix A.1–A.2)][calonico2014robust]
(not read; unverified). -/
def biasCorrectedEstimate (p q : ℕ) (hpq : p < q) (h b : ℝ)
    (H : BiasCorrectionAvailable n X Y (kernel κ k) p q h b) : ℝ :=
  rdEstimate n hn X Y κ hκ k hk_nonneg hk_bounded p 0 h H.mainFits -
    h ^ (p + 1) * correctionBias n hn X Y κ hκ k hk_nonneg hk_bounded p q hpq h b H

def sharpRDBias (h b : ℝ) (H : BiasCorrectionAvailable n X Y (kernel κ k) 1 2 h b) : ℝ :=
  correctionBias n hn X Y κ hκ k hk_nonneg hk_bounded 1 2 (by decide) h b H

/-- **Bias-corrected sharp regression-discontinuity estimator.** For $n > 0$ real data pairs
$(X_i, Y_i)$, fix $\kappa > 0$ and a function $k$ bounded and nonnegative on $[0, \kappa]$, extend
$k$ by zero, and set $K(u) = k(|u|)$ and $K_h(u) = K(u / h) / h$ for a bandwidth $h > 0$. With a
main bandwidth $h$ and a pilot bandwidth $b$, when the local-linear fits with bandwidth $h$ and
the local-quadratic fits with bandwidth $b$ have unique minimizers on both sides of the cutoff $0$
and $\Gamma_{+,1}(h)$ and $\Gamma_{-,1}(h)$ are invertible, the bias-corrected sharp RD estimator
is

$$\hat\tau^{\mathrm{bc}}_{\mathrm{SRD}}(h, b) =
\hat\tau_{\mathrm{SRD}}(h) - h^2 \hat B_{\mathrm{SRD}}(h, b),$$

where $\hat\tau_{\mathrm{SRD}}(h)$ is the sharp RD estimator (`sharpRDEstimate`) and

$$\hat B_{\mathrm{SRD}}(h, b) = \bigl(e_2' \hat\beta_{+,2}(b)\bigr) B_{+,0,1,2}(h) -
\bigl(e_2' \hat\beta_{-,2}(b)\bigr) B_{-,0,1,2}(h),$$

with $e_2' \hat\beta_{\pm,2}(b)$ the coefficient of $x^2$ in the local-quadratic fit
(`localPolynomialEstimators`) and $B_{\pm,0,1,2}(h)$ the bias constants of the local-linear fit
(`biasConstant`). It is the bias-corrected estimator $\hat\tau^{\mathrm{bc}}_{0,1,2}(h, b)$
(`biasCorrectedEstimate`).

Source: [S. Calonico, M. D. Cattaneo and R. Titiunik, *Robust nonparametric confidence intervals
for regression-discontinuity designs* (Section 2)][calonico2014robust] (not read;
unverified). -/
def sharpRDBiasCorrectedEstimate (h b : ℝ)
    (H : BiasCorrectionAvailable n X Y (kernel κ k) 1 2 h b) : ℝ :=
  sharpRDEstimate n hn X Y κ hκ k hk_nonneg hk_bounded h H.mainFits -
    h ^ 2 * sharpRDBias n hn X Y κ hκ k hk_nonneg hk_bounded h b H

end BiasCorrection

-- The docstrings of `biasConstant`, `biasCorrectedEstimate` and `sharpRDBiasCorrectedEstimate`
-- describe these declarations.
attribute [nolint docBlame] BiasCorrectionAvailable BiasCorrectionAvailable.mainFits
  BiasCorrectionAvailable.pilotFits BiasCorrectionAvailable.invertible correctionBias sharpRDBias

/-- **Jump of the regression function at a regression-discontinuity cutoff.** On a finite measure
space, let $X$ be a measurable real running variable with cutoff $0$, let $Y_0$ and $Y_1$ be
integrable potential outcomes, and let $m_0$ and $m_1$ be versions of the conditional expectations
$x \mapsto \mathbb{E}[Y_0 \mid X = x]$ and $x \mapsto \mathbb{E}[Y_1 \mid X = x]$ that are
continuous at $0$. Suppose that $X$ falls in $(0, \varepsilon)$ and in $(-\varepsilon, 0)$ with
nonzero measure for every $\varepsilon > 0$. Let $r$ be a version of the regression function
$x \mapsto \mathbb{E}[Y \mid X = x]$ of the observed outcome $Y$, equal to $Y_1$ where $X \ge 0$
and to $Y_0$ where $X < 0$, with right limit $L_r$ and left limit $L_l$ at $0$. The jump

$$\tau_{\mathrm{SRD}} = L_r - L_l$$

of $r$ at the cutoff comes with the identity $\tau_{\mathrm{SRD}} = m_1(0) - m_0(0)$, the average
treatment effect at the cutoff
(`MathlibExt.Probability.Statistics.RegressionDiscontinuity.sharpRD_identification`).

Source: [S. Calonico, M. D. Cattaneo and R. Titiunik, *Robust nonparametric confidence intervals
for regression-discontinuity designs* (Section 2)][calonico2014robust] (not read;
unverified). -/
def sharpRDTarget {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {Y₀ Y₁ : Ω → ℝ}
    (hY₀ : Integrable Y₀ μ) (hY₁ : Integrable Y₁ μ) {m₀ m₁ : ℝ → ℝ}
    (h₀ : μ[Y₀ | MeasurableSpace.comap X inferInstance] =ᵐ[μ] m₀ ∘ X)
    (h₁ : μ[Y₁ | MeasurableSpace.comap X inferInstance] =ᵐ[μ] m₁ ∘ X)
    (hc₀ : ContinuousAt m₀ 0) (hc₁ : ContinuousAt m₁ 0)
    (hsuppR : ∀ ε > 0, μ (X ⁻¹' Ioo 0 ε) ≠ 0)
    (hsuppL : ∀ ε > 0, μ (X ⁻¹' Ioo (-ε) 0) ≠ 0) {r : ℝ → ℝ}
    (hver : μ[MathlibExt.Probability.Causality.observed (X ⁻¹' Ici 0) Y₀ Y₁ |
      MeasurableSpace.comap X inferInstance] =ᵐ[μ] r ∘ X)
    {Lr Ll : ℝ} (hLr : Tendsto r (𝓝[>] 0) (𝓝 Lr)) (hLl : Tendsto r (𝓝[<] 0) (𝓝 Ll)) :
    {τ : ℝ // τ = m₁ 0 - m₀ 0} :=
  ⟨Lr - Ll, MathlibExt.Probability.Statistics.RegressionDiscontinuity.sharpRD_identification
    hX hY₀ hY₁ h₀ h₁ hc₀ hc₁ (by simpa using hsuppR) (by simpa using hsuppL)
    hver hLr hLl⟩

end WantedExt.Economics.LocalPolynomialRegressionDiscontinuityWanted
