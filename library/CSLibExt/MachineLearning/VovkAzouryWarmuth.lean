/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.LinearBandit.EllipticalPotential
public import CSLibExt.MachineLearning.OnlineNewtonPotential
import Mathlib.Algebra.Order.Star.Real

/-!
# The Vovk–Azoury–Warmuth forecaster

Online linear regression with the square loss: in round `t` a forecaster sees a vector
`x t ∈ ℝ^d`, predicts a real number `p t`, then sees the target `y t` and pays `(p t - y t)²`.
For `λ > 0` let `A t = λ I + ∑_{s<t} x s x sᵀ` and `b t = ∑_{s<t} y s • x s`. The
Vovk–Azoury–Warmuth forecaster predicts `p t = x tᵀ (A (t + 1))⁻¹ b t`: ridge regression on the
past data, except that the current vector `x t` already enters the matrix.

## Main statements

* `forecast`: the forecast `x tᵀ (A (t + 1))⁻¹ b t`.
* `sum_sq_forecast_sub_add_eq`: for every comparator `u` and every horizon `T`, with
  `w = (A T)⁻¹ b T`, the identity
  `∑_{t<T} (p t - y t)² + ∑_{t<T} (p t)² x tᵀ (A t)⁻¹ x t + (u - w)ᵀ A T (u - w)`
  `= λ ‖u‖² + ∑_{t<T} (uᵀ x t - y t)² + ∑_{t<T} (y t)² x tᵀ (A (t + 1))⁻¹ x t`, and the loss bound
  obtained by dropping the two nonnegative terms on the left.
* `regret_le`: if `(y t)² ≤ Y²` for `t < T`, the regret against `u` is at most
  `λ ‖u‖² + Y² log (det (A T) / λ^d)`; if moreover `‖x t‖² ≤ X²` for `t < T`, it is at most
  `λ ‖u‖² + Y² d log (1 + T X² / (λ d))`.

## Implementation notes

The proof follows the quantity `m t = ∑_{s<t} (y s)² - b tᵀ (A t)⁻¹ b t`. Completing the square
gives `λ ‖u‖² + ∑_{t<T} (uᵀ x t - y t)² = m T + (u - w)ᵀ A T (u - w)`. For one round, write `b`
for `b t` and `w' = (A (t + 1))⁻¹ b`, so that `p t = x tᵀ w'` and `b = A t w' + p t • x t`;
expanding `bᵀ (A t)⁻¹ b` gives `bᵀ (A t)⁻¹ b - bᵀ w' = (p t)² (1 + x tᵀ (A t)⁻¹ x t)`, which is
the identity `(p t - y t)² + (p t)² x tᵀ (A t)⁻¹ x t`
`= m (t + 1) - m t + (y t)² x tᵀ (A (t + 1))⁻¹ x t`.
Summing over the rounds proves the loss identity; no Sherman–Morrison formula is needed. The
matrix `A t` is `ellipticalGram (λ • 1) x t`. The sum of the quadratic forms
`x tᵀ (A (t + 1))⁻¹ x t` is bounded by the log-determinant ratio of Online Newton Step
(`OnlineNewtonStep.logDetPotential`), and that ratio by the linear-bandit determinant bound
`log_det_ellipticalGram_ratio_le`.

## References

* V. Vovk, *Competitive On-line Statistics*, International Statistical Review, 2001 (not read;
  unverified).
* K. S. Azoury and M. K. Warmuth, *Relative Loss Bounds for On-Line Density Estimation with the
  Exponential Family of Distributions*, Machine Learning, 2001 (not read; unverified).
* N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press,
  2006 (not read; unverified).
-/

@[expose] public section

open scoped Matrix
open Matrix Finset

namespace Cslib.MachineLearning.VovkAzouryWarmuth

open LinearBandit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/- Completing the square: for a positive definite `A`, with `w = A⁻¹ b`,
`(u - w)ᵀ A (u - w) = uᵀ A u - 2 uᵀ b + bᵀ A⁻¹ b`. -/
private theorem sub_dotProduct_mulVec_sub {A : Matrix ι ι ℝ} (hA : A.PosDef) (u b : ι → ℝ) :
    (u - A⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ (u - A⁻¹ *ᵥ b)) =
      u ⬝ᵥ (A *ᵥ u) - 2 * (u ⬝ᵥ b) + b ⬝ᵥ (A⁻¹ *ᵥ b) := by
  set w := A⁻¹ *ᵥ b with hw
  have hAw : A *ᵥ w = b := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit),
      one_mulVec]
  have h1 : w ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ b := by
    rw [hA.isHermitian.isSymm.dotProduct_mulVec_comm, hAw]
  rw [mulVec_sub, hAw, dotProduct_sub, sub_dotProduct, sub_dotProduct, h1, dotProduct_comm w b]
  ring

/- One round: with `A' = A + x xᵀ` for a positive definite `A`,
`bᵀ A⁻¹ b - bᵀ A'⁻¹ b = (xᵀ A'⁻¹ b)² (1 + xᵀ A⁻¹ x)`. -/
private theorem dotProduct_sub_dotProduct_eq {A : Matrix ι ι ℝ} (hA : A.PosDef) (x b : ι → ℝ) :
    b ⬝ᵥ (A⁻¹ *ᵥ b) - b ⬝ᵥ ((A + vecMulVec x x)⁻¹ *ᵥ b) =
      (x ⬝ᵥ ((A + vecMulVec x x)⁻¹ *ᵥ b)) ^ 2 * (1 + x ⬝ᵥ (A⁻¹ *ᵥ x)) := by
  have hA' : (A + vecMulVec x x).PosDef :=
    hA.add_posSemidef (by simpa using posSemidef_vecMulVec_self_star x)
  set w := (A + vecMulVec x x)⁻¹ *ᵥ b with hw
  set p := x ⬝ᵥ w with hp
  set z := A⁻¹ *ᵥ x with hz
  have hunit : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hA'w : (A + vecMulVec x x) *ᵥ w = b := by
    rw [hw, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA'.isUnit), one_mulVec]
  have hb : b = A *ᵥ w + p • x := by
    rw [← hA'w, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  have hAz : A *ᵥ z = x := by
    rw [hz, mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
  -- `A⁻¹ b = w + p z` and `bᵀ z = p (1 + xᵀ z)`
  have hinvb : A⁻¹ *ᵥ b = w + p • z := by
    rw [hb, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec, mulVec_smul]
  have hbz : b ⬝ᵥ z = p + p * (x ⬝ᵥ z) := by
    have h1 : (A *ᵥ w) ⬝ᵥ z = p := by
      rw [dotProduct_comm, hA.isHermitian.isSymm.dotProduct_mulVec_comm, hAz, hp,
        dotProduct_comm]
    rw [hb, add_dotProduct, h1, smul_dotProduct, smul_eq_mul]
  rw [hinvb, dotProduct_add, dotProduct_smul, smul_eq_mul, hbz]
  ring

/-- **The Vovk–Azoury–Warmuth forecast.** Let $\lambda$ be a real number, let
$x_0, x_1, \ldots \in \mathbb{R}^d$ be vectors and $y_0, y_1, \ldots$ real numbers, numbered from
$0$, and put

$$A_t = \lambda I + \sum_{s < t} x_s x_s^{\mathsf T}, \qquad b_t = \sum_{s < t} y_s x_s.$$

The forecast of round $t$ is

$$p_t = x_t^{\mathsf T} A_{t+1}^{-1} b_t,$$

where $A_{t+1}^{-1}$ is the inverse of $A_{t+1}$, taken to be $0$ when $A_{t+1}$ is singular. It
uses the vector $x_t$ of round $t$ but none of the targets $y_s$ with $s \ge t$.

Source: introduced here. Background: V. Vovk, *Competitive On-line Statistics*, International
Statistical Review, 2001 (not read; unverified); K. S. Azoury and M. K. Warmuth, *Relative Loss
Bounds for On-Line Density Estimation with the Exponential Family of Distributions*, Machine
Learning, 2001 (not read; unverified). -/
noncomputable def forecast (lam : ℝ) (x : ℕ → ι → ℝ) (y : ℕ → ℝ) (t : ℕ) : ℝ :=
  x t ⬝ᵥ ((ellipticalGram (lam • (1 : Matrix ι ι ℝ)) x (t + 1))⁻¹ *ᵥ
    ∑ s ∈ range t, y s • x s)

/-- **Loss identity of the Vovk–Azoury–Warmuth forecaster.** Let $\lambda > 0$, let
$x_0, x_1, \ldots \in \mathbb{R}^d$ be vectors and $y_0, y_1, \ldots$ real numbers, numbered from
$0$, let $A_t = \lambda I + \sum_{s < t} x_s x_s^{\mathsf T}$ and
$b_t = \sum_{s < t} y_s x_s$, and let $p_t = x_t^{\mathsf T} A_{t+1}^{-1} b_t$ be the forecast of
round $t$. For a number of rounds $T$, let $w_T = A_T^{-1} b_T$ be the ridge estimate after $T$
rounds. Then for every $u \in \mathbb{R}^d$,

$$\sum_{t < T} (p_t - y_t)^2 + \sum_{t < T} p_t^2 \, x_t^{\mathsf T} A_t^{-1} x_t
  + (u - w_T)^{\mathsf T} A_T (u - w_T)
  = \lambda \lVert u \rVert^2 + \sum_{t < T} (u^{\mathsf T} x_t - y_t)^2
  + \sum_{t < T} y_t^2 \, x_t^{\mathsf T} A_{t+1}^{-1} x_t,$$

where $\lVert u \rVert$ is the Euclidean norm. Since the second and third terms on the left are
nonnegative,

$$\sum_{t < T} (p_t - y_t)^2 \le \lambda \lVert u \rVert^2
  + \sum_{t < T} (u^{\mathsf T} x_t - y_t)^2
  + \sum_{t < T} y_t^2 \, x_t^{\mathsf T} A_{t+1}^{-1} x_t.$$

Source: derived here. Background: V. Vovk, *Competitive On-line Statistics*, International
Statistical Review, 2001 (not read; unverified); K. S. Azoury and M. K. Warmuth, *Relative Loss
Bounds for On-Line Density Estimation with the Exponential Family of Distributions*, Machine
Learning, 2001 (not read; unverified); N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and
Games*, Cambridge University Press, 2006 (not read; unverified). -/
theorem sum_sq_forecast_sub_add_eq {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ) (y : ℕ → ℝ)
    (T : ℕ) (u : ι → ℝ) :
    let A := ellipticalGram (lam • (1 : Matrix ι ι ℝ)) x
    let w := (A T)⁻¹ *ᵥ ∑ s ∈ range T, y s • x s
    ∑ t ∈ range T, (forecast lam x y t - y t) ^ 2 +
        ∑ t ∈ range T, forecast lam x y t ^ 2 * (x t ⬝ᵥ ((A t)⁻¹ *ᵥ x t)) +
        (u - w) ⬝ᵥ (A T *ᵥ (u - w)) =
      lam * (u ⬝ᵥ u) + ∑ t ∈ range T, (u ⬝ᵥ x t - y t) ^ 2 +
        ∑ t ∈ range T, y t ^ 2 * (x t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ x t)) ∧
    ∑ t ∈ range T, (forecast lam x y t - y t) ^ 2 ≤
      lam * (u ⬝ᵥ u) + ∑ t ∈ range T, (u ⬝ᵥ x t - y t) ^ 2 +
        ∑ t ∈ range T, y t ^ 2 * (x t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ x t)) := by
  intro A w
  set b : ℕ → ι → ℝ := fun t => ∑ s ∈ range t, y s • x s with hbdef
  have hA : ∀ t, (A t).PosDef := ellipticalGram_posDef (PosDef.one.smul hlam) x
  set m : ℕ → ℝ := fun t => ∑ s ∈ range t, y s ^ 2 - b t ⬝ᵥ ((A t)⁻¹ *ᵥ b t) with hm
  -- One round.
  have hstep : ∀ t, (forecast lam x y t - y t) ^ 2 +
      forecast lam x y t ^ 2 * (x t ⬝ᵥ ((A t)⁻¹ *ᵥ x t)) =
      m (t + 1) - m t + y t ^ 2 * (x t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ x t)) := by
    intro t
    have hsucc : A (t + 1) = A t + vecMulVec (x t) (x t) := ellipticalGram_succ _ x t
    have hb : b (t + 1) = b t + y t • x t := by simp only [hbdef, sum_range_succ]
    have key := dotProduct_sub_dotProduct_eq (hA t) (x t) (b t)
    rw [← hsucc] at key
    have hS : ((A (t + 1))⁻¹).IsSymm := (hA (t + 1)).inv.isHermitian.isSymm
    have hexp : b (t + 1) ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ b (t + 1)) =
        b t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ b t) + 2 * y t * (x t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ b t)) +
          y t ^ 2 * (x t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ x t)) := by
      simp only [hb, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul]
      rw [hS.dotProduct_mulVec_comm (x := b t) (y := x t)]
      ring
    have hfc : forecast lam x y t = x t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ b t) := rfl
    simp only [hm, sum_range_succ, hexp, hfc]
    linear_combination -key
  -- Completing the square at the last round.
  have hlast : lam * (u ⬝ᵥ u) + ∑ t ∈ range T, (u ⬝ᵥ x t - y t) ^ 2 =
      m T + (u - w) ⬝ᵥ (A T *ᵥ (u - w)) := by
    have hAu : u ⬝ᵥ (A T *ᵥ u) = lam * (u ⬝ᵥ u) + ∑ t ∈ range T, (u ⬝ᵥ x t) ^ 2 := by
      simp only [A, ellipticalGram, add_mulVec, sum_mulVec, dotProduct_add, dotProduct_sum,
        smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec,
        op_smul_eq_smul, dotProduct_comm (x _) u, sq]
    have hub : u ⬝ᵥ b T = ∑ t ∈ range T, y t * (u ⬝ᵥ x t) := by
      simp only [hbdef, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    have hexpand : ∑ t ∈ range T, (u ⬝ᵥ x t - y t) ^ 2 =
        ∑ t ∈ range T, (u ⬝ᵥ x t) ^ 2 - 2 * ∑ t ∈ range T, y t * (u ⬝ᵥ x t) +
          ∑ t ∈ range T, y t ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun t _ => by ring
    rw [show w = (A T)⁻¹ *ᵥ b T from rfl, sub_dotProduct_mulVec_sub (hA T), hAu, hub, hexpand]
    simp only [hm]
    ring
  -- Summing the rounds.
  have hm0 : m 0 = 0 := by simp [hm, hbdef]
  have hsum : ∑ t ∈ range T, (forecast lam x y t - y t) ^ 2 +
      ∑ t ∈ range T, forecast lam x y t ^ 2 * (x t ⬝ᵥ ((A t)⁻¹ *ᵥ x t)) =
      m T - m 0 + ∑ t ∈ range T, y t ^ 2 * (x t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ x t)) := by
    rw [← sum_add_distrib, ← sum_range_sub m T, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => hstep t
  have hid := (by linear_combination hsum - hlast - hm0 :
    ∑ t ∈ range T, (forecast lam x y t - y t) ^ 2 +
        ∑ t ∈ range T, forecast lam x y t ^ 2 * (x t ⬝ᵥ ((A t)⁻¹ *ᵥ x t)) +
        (u - w) ⬝ᵥ (A T *ᵥ (u - w)) =
      lam * (u ⬝ᵥ u) + ∑ t ∈ range T, (u ⬝ᵥ x t - y t) ^ 2 +
        ∑ t ∈ range T, y t ^ 2 * (x t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ x t)))
  refine ⟨hid, ?_⟩
  have h1 : 0 ≤ ∑ t ∈ range T, forecast lam x y t ^ 2 * (x t ⬝ᵥ ((A t)⁻¹ *ᵥ x t)) :=
    sum_nonneg fun t _ => mul_nonneg (sq_nonneg _) (by
      simpa using (hA t).inv.posSemidef.dotProduct_mulVec_nonneg (x t))
  have h2 : 0 ≤ (u - w) ⬝ᵥ (A T *ᵥ (u - w)) := by
    simpa using (hA T).posSemidef.dotProduct_mulVec_nonneg (u - w)
  linarith

/- `log det A_T - log det A_0 ≤ d log (1 + T X² / (λ d))` for `A_0 = λ I`. -/
private theorem log_det_ratio_le {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ) (T : ℕ) {X : ℝ}
    (hx : ∀ t < T, x t ⬝ᵥ x t ≤ X ^ 2) :
    Real.log ((ellipticalGram (lam • (1 : Matrix ι ι ℝ)) x T).det /
        (ellipticalGram (lam • (1 : Matrix ι ι ℝ)) x 0).det) ≤
      Fintype.card ι * Real.log (1 + T * X ^ 2 / (lam * Fintype.card ι)) := by
  have hV : (lam • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul hlam
  rw [ellipticalGram_zero]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hd
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp [Matrix.det_isEmpty]
  have h := log_det_ellipticalGram_ratio_le hV x T hx hd
  set d : ℝ := (Fintype.card ι : ℝ) with hd_def
  have hd0 : 0 < d := Nat.cast_pos.mpr hd
  have htr : (lam • (1 : Matrix ι ι ℝ)).trace = lam * d := by
    rw [trace_smul, trace_one, smul_eq_mul]
  have hdet : (lam • (1 : Matrix ι ι ℝ)).det ^ d⁻¹ = lam := by
    rw [det_smul, det_one, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le,
      mul_inv_cancel₀ hd0.ne', Real.rpow_one]
  rw [htr, hdet] at h
  have harg : (lam * d + T * X ^ 2) / (d * lam) = 1 + T * X ^ 2 / (lam * d) := by
    field_simp
  rwa [harg] at h

/-- **Regret of the Vovk–Azoury–Warmuth forecaster.** Let $\lambda > 0$, let $d$ be the
dimension, let $x_0, x_1, \ldots \in \mathbb{R}^d$ be vectors and $y_0, y_1, \ldots$ real numbers,
numbered from $0$, let $A_t = \lambda I + \sum_{s < t} x_s x_s^{\mathsf T}$ and
$b_t = \sum_{s < t} y_s x_s$, and let $p_t = x_t^{\mathsf T} A_{t+1}^{-1} b_t$ be the forecast of
round $t$. Let $T$ be a number of rounds and $Y$ a real number with $y_t^2 \le Y^2$ for every
$t < T$. For $u \in \mathbb{R}^d$, let
$R_T(u) = \sum_{t < T} (p_t - y_t)^2 - \sum_{t < T} (u^{\mathsf T} x_t - y_t)^2$ be the regret
against $u$, and let $\lVert \cdot \rVert$ be the Euclidean norm. Then for every $u$:

1. $R_T(u) \le \lambda \lVert u \rVert^2 + Y^2 \log\big(\det A_T / \lambda^d\big)$, with no
   condition on the vectors;
2. if moreover $X$ is a real number with $\lVert x_t \rVert^2 \le X^2$ for every $t < T$, then
   $R_T(u) \le \lambda \lVert u \rVert^2 + Y^2 d \log\big(1 + T X^2 / (\lambda d)\big)$, where the
   last term is $0$ when $d = 0$.

Source: derived here. Background: V. Vovk, *Competitive On-line Statistics*, International
Statistical Review, 2001 (not read; unverified); K. S. Azoury and M. K. Warmuth, *Relative Loss
Bounds for On-Line Density Estimation with the Exponential Family of Distributions*, Machine
Learning, 2001 (not read; unverified); N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and
Games*, Cambridge University Press, 2006 (not read; unverified). -/
theorem regret_le {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ) (y : ℕ → ℝ) (T : ℕ) (u : ι → ℝ)
    {Y : ℝ} (hy : ∀ t < T, y t ^ 2 ≤ Y ^ 2) :
    ∑ t ∈ range T, (forecast lam x y t - y t) ^ 2 - ∑ t ∈ range T, (u ⬝ᵥ x t - y t) ^ 2 ≤
      lam * (u ⬝ᵥ u) + Y ^ 2 * Real.log
        ((ellipticalGram (lam • (1 : Matrix ι ι ℝ)) x T).det / lam ^ Fintype.card ι) ∧
    ∀ X : ℝ, (∀ t < T, x t ⬝ᵥ x t ≤ X ^ 2) →
      ∑ t ∈ range T, (forecast lam x y t - y t) ^ 2 - ∑ t ∈ range T, (u ⬝ᵥ x t - y t) ^ 2 ≤
        lam * (u ⬝ᵥ u) +
          Y ^ 2 * Fintype.card ι * Real.log (1 + T * X ^ 2 / (lam * Fintype.card ι)) := by
  set A := ellipticalGram (lam • (1 : Matrix ι ι ℝ)) x with hAdef
  have hV : (lam • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul hlam
  have hk : ∀ t, 0 ≤ x t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ x t) := fun t => by
    simpa using (ellipticalGram_posDef hV x (t + 1)).inv.posSemidef.dotProduct_mulVec_nonneg
      (x t)
  have hloss := (sum_sq_forecast_sub_add_eq hlam x y T u).2
  have hY : ∑ t ∈ range T, y t ^ 2 * (x t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ x t)) ≤
      Y ^ 2 * ∑ t ∈ range T, x t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ x t) := by
    rw [mul_sum]
    exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hy t (mem_range.mp ht)) (hk t)
  -- The sum of the quadratic forms is at most `log (det A_T / det A_0)`, for any vectors.
  have hdot : ∀ t, 0 ≤ x t ⬝ᵥ x t := fun t => by simpa using dotProduct_star_self_nonneg (x t)
  have hg : ∀ t < T, Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt (∑ s ∈ range T, x s ⬝ᵥ x s) :=
    fun t ht => Real.sqrt_le_sqrt (single_le_sum (fun s _ => hdot s) (mem_range.2 ht))
  obtain ⟨hpot, -⟩ := OnlineNewtonStep.logDetPotential lam hlam x T _ hg
  have hR : ∀ L, ∑ t ∈ range T, x t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ x t) ≤ L →
      ∑ t ∈ range T, (forecast lam x y t - y t) ^ 2 - ∑ t ∈ range T, (u ⬝ᵥ x t - y t) ^ 2 ≤
        lam * (u ⬝ᵥ u) + Y ^ 2 * L := fun L hL => by
    nlinarith [mul_le_mul_of_nonneg_left hL (sq_nonneg Y)]
  have h0 : (A 0).det = lam ^ Fintype.card ι := by
    rw [hAdef, ellipticalGram_zero, det_smul, det_one, mul_one]
  refine ⟨hR _ (hpot.trans_eq (by rw [h0])), fun X hx => ?_⟩
  rw [mul_assoc]
  exact hR _ (hpot.trans (log_det_ratio_le hlam x T hx))

end Cslib.MachineLearning.VovkAzouryWarmuth
