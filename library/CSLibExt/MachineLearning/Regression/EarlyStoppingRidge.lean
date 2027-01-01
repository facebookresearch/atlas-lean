/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquares
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import MathlibExt.Probability.Statistics.LinearModel.ResidualVarianceUnbiased
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Early stopping against ridge regression for least squares with orthogonal columns

Is stopping gradient descent early the same as ridge regression? For least squares with a fixed
design whose columns are orthogonal and nonzero and uncorrelated noises of mean $0$ and variance
$\sigma^2$, gradient flow (gradient descent in continuous time) from $0$ stopped at a time $t > 0$
has a mean squared error at most $1.69$ times that of ridge regression with the penalty
$\lambda = 1/t$, on the coefficients and on the predictions at the design, for every true parameter.
In one direction the bound $(1 - e^{-x})^2 \le 1.69\,(x/(1 + x))^2$ on the noise term fails with
$1.685$ in place of $1.69$ at $x = 9/5$, and for every real $M$ some $t > 0$ has
$M e^{-2t} < 1/(1 + t)^2$: without noise, in one direction with $g = 1$ and a unit coefficient, the
error of ridge regression then exceeds $M$ times that of early stopping.

Throughout, $X$ is a real matrix with $m$ rows and columns indexed by a finite set, with
$X^\top X = \mathrm{diag}(g)$ and $g_i > 0$; $\beta$ is the true parameter; the noises
$\varepsilon \in \mathbb{R}^m$ have, under a probability measure, means $0$ and
$E[\varepsilon_k \varepsilon_l] = \sigma^2$ for $k = l$ and $0$ otherwise; the labels are
$y = X\beta + \varepsilon$; the gradient flow $b(t)$ of $\frac12 \|y - Xb\|^2$ starts at $b(0) = 0$
and satisfies $b'(s) = X^\top(y - Xb(s))$ for $s \ge 0$; and the ridge estimate with the penalty
$\lambda > 0$ is $(X^\top X + \lambda I)^{-1} X^\top y$.

* `one_direction`: for every $x \ge 0$, $e^{-2x} \le 1/(1 + x)^2$ and
  $(1 - e^{-x})^2 \le 1.69\,(x/(1 + x))^2$.
* `one_direction_sharp`: at $x = 9/5$, $(1 - e^{-x})^2 > 1.685\,(x/(1 + x))^2$.
* `ridge_not_dominated`: for every real $M$ there is $t > 0$ with $M e^{-2t} < 1/(1 + t)^2$.
* `early_stopping_le_ridge`: for a design with $X^\top X = \mathrm{diag}(g)$ and $g_i > 0$,
  uncorrelated noises of mean $0$ and variance $\sigma^2$, the gradient flow $b$ from $0$ and every
  $t > 0$, the mean squared errors of $b(t)$ and of the ridge estimate with $\lambda = 1/t$ are
  $\sum_i (e^{-2 g_i t} \beta_i^2 + (\sigma^2/g_i)(1 - e^{-g_i t})^2)$ and
  $\sum_i (\beta_i^2/(1 + g_i t)^2 + (\sigma^2/g_i)(g_i t/(1 + g_i t))^2)$, the first is at most
  $1.69$ times the second, and so are their errors of prediction at the design.

**Reading.** In the two formulas of the last theorem, with $x = g_i t$ in the direction $i$, the
first theorem compares $e^{-2x}$ with $1/(1 + x)^2$ and $(1 - e^{-x})^2$ with $(x/(1 + x))^2$. By
the last theorem with one direction, $g = 1$ and $\sigma = 0$, the ratio of the error of ridge to
that of early stopping is $e^{2t}/(1 + t)^2$: at $t = 5$ it exceeds $600$.

## References

* A. Ali, J. Z. Kolter and R. J. Tibshirani, *A continuous-time view of early stopping for least
  squares regression*, Proceedings of the 22nd International Conference on Artificial Intelligence
  and Statistics (AISTATS), PMLR 89 (2019).
-/

@[expose] public section

namespace Cslib.MachineLearning.EarlyStoppingRidge

open Finset Real Matrix MeasureTheory Cslib.MachineLearning.LeastSquares
open MathlibExt.Probability.Statistics

/-! ### One direction -/

-- `e^(1.77) ≤ 5.9`.
private lemma exp_177_le : exp (177 / 100 : ℝ) ≤ 59 / 10 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_bound' (x := (77 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 5)
    (by norm_num)
  have h2' : exp (77 / 100 : ℝ) ≤ 216 / 100 := by
    refine h2.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have he : exp (177 / 100 : ℝ) = exp 1 * exp (77 / 100) := by
    rw [← Real.exp_add]
    norm_num
  rw [he]
  have := exp_pos (77 / 100 : ℝ)
  nlinarith

-- On `[0, 1]`: `e^(-x) (1 + x) ≥ 1 - 3x/10`.
private lemma key_small {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - 3 / 10 * x ≤ exp (-x) * (1 + x) := by
  have hb := Real.exp_bound' hx0 hx1 (n := 3) (by norm_num)
  have hP : exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 * 4 / 18 := by
    refine hb.trans (le_of_eq ?_)
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  have hpoly : (1 - 3 / 10 * x) * (1 + x + x ^ 2 / 2 + x ^ 3 * 4 / 18) ≤ 1 + x := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx1),
      mul_nonneg (mul_nonneg hx0 hx0) (sub_nonneg.2 hx1), mul_nonneg (mul_nonneg hx0 hx0) hx0]
  have hpos : 0 ≤ 1 - 3 / 10 * x := by linarith
  have h1 : (1 - 3 / 10 * x) * exp x ≤ 1 + x :=
    (mul_le_mul_of_nonneg_left hP hpos).trans hpoly
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos x)]
  exact h1

-- The tangent line at `a ≥ 1` of `G(x) = e^(-x) (1 + x)`, a lower bound for `x ≥ 1`.
private lemma tangent {a x : ℝ} (ha : 1 ≤ a) (hx : 1 ≤ x) :
    exp (-a) * (1 + a + a ^ 2 - a * x) ≤ exp (-x) * (1 + x) := by
  rcases le_total x a with hxa | hax
  · -- below `a`: a quadratic lower bound of `e^(a - x)`
    have hq := Real.quadratic_le_exp_of_nonneg (sub_nonneg.2 hxa)
    have hsplit : exp (-x) = exp (-a) * exp (a - x) := by rw [← Real.exp_add]; ring_nf
    rw [hsplit, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have h1 : (1 + (a - x) + (a - x) ^ 2 / 2) * (1 + x) ≤ exp (a - x) * (1 + x) :=
      mul_le_mul_of_nonneg_right hq (by linarith)
    have h2 : 1 + a + a ^ 2 - a * x ≤ (1 + (a - x) + (a - x) ^ 2 / 2) * (1 + x) := by
      nlinarith [mul_nonneg (sq_nonneg (a - x)) (sub_nonneg.2 hx)]
    exact h2.trans h1
  · -- above `a`: the difference has a nonnegative derivative
    let φ : ℝ → ℝ := fun y => exp (-y) * (1 + y) - exp (-a) * (1 + a + a ^ 2 - a * y)
    have hderiv : ∀ y, HasDerivAt φ (-(y * exp (-y)) + a * exp (-a)) y := by
      intro y
      have h1 : HasDerivAt (fun y => exp (-y)) (exp (-y) * (-1)) y := (hasDerivAt_neg y).exp
      have h := (h1.mul ((hasDerivAt_id y).const_add 1)).sub
        ((((hasDerivAt_id y).const_mul a).const_sub (1 + a + a ^ 2)).const_mul (exp (-a)))
      exact h.congr_deriv (by simp only [id]; ring)
    have hmono : MonotoneOn φ (Set.Ici a) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
        (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
        (fun y _ => (hderiv y).hasDerivWithinAt) (fun y hy => ?_)
      rw [interior_Ici] at hy
      have hy' : a < y := hy
      -- `y e^(-y) ≤ a e^(-a)` since `a e^(y - a) ≥ a (1 + (y - a)) ≥ y`
      have he := Real.add_one_le_exp (y - a)
      have hsplit : exp (-a) = exp (-y) * exp (y - a) := by rw [← Real.exp_add]; ring_nf
      rw [hsplit]
      have hey := exp_pos (-y)
      have hya : y ≤ a * exp (y - a) := by
        nlinarith [mul_le_mul_of_nonneg_left he (by linarith : (0 : ℝ) ≤ a),
          mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hy'.le)]
      nlinarith [mul_nonneg hey.le (sub_nonneg.2 hya)]
    have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hax) hax
    have e1 : φ a = 0 := by simp only [φ]; ring
    have e2 : φ x = exp (-x) * (1 + x) - exp (-a) * (1 + a + a ^ 2 - a * x) := rfl
    linarith

-- For every `x ≥ 0`: `e^(-x) (1 + x) ≥ 1 - 3x/10`.
private lemma key {x : ℝ} (hx : 0 ≤ x) : 1 - 3 / 10 * x ≤ exp (-x) * (1 + x) := by
  rcases le_total x 1 with h1 | h1
  · exact key_small hx h1
  rcases le_total x (10 / 3) with h2 | h2
  · have ht := tangent (a := 177 / 100) (by norm_num) h1
    have hE : 10 / 59 ≤ exp (-(177 / 100 : ℝ)) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
      have := exp_177_le
      linarith
    have hc : 0 ≤ 1 + 177 / 100 + (177 / 100 : ℝ) ^ 2 - 177 / 100 * x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hE hc]
  · have := (exp_pos (-x)).le
    nlinarith

/-- **For every $x \ge 0$, $e^{-2x} \le 1/(1 + x)^2$ and
$(1 - e^{-x})^2 \le 1.69\,(x/(1 + x))^2$.** Let $x \ge 0$. Then
$$
e^{-2x} \le \frac{1}{(1 + x)^2}, \qquad (1 - e^{-x})^2 \le 1.69 \Bigl(\frac{x}{1 + x}\Bigr)^2.
$$
In the formulas of the theorem on the design, with $x = g_i t$, $e^{-2x}$ and $1/(1 + x)^2$ multiply
$\beta_i^2$, and $(1 - e^{-x})^2$ and $(x/(1 + x))^2$ multiply $\sigma^2/g_i$.

Source: in substance in A. Ali, J. Z. Kolter and R. J. Tibshirani, *A continuous-time view of early
stopping for least squares regression*, Proceedings of the 22nd International Conference on
Artificial Intelligence and Statistics (AISTATS), PMLR 89 (2019), with the constant $1.6862$;
written here with $1.69$, and the proof is derived here. -/
theorem one_direction {x : ℝ} (hx : 0 ≤ x) :
    exp (-(2 * x)) ≤ 1 / (1 + x) ^ 2 ∧ (1 - exp (-x)) ^ 2 ≤ 169 / 100 * (x / (1 + x)) ^ 2 := by
  have h1x : 0 < 1 + x := by linarith
  constructor
  · have h := Real.add_one_le_exp x
    have h2 : (1 + x) ^ 2 ≤ exp (2 * x) := by
      rw [show 2 * x = x + x by ring, Real.exp_add]
      nlinarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h2
  · have hk := key hx
    have h0 : 0 ≤ 1 - exp (-x) := by
      have : exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have hle : (1 - exp (-x)) * (1 + x) ≤ 13 / 10 * x := by nlinarith
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have : 0 ≤ (1 - exp (-x)) * (1 + x) := mul_nonneg h0 h1x.le
    nlinarith

/-- **At $x = 9/5$ the ratio of $(1 - e^{-x})^2$ to $(x/(1 + x))^2$ exceeds $1.685$.** For
$x = 9/5$,
$$
1.685 \Bigl(\frac{x}{1 + x}\Bigr)^2 < (1 - e^{-x})^2,
$$
so the constant $1.69$ of the bound on the noise term in the theorem for one direction cannot be
replaced by $1.685$.

Source: derived here, with its proof. -/
theorem one_direction_sharp :
    1685 / 1000 * ((9 / 5 : ℝ) / (1 + 9 / 5)) ^ 2 < (1 - exp (-(9 / 5 : ℝ))) ^ 2 := by
  have hs := Real.sum_le_exp_of_nonneg (x := (9 / 5 : ℝ)) (by norm_num) 9
  have hS : (604898 / 100000 : ℝ) ≤ exp (9 / 5) := by
    refine le_trans ?_ hs
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hE : exp (-(9 / 5 : ℝ)) ≤ 100000 / 604898 := by
    rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith
  have h0 : (0 : ℝ) ≤ 1 - 100000 / 604898 := by norm_num
  have h1 : 1 - 100000 / 604898 ≤ 1 - exp (-(9 / 5 : ℝ)) := by linarith
  have h2 : (1 - 100000 / 604898 : ℝ) ^ 2 ≤ (1 - exp (-(9 / 5 : ℝ))) ^ 2 := pow_le_pow_left₀ h0 h1 2
  refine lt_of_lt_of_le ?_ h2
  norm_num

/-- **For every real $M$ there is a time $t > 0$ at which $1/(1 + t)^2$ exceeds $M e^{-2t}$.** Let
$M$ be real. Then there is $t > 0$ with
$$
M e^{-2t} < \frac{1}{(1 + t)^2}.
$$
With one direction, $g = 1$ and no noise, these are the squared errors of early stopping and of
ridge regression with $\lambda = 1/t$ for a unit coefficient, so no constant bounds the error of
ridge regression by that of early stopping.

Source: in substance in A. Ali, J. Z. Kolter and R. J. Tibshirani, *A continuous-time view of early
stopping for least squares regression*, Proceedings of the 22nd International Conference on
Artificial Intelligence and Statistics (AISTATS), PMLR 89 (2019); the proof is derived here. -/
theorem ridge_not_dominated (M : ℝ) : ∃ t : ℝ, 0 < t ∧ M * exp (-(2 * t)) < 1 / (1 + t) ^ 2 := by
  -- `e^(2t) ≥ (2t)³/6`
  have hcube : ∀ t : ℝ, 0 ≤ t → 4 / 3 * t ^ 3 ≤ exp (2 * t) := fun t ht => by
    have hs := Real.sum_le_exp_of_nonneg (x := 2 * t) (by positivity) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
    push_cast at hs
    nlinarith [sq_nonneg t, mul_nonneg ht (sq_nonneg t)]
  set t : ℝ := max 1 (3 * M + 1) with ht
  have ht1 : 1 ≤ t := le_max_left _ _
  have htM : 3 * M + 1 ≤ t := le_max_right _ _
  refine ⟨t, by linarith, ?_⟩
  have hpos : 0 < (1 + t) ^ 2 := by positivity
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (exp_pos _) hpos, one_mul]
  have h := hcube t (by linarith)
  rcases le_or_gt M 0 with hM | hM
  · nlinarith [exp_pos (2 * t)]
  · nlinarith [mul_le_mul_of_nonneg_left (show (1 + t) ^ 2 ≤ 4 * t ^ 2 by nlinarith) hM.le,
      mul_pos hM (show (0 : ℝ) < t ^ 2 by positivity)]

/-! ### Least squares with orthogonal columns -/

-- A scalar flow `f' = c - g f` from `0`, for times `s ≥ 0`, is `(1 - e^(-g s)) c / g`.
private lemma flow_eq {f : ℝ → ℝ} {c g : ℝ} (hg : 0 < g) (h0 : f 0 = 0)
    (hf : ∀ s, 0 ≤ s → HasDerivAt f (c - g * f s) s) {t : ℝ} (ht : 0 ≤ t) :
    f t = (1 - exp (-(g * t))) * c / g := by
  let u : ℝ → ℝ := fun s => exp (g * s) * f s - (exp (g * s) - 1) * c / g
  have hu : ∀ s, 0 ≤ s → HasDerivAt u 0 s := by
    intro s hs
    have he : HasDerivAt (fun s => exp (g * s)) (exp (g * s) * g) s :=
      ((hasDerivAt_id s).const_mul g).exp.congr_deriv (by simp)
    have h := (he.mul (hf s hs)).sub (((he.sub_const 1).mul_const c).div_const g)
    refine h.congr_deriv ?_
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero (f := u) (a := 0) (b := t)
    (fun s hs => (hu s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hu s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [u, mul_zero, Real.exp_zero, h0, sub_self, zero_mul, zero_div] at hconst
  have hinv : exp (-(g * t)) * exp (g * t) = 1 := by rw [← Real.exp_add]; simp
  have h1 : exp (g * t) * f t = (exp (g * t) - 1) * c / g := by linarith
  calc f t = exp (-(g * t)) * (exp (g * t) * f t) := by rw [← mul_assoc, hinv, one_mul]
    _ = (exp (-(g * t)) * exp (g * t) - exp (-(g * t))) * c / g := by rw [h1]; ring
    _ = (1 - exp (-(g * t))) * c / g := by rw [hinv]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}


omit [Fintype ι] in
-- The noise seen by the coordinate `i`, `(Xᵀ ε)_i`, has mean `0` and second moment `σ² g_i`.
private lemma noise_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Matrix (Fin m) ι ℝ} {g : ι → ℝ} (hXX : Xᵀ * X = diagonal g)
    {σ : ℝ} {ε : Ω → Fin m → ℝ} (hint1 : ∀ k, Integrable (fun ω => ε ω k) μ)
    (hint : ∀ k l, Integrable (fun ω => ε ω k * ε ω l) μ) (hmean : ∀ k, ∫ ω, ε ω k ∂μ = 0)
    (hcov : ∀ k l, ∫ ω, ε ω k * ε ω l ∂μ = if k = l then σ ^ 2 else 0) (i : ι) :
    Integrable (fun ω => (Xᵀ *ᵥ ε ω) i) μ ∧ Integrable (fun ω => (Xᵀ *ᵥ ε ω) i ^ 2) μ ∧
      ∫ ω, (Xᵀ *ᵥ ε ω) i ∂μ = 0 ∧ ∫ ω, (Xᵀ *ᵥ ε ω) i ^ 2 ∂μ = σ ^ 2 * g i := by
  have hZ : ∀ ω, (Xᵀ *ᵥ ε ω) i = ∑ k, X k i * ε ω k := fun ω => by
    simp [mulVec, dotProduct, transpose_apply]
  -- the square of the coordinate is a quadratic form in the noise
  set M : Matrix (Fin m) (Fin m) ℝ := fun k l => X k i * X l i with hM
  have hZ2 : ∀ ω, (Xᵀ *ᵥ ε ω) i ^ 2 = ε ω ⬝ᵥ (M *ᵥ ε ω) := fun ω => by
    rw [hZ, sq, sum_mul_sum]
    simp only [dotProduct, mulVec, hM, mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have hgi : M.trace = g i := by
    have h := congrFun (congrFun hXX i) i
    simp only [Matrix.mul_apply, transpose_apply, diagonal_apply_eq] at h
    simp only [Matrix.trace, Matrix.diag, hM]
    exact h
  have hq : Integrable (fun ω => ε ω ⬝ᵥ (M *ᵥ ε ω)) μ := by
    simp only [dotProduct, mulVec, mul_sum]
    exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      ((hint k l).const_mul (M k l)).congr (ae_of_all _ fun ω => by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [hZ]
    exact integrable_finsetSum _ fun k _ => (hint1 k).const_mul _
  · simp_rw [hZ2]
    exact hq
  · simp_rw [hZ]
    rw [integral_finsetSum _ fun k _ => (hint1 k).const_mul _]
    simp [integral_const_mul, hmean]
  · simp_rw [hZ2]
    rw [LinearModel.integral_dotProduct σ hint hcov M, hgi]

omit [DecidableEq ι] in
-- The integral of a weighted sum of squares of `c_i + d_i (Xᵀ ε)_i`.
private lemma integral_weighted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ι → ℝ} {σ : ℝ} {g : ι → ℝ}
    (hZ : ∀ i, Integrable (fun ω => Z ω i) μ ∧ Integrable (fun ω => Z ω i ^ 2) μ ∧
      ∫ ω, Z ω i ∂μ = 0 ∧ ∫ ω, Z ω i ^ 2 ∂μ = σ ^ 2 * g i)
    (c d w : ι → ℝ) :
    ∫ ω, ∑ i, w i * (c i + d i * Z ω i) ^ 2 ∂μ =
      ∑ i, w i * (c i ^ 2 + d i ^ 2 * (σ ^ 2 * g i)) := by
  have hexp : ∀ ω i, w i * (c i + d i * Z ω i) ^ 2 =
      w i * c i ^ 2 + (2 * w i * c i * d i) * Z ω i + (w i * d i ^ 2) * Z ω i ^ 2 :=
    fun ω i => by ring
  have hi : ∀ i, Integrable (fun ω => w i * c i ^ 2 + (2 * w i * c i * d i) * Z ω i +
      (w i * d i ^ 2) * Z ω i ^ 2) μ := fun i =>
    ((integrable_const _).add ((hZ i).1.const_mul _)).add ((hZ i).2.1.const_mul _)
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => hi i]
  refine sum_congr rfl fun i _ => ?_
  have h2 : Integrable (fun ω => (2 * w i * c i * d i) * Z ω i) μ := (hZ i).1.const_mul _
  have h3 : Integrable (fun ω => (w i * d i ^ 2) * Z ω i ^ 2) μ := (hZ i).2.1.const_mul _
  have h12 : Integrable (fun ω => w i * c i ^ 2 + (2 * w i * c i * d i) * Z ω i) μ :=
    (integrable_const _).add h2
  rw [integral_add h12 h3, integral_add (integrable_const _) h2, integral_const, integral_const_mul,
    integral_const_mul, (hZ i).2.2.1, (hZ i).2.2.2]
  simp
  ring

/-- **For least squares with a fixed design of orthogonal columns, $X^\top X = \mathrm{diag}(g)$
with $g_i > 0$, uncorrelated noises of mean $0$ and variance $\sigma^2$ and every time $t > 0$, the
gradient flow from $0$ stopped at $t$ has at most $1.69$ times the mean squared error of ridge
regression with $\lambda = 1/t$, on the coefficients and on the predictions at the design.** Let
$X$ be a real matrix with $m$ rows and columns indexed by a finite set, with
$X^\top X = \mathrm{diag}(g)$ and $g_i > 0$, let $\beta$ be a vector and $\sigma$ real, and let
$\varepsilon$ be noises in $\mathbb{R}^m$ on a probability space with integrable coordinates and
products, $E[\varepsilon_k] = 0$, and $E[\varepsilon_k \varepsilon_l] = \sigma^2$ if $k = l$ and $0$
otherwise. Let $b(s)$, for every outcome, satisfy $b(0) = 0$ and
$b'(s) = X^\top(X\beta + \varepsilon - Xb(s))$ for every $s \ge 0$, let $t > 0$, and let $r$ be
the ridge estimate $(X^\top X + \lambda I)^{-1} X^\top (X\beta + \varepsilon)$ with $\lambda = 1/t$.
Then:

1. $E\|b(t) - \beta\|^2 = \sum_i (e^{-2 g_i t} \beta_i^2 + (\sigma^2/g_i)(1 - e^{-g_i t})^2)$;
2. $E\|r - \beta\|^2 = \sum_i (\beta_i^2/(1 + g_i t)^2 + (\sigma^2/g_i)(g_i t/(1 + g_i t))^2)$;
3. $E\|b(t) - \beta\|^2 \le 1.69\, E\|r - \beta\|^2$;
4. $E\|X(b(t) - \beta)\|^2 \le 1.69\, E\|X(r - \beta)\|^2$.

Here $\|v\|^2 = \sum_i v_i^2$.

Source: in substance in A. Ali, J. Z. Kolter and R. J. Tibshirani, *A continuous-time view of early
stopping for least squares regression*, Proceedings of the 22nd International Conference on
Artificial Intelligence and Statistics (AISTATS), PMLR 89 (2019), there for general designs and with
the constant $1.6862$; written here for orthogonal columns with $1.69$, and the proof is derived
here. -/
theorem early_stopping_le_ridge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Matrix (Fin m) ι ℝ) (g : ι → ℝ) (hg : ∀ i, 0 < g i)
    (hXX : Xᵀ * X = diagonal g) (β : ι → ℝ) (σ : ℝ) (ε : Ω → Fin m → ℝ)
    (hint1 : ∀ k, Integrable (fun ω => ε ω k) μ)
    (hint : ∀ k l, Integrable (fun ω => ε ω k * ε ω l) μ) (hmean : ∀ k, ∫ ω, ε ω k ∂μ = 0)
    (hcov : ∀ k l, ∫ ω, ε ω k * ε ω l ∂μ = if k = l then σ ^ 2 else 0)
    (b : ℝ → Ω → ι → ℝ) (hb0 : ∀ ω, b 0 ω = 0)
    (hb : ∀ ω s, 0 ≤ s → HasDerivAt (fun s => b s ω) (Xᵀ *ᵥ (X *ᵥ β + ε ω - X *ᵥ b s ω)) s)
    {t : ℝ} (ht : 0 < t) :
    ∫ ω, (b t ω - β) ⬝ᵥ (b t ω - β) ∂μ =
        ∑ i, (exp (-(2 * (g i * t))) * β i ^ 2 + σ ^ 2 / g i * (1 - exp (-(g i * t))) ^ 2) ∧
    ∫ ω, (ridgeEstimate X (X *ᵥ β + ε ω) (1 / t) - β) ⬝ᵥ
        (ridgeEstimate X (X *ᵥ β + ε ω) (1 / t) - β) ∂μ =
      ∑ i, (β i ^ 2 / (1 + g i * t) ^ 2 + σ ^ 2 / g i * (g i * t / (1 + g i * t)) ^ 2) ∧
    ∫ ω, (b t ω - β) ⬝ᵥ (b t ω - β) ∂μ ≤
      169 / 100 * ∫ ω, (ridgeEstimate X (X *ᵥ β + ε ω) (1 / t) - β) ⬝ᵥ
        (ridgeEstimate X (X *ᵥ β + ε ω) (1 / t) - β) ∂μ ∧
    ∫ ω, (X *ᵥ (b t ω - β)) ⬝ᵥ (X *ᵥ (b t ω - β)) ∂μ ≤
      169 / 100 * ∫ ω, (X *ᵥ (ridgeEstimate X (X *ᵥ β + ε ω) (1 / t) - β)) ⬝ᵥ
        (X *ᵥ (ridgeEstimate X (X *ᵥ β + ε ω) (1 / t) - β)) ∂μ := by
  set Z : Ω → ι → ℝ := fun ω => Xᵀ *ᵥ ε ω with hZdef
  have hmom := noise_moments (μ := μ) hXX hint1 hint hmean hcov
  -- `Xᵀ (X θ + ε)` and `Xᵀ X θ` in coordinates
  have hXXv : ∀ v : ι → ℝ, Xᵀ *ᵥ (X *ᵥ v) = fun i => g i * v i := fun v => by
    rw [mulVec_mulVec, hXX]
    funext i
    rw [mulVec_diagonal]
  -- the flow in closed form
  have hbt : ∀ ω i, b t ω i - β i =
      -exp (-(g i * t)) * β i + (1 - exp (-(g i * t))) / g i * Z ω i := by
    intro ω i
    have hfl : b t ω i = (1 - exp (-(g i * t))) * (g i * β i + Z ω i) / g i :=
      flow_eq (f := fun s => b s ω i) (c := g i * β i + Z ω i) (hg i) (by simp [hb0])
      (fun s hs => by
        have h := hasDerivAt_pi.1 (hb ω s hs) i
        refine h.congr_deriv ?_
        rw [show X *ᵥ β + ε ω - X *ᵥ b s ω = X *ᵥ (β - b s ω) + ε ω by
          rw [mulVec_sub]; abel, mulVec_add, hXXv]
        simp only [Pi.add_apply, Pi.sub_apply, hZdef]
        ring) ht.le
    rw [hfl]
    have := (hg i).ne'
    field_simp
    ring
  -- the ridge estimate in closed form
  have hrt : ∀ ω i, ridgeEstimate X (X *ᵥ β + ε ω) (1 / t) i - β i =
      -(β i / (1 + g i * t)) + t / (1 + g i * t) * Z ω i := by
    intro ω i
    have hn := congrFun (ridgeEstimate_normal X (X *ᵥ β + ε ω) (one_div_pos.2 ht)) i
    rw [hXX, smul_one_eq_diagonal, diagonal_add, mulVec_diagonal, mulVec_add, hXXv] at hn
    simp only [Pi.add_apply] at hn
    have hgt : 0 < 1 + g i * t := by have := hg i; positivity
    have e : t * (g i + 1 / t) = 1 + g i * t := by
      rw [mul_add, mul_one_div_cancel ht.ne']
      ring
    have hr : ridgeEstimate X (X *ᵥ β + ε ω) (1 / t) i =
        t * (g i * β i + Z ω i) / (1 + g i * t) := by
      rw [eq_div_iff hgt.ne', ← e, ← hn]
      ring
    rw [hr]
    have h1 := hgt.ne'
    have h2 : 1 + t * g i ≠ 0 := by rw [mul_comm]; exact h1
    field_simp
    ring
  have hdot : ∀ v : ι → ℝ, v ⬝ᵥ v = ∑ i, 1 * v i ^ 2 := fun v => by
    simp [dotProduct, sq]
  have hpred : ∀ v : ι → ℝ, (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = ∑ i, g i * v i ^ 2 := fun v => by
    rw [mulVec_dotProduct_eq, hXXv]
    simp only [dotProduct]
    exact sum_congr rfl fun i _ => by ring
  have hGF : ∀ w : ι → ℝ, ∫ ω, ∑ i, w i * (b t ω i - β i) ^ 2 ∂μ =
      ∑ i, w i * ((-exp (-(g i * t)) * β i) ^ 2 +
        ((1 - exp (-(g i * t))) / g i) ^ 2 * (σ ^ 2 * g i)) := fun w => by
    simp_rw [hbt]
    exact integral_weighted hmom _ _ w
  have hR : ∀ w : ι → ℝ, ∫ ω, ∑ i, w i * (ridgeEstimate X (X *ᵥ β + ε ω) (1 / t) i - β i) ^ 2 ∂μ =
      ∑ i, w i * ((-(β i / (1 + g i * t))) ^ 2 + (t / (1 + g i * t)) ^ 2 * (σ ^ 2 * g i)) :=
    fun w => by
      simp_rw [hrt]
      exact integral_weighted hmom _ _ w
  -- the terms of each direction
  have hterm1 : ∀ i, (-exp (-(g i * t)) * β i) ^ 2 + ((1 - exp (-(g i * t))) / g i) ^ 2 *
      (σ ^ 2 * g i) = exp (-(2 * (g i * t))) * β i ^ 2 + σ ^ 2 / g i * (1 - exp (-(g i * t))) ^ 2 :=
    fun i => by
      have := (hg i).ne'
      rw [show -(2 * (g i * t)) = -(g i * t) + -(g i * t) by ring, Real.exp_add]
      field_simp
  have hterm2 : ∀ i, (-(β i / (1 + g i * t))) ^ 2 + (t / (1 + g i * t)) ^ 2 * (σ ^ 2 * g i) =
      β i ^ 2 / (1 + g i * t) ^ 2 + σ ^ 2 / g i * (g i * t / (1 + g i * t)) ^ 2 := fun i => by
    have := (hg i).ne'
    have : 0 < 1 + g i * t := by have := hg i; positivity
    field_simp
  have hcmp : ∀ i, exp (-(2 * (g i * t))) * β i ^ 2 + σ ^ 2 / g i * (1 - exp (-(g i * t))) ^ 2 ≤
      169 / 100 * (β i ^ 2 / (1 + g i * t) ^ 2 + σ ^ 2 / g i * (g i * t / (1 + g i * t)) ^ 2) := by
    intro i
    have hx : 0 ≤ g i * t := by have := hg i; positivity
    obtain ⟨h1, h2⟩ := one_direction hx
    have hb2 : 0 ≤ β i ^ 2 := sq_nonneg _
    have hs : 0 ≤ σ ^ 2 / g i := by have := hg i; positivity
    have hq : 0 ≤ 1 / (1 + g i * t) ^ 2 := by positivity
    have e1 : exp (-(2 * (g i * t))) * β i ^ 2 ≤ 169 / 100 * (β i ^ 2 / (1 + g i * t) ^ 2) := by
      have hq' : 0 ≤ β i ^ 2 / (1 + g i * t) ^ 2 := by positivity
      calc exp (-(2 * (g i * t))) * β i ^ 2 ≤ 1 / (1 + g i * t) ^ 2 * β i ^ 2 :=
            mul_le_mul_of_nonneg_right h1 hb2
        _ = β i ^ 2 / (1 + g i * t) ^ 2 := by ring
        _ ≤ 169 / 100 * (β i ^ 2 / (1 + g i * t) ^ 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hs]
  have hEGF : ∫ ω, (b t ω - β) ⬝ᵥ (b t ω - β) ∂μ =
      ∑ i, (exp (-(2 * (g i * t))) * β i ^ 2 + σ ^ 2 / g i * (1 - exp (-(g i * t))) ^ 2) := by
    simp_rw [hdot, Pi.sub_apply]
    rw [hGF]
    exact sum_congr rfl fun i _ => by rw [one_mul, hterm1]
  have hER : ∫ ω, (ridgeEstimate X (X *ᵥ β + ε ω) (1 / t) - β) ⬝ᵥ
      (ridgeEstimate X (X *ᵥ β + ε ω) (1 / t) - β) ∂μ =
      ∑ i, (β i ^ 2 / (1 + g i * t) ^ 2 + σ ^ 2 / g i * (g i * t / (1 + g i * t)) ^ 2) := by
    simp_rw [hdot, Pi.sub_apply]
    rw [hR]
    exact sum_congr rfl fun i _ => by rw [one_mul, hterm2]
  refine ⟨hEGF, hER, ?_, ?_⟩
  · rw [hEGF, hER, mul_sum]
    exact sum_le_sum fun i _ => hcmp i
  · simp_rw [hpred, Pi.sub_apply]
    rw [hGF, hR, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [hterm1, hterm2]
    have := mul_le_mul_of_nonneg_left (hcmp i) (hg i).le
    linarith

end Cslib.MachineLearning.EarlyStoppingRidge
