/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquares
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import CSLibExt.MachineLearning.Regression.LeastSquaresMinimizers
import MathlibExt.Analysis.InnerProductSpace.FinitePythagoras
import MathlibExt.Probability.Statistics.LinearModel.FittedResidualIndependence
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Refitting least squares with a fixed design on its own labels: replacing against accumulating

Every generation labels the same design with the previous model plus fresh noise and fits a new
model by least squares. "Replace" fits each new model on the newest labels only; "accumulate" fits
it on all labels so far. Does the error grow without bound? For a fixed design $X$ with $X^\top X$
invertible and noises whose coordinates have second moments $\sigma^2$ and zero cross moments under
a measure $\mu$, the squared error of the predictions on the design after $t$ generations has the
integral $t\,\sigma^2 d$ when replacing, where $d$ is the number of features, and
$\sigma^2 d \sum_{k=1}^{t} 1/k^2$ when accumulating, less than $\sigma^2 d\,\pi^2/6$ when
$\sigma \ne 0$ and $d \ge 1$. Both facts come from two recursions in a real inner product space.

Throughout the regression part, $X$ is a real matrix with $m$ rows (the examples) and $d$ columns
indexed by a finite type $\iota$ (the features), with $X^\top X$ invertible; $w_0$ is the first
model; and the noises $\varepsilon_s \in \mathbb{R}^m$ have second moments under a measure $\mu$
given by $\int \varepsilon_{s,i} \varepsilon_{r,j}\, d\mu = \sigma^2$ if $s = r$ and $i = j$, and
$0$ otherwise. The squared error of a model $w$ is $(X(w - w_0)) \cdot (X(w - w_0))$, the sum of
the squares of the errors of its predictions on the design.

* `replace_and_accumulate`: in a real inner product space, for orthogonal vectors $\delta_s$ with
  $\|\delta_s\|^2 = v$, the runs $e_{t+1} = e_t + \delta_t$ and
  $a_{t+1} = \frac{1}{t+1} \sum_{s \le t} (a_s + \delta_s)$, both from $x_0$, satisfy
  $e_t = x_0 + \sum_{s<t} \delta_s$, $a_t = x_0 + \sum_{s<t} \delta_s/(s+1)$,
  $\|e_t - x_0\|^2 = tv$ and $\|a_t - x_0\|^2 = v \sum_{k=1}^{t} 1/k^2$, which is below
  $v\pi^2/6$ for $v > 0$.
* `average_fit_minimizes`: for a fixed design $X$ with $X^\top X$ invertible and labels
  $y_0, \dots, y_n$, the average of the least-squares fits $(X^\top X)^{-1} X^\top y_s$ minimizes
  the sum of the residual sums of squares of all labels.
* `replace_and_accumulate_least_squares`: for a fixed design $X$ with $X^\top X$ invertible and
  noises whose coordinates have second moments $\sigma^2$ and zero cross moments under $\mu$, if
  $w_{t+1}$ minimizes the residual sum of squares
  of the labels $Xw_t + \varepsilon_t$ and $a_{t+1}$ minimizes the sum of the residual sums of
  squares of the labels $Xa_s + \varepsilon_s$, $s \le t$, both from $w_0$, then for every outcome
  $a_{t+1}$ is the average of the least-squares fits of these labels; and the squared errors of
  $w_t$ and $a_t$ have the integrals $t\,\sigma^2 d$ and $\sigma^2 d \sum_{k=1}^{t} 1/k^2$, the
  latter below $\sigma^2 d\,\pi^2/6$ for $\sigma \ne 0$ and $d \ge 1$.

**Reading.** When $\mu$ is a probability measure, $\sigma \ne 0$ and $d \ge 1$, the integrals are
means: one fit has the mean squared error $\sigma^2 d$; after $100$ generations, replacing the data
gives $100$ times this error, while accumulating it gives less than $\pi^2/6 \approx 1.645$ times
this error after any number of generations.

## References

* I. Shumailov, Z. Shumaylov, Y. Zhao, N. Papernot, R. Anderson and Y. Gal, *AI models collapse
  when trained on recursively generated data*, Nature 631 (2024).
* M. Gerstgrasser et al., *Is model collapse inevitable? Breaking the curse of recursion by
  accumulating real and synthetic data*, arXiv preprint (2024).
* E. Dohmatob, Y. Feng and J. Kempe, *Model collapse demystified: the case of regression*, arXiv
  preprint (2024).
-/

@[expose] public section

namespace Cslib.MachineLearning.SyntheticDataCollapse

open Finset Real Matrix MeasureTheory Cslib.MachineLearning.LeastSquares
open MathlibExt.Analysis.InnerProductSpace MathlibExt.Probability.Statistics

/-! ### Two recursions in an inner product space -/

-- The replacing run is the start plus the sum of the increments.
private lemma replace_closed {V : Type*} [AddCommGroup V] (x₀ : V) (δ e : ℕ → V) (he0 : e 0 = x₀)
    (he : ∀ t, e (t + 1) = e t + δ t) (t : ℕ) : e t = x₀ + ∑ s ∈ range t, δ s := by
  induction t with
  | zero => simp [he0]
  | succ t ih => rw [he, ih, sum_range_succ, add_assoc]

-- The accumulating run adds the increment of generation `t` divided by `t + 1`.
private lemma accumulate_closed {V : Type*} [AddCommGroup V] [Module ℝ V] (x₀ : V)
    (δ a : ℕ → V) (ha0 : a 0 = x₀)
    (ha : ∀ t, a (t + 1) = ((t : ℝ) + 1)⁻¹ • ∑ s ∈ range (t + 1), (a s + δ s)) (t : ℕ) :
    a t = x₀ + ∑ s ∈ range t, ((s : ℝ) + 1)⁻¹ • δ s := by
  -- the sum of the fits so far is `t` times the current model
  have hS : ∀ t : ℕ, ∑ s ∈ range t, (a s + δ s) = (t : ℝ) • a t := by
    intro t
    cases t with
    | zero => simp
    | succ t =>
      rw [ha t, smul_smul, show ((t + 1 : ℕ) : ℝ) * ((t : ℝ) + 1)⁻¹ = 1 by
        push_cast
        field_simp, one_smul]
  have hstep : ∀ t, a (t + 1) = a t + ((t : ℝ) + 1)⁻¹ • δ t := by
    intro t
    have e : (t : ℝ) • a t + (a t + δ t) = ((t : ℝ) + 1) • a t + δ t := by
      rw [add_smul, one_smul]
      abel
    rw [ha t, sum_range_succ, hS t, e, smul_add, smul_smul,
      inv_mul_cancel₀ (by positivity : (t : ℝ) + 1 ≠ 0), one_smul]
  induction t with
  | zero => simp [ha0]
  | succ t ih => rw [hstep, ih, sum_range_succ, add_assoc]



section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


-- The squared norm of a combination of orthogonal vectors of equal squared norm `v`.
private lemma norm_sum_sq (δ : ℕ → E) {v : ℝ} (horth : ∀ s r, s ≠ r → inner ℝ (δ s) (δ r) = 0)
    (hv : ∀ s, ‖δ s‖ ^ 2 = v) (c : ℕ → ℝ) (t : ℕ) :
    ‖∑ s ∈ range t, c s • δ s‖ ^ 2 = v * ∑ s ∈ range t, c s ^ 2 := by
  rw [Finset.sum_range (fun s => c s • δ s), FinitePythagoras.norm_sum_sq_eq_sum_norm_sq (𝕜 := ℝ) _
    fun i j hij => by
      dsimp only
      rw [real_inner_smul_left, real_inner_smul_right, horth _ _ (fun h => hij (Fin.ext h)),
        mul_zero, mul_zero],
    Finset.sum_range (fun s => c s ^ 2), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hv]
  ring

-- The partial sums of `1 / k²` stay below `π² / 6`.
private lemma sum_inv_sq_lt (t : ℕ) : ∑ k ∈ range t, 1 / ((k : ℝ) + 1) ^ 2 < π ^ 2 / 6 := by
  have h := sum_le_hasSum (range (t + 2)) (fun n _ => by positivity) hasSum_zeta_two
  have e : ∑ n ∈ range (t + 1), (1 : ℝ) / (n : ℝ) ^ 2 = ∑ k ∈ range t, 1 / ((k : ℝ) + 1) ^ 2 := by
    rw [sum_range_succ']
    push_cast
    simp
  rw [sum_range_succ, e] at h
  have hpos : 0 < (1 : ℝ) / ((t + 1 : ℕ) : ℝ) ^ 2 := by positivity
  linarith

/-- **In a real inner product space, for orthogonal increments of squared norm $v$, adding each
increment to the model gives the squared distance $tv$ after $t$ steps, and averaging all fits so
far gives $v \sum_{k=1}^{t} 1/k^2$, which is less than $v\pi^2/6$ when $v > 0$.** Let $E$ be a real
inner product space, $x_0 \in E$, and $\delta_s \in E$ for $s \in \mathbb{N}$ with
$\langle \delta_s, \delta_r\rangle = 0$ for $s \ne r$ and $\|\delta_s\|^2 = v$ for every $s$. Let
$e_0 = a_0 = x_0$, $e_{t+1} = e_t + \delta_t$ and
$a_{t+1} = \frac{1}{t+1} \sum_{s \le t} (a_s + \delta_s)$ for every $t$. Then for every $t$:

1. $e_t = x_0 + \sum_{s<t} \delta_s$;
2. $a_t = x_0 + \sum_{s<t} \delta_s / (s+1)$;
3. $\|e_t - x_0\|^2 = tv$;
4. $\|a_t - x_0\|^2 = v \sum_{k=1}^{t} 1/k^2$;
5. if $v > 0$, then $\|a_t - x_0\|^2 < v\pi^2/6$.

Source: in substance, the bound by $\pi^2/6$ for accumulated data is in M. Gerstgrasser et al.,
*Is model collapse inevitable? Breaking the curse of recursion by accumulating real and synthetic
data*, arXiv preprint (2024), there for linear regression; written here for two recursions in a
real inner product space, and the proof is derived here. The value $\pi^2/6$ of
$\sum_{k \ge 1} 1/k^2$ is Mathlib's. -/
theorem replace_and_accumulate (x₀ : E) (δ : ℕ → E) {v : ℝ}
    (horth : ∀ s r, s ≠ r → inner ℝ (δ s) (δ r) = 0) (hv : ∀ s, ‖δ s‖ ^ 2 = v)
    (e a : ℕ → E) (he0 : e 0 = x₀) (he : ∀ t, e (t + 1) = e t + δ t) (ha0 : a 0 = x₀)
    (ha : ∀ t, a (t + 1) = ((t : ℝ) + 1)⁻¹ • ∑ s ∈ range (t + 1), (a s + δ s)) (t : ℕ) :
    e t = x₀ + ∑ s ∈ range t, δ s ∧ a t = x₀ + ∑ s ∈ range t, ((s : ℝ) + 1)⁻¹ • δ s ∧
      ‖e t - x₀‖ ^ 2 = t * v ∧
      ‖a t - x₀‖ ^ 2 = v * ∑ k ∈ range t, 1 / ((k : ℝ) + 1) ^ 2 ∧
      (0 < v → ‖a t - x₀‖ ^ 2 < v * (π ^ 2 / 6)) := by
  have hE := replace_closed x₀ δ e he0 he t
  have hA := accumulate_closed x₀ δ a ha0 ha t
  have hnA : ‖a t - x₀‖ ^ 2 = v * ∑ k ∈ range t, 1 / ((k : ℝ) + 1) ^ 2 := by
    rw [hA, add_sub_cancel_left, norm_sum_sq δ horth hv]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [inv_pow, one_div]
  refine ⟨hE, hA, ?_, hnA, fun hv0 => ?_⟩
  · have := norm_sum_sq δ horth hv (fun _ => 1) t
    simp only [one_smul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at this
    rw [hE, add_sub_cancel_left, this, mul_comm]
  · rw [hnA]
    exact mul_lt_mul_of_pos_left (sum_inv_sq_lt t) hv0

end Abstract

/-! ### Least squares with a fixed design -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}


-- An invertible Gram matrix makes the design injective.
private lemma injective_of_gram {X : Matrix (Fin m) ι ℝ} (hX : IsUnit (Xᵀ * X).det) :
    Function.Injective X.mulVec := by
  intro u v huv
  have h : (Xᵀ * X) *ᵥ u = (Xᵀ * X) *ᵥ v := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg _ huv
  have h2 := congrArg (fun z => (Xᵀ * X)⁻¹ *ᵥ z) h
  simpa only [mulVec_mulVec, nonsing_inv_mul _ hX, one_mulVec] using h2

-- The fit written with the inverse Gram matrix is the ordinary least-squares estimate.
private lemma inv_gram_eq_ols (X : Matrix (Fin m) ι ℝ) (y : Fin m → ℝ) :
    (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y) = LinearModel.olsEstimator X y := by
  rw [LinearModel.olsEstimator, LinearModel.olsMatrix_eq, mulVec_mulVec]

-- Around the average of the fits, the sum of the residual sums of squares grows by `n + 1` times
-- the squared norm of the change of the predictions.
private lemma sum_rss_eq {X : Matrix (Fin m) ι ℝ} (hX : IsUnit (Xᵀ * X).det) (n : ℕ)
    (y : ℕ → Fin m → ℝ) (w : ι → ℝ) :
    ∑ s ∈ range (n + 1), rss X (y s)
        (((n : ℝ) + 1)⁻¹ • ∑ s ∈ range (n + 1), (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y s) + w) =
      ∑ s ∈ range (n + 1), rss X (y s)
        (((n : ℝ) + 1)⁻¹ • ∑ s ∈ range (n + 1), (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y s)) +
        ((n : ℝ) + 1) * ((X *ᵥ w) ⬝ᵥ (X *ᵥ w)) := by
  set θs := ((n : ℝ) + 1)⁻¹ • ∑ s ∈ range (n + 1), (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y s) with hθs
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  -- the normal equations of the sum hold at `θs`
  have hnorm : ∑ s ∈ range (n + 1), Xᵀ *ᵥ (y s - X *ᵥ θs) = 0 := by
    have e1 : Xᵀ *ᵥ (X *ᵥ θs) = ((n : ℝ) + 1)⁻¹ • ∑ s ∈ range (n + 1), Xᵀ *ᵥ y s := by
      rw [hθs, mulVec_smul, mulVec_smul, mulVec_sum, mulVec_sum]
      congr 1
      refine sum_congr rfl fun s _ => ?_
      rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hX, one_mulVec]
    simp only [mulVec_sub, sum_sub_distrib, sum_const, card_range, e1]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      show ((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹ = 1 by push_cast; field_simp, one_smul, sub_self]
  have hn' : ∑ s ∈ range (n + 1), w ⬝ᵥ (Xᵀ *ᵥ (y s - X *ᵥ θs)) = 0 := by
    rw [← dotProduct_sum, hnorm, dotProduct_zero]
  rw [sum_congr rfl fun s _ => rss_add X (y s) θs w, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    hn', mul_zero, sub_zero, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

-- A minimizer of the sum of the residual sums of squares is the average of the fits;
-- `rssMinimizers` treats one set of labels, not a sum over generations.
private lemma fit_sum_eq {X : Matrix (Fin m) ι ℝ} (hX : IsUnit (Xᵀ * X).det) (n : ℕ)
    (y : ℕ → Fin m → ℝ) {θ₀ : ι → ℝ}
    (h : ∀ θ, ∑ s ∈ range (n + 1), rss X (y s) θ₀ ≤ ∑ s ∈ range (n + 1), rss X (y s) θ) :
    θ₀ = ((n : ℝ) + 1)⁻¹ • ∑ s ∈ range (n + 1), (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y s) := by
  set θs := ((n : ℝ) + 1)⁻¹ • ∑ s ∈ range (n + 1), (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y s) with hθs
  set v := θ₀ - θs
  have hle := h θs
  rw [show θ₀ = θs + v by simp [v], hθs, sum_rss_eq hX n y v, ← hθs] at hle
  have hXv : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = 0 := by
    have h1 : 0 ≤ (X *ᵥ v) ⬝ᵥ (X *ᵥ v) := by
      simpa using dotProduct_star_self_nonneg (X *ᵥ v)
    have h2 : 0 < (n : ℝ) + 1 := by positivity
    nlinarith
  have hv0 : v = 0 := by
    have h1 : X *ᵥ v = 0 := dotProduct_self_eq_zero.1 hXv
    have h2 : (Xᵀ * X) *ᵥ v = 0 := by rw [← mulVec_mulVec, h1, mulVec_zero]
    rw [← one_mulVec v, ← nonsing_inv_mul _ hX, ← mulVec_mulVec, h2, mulVec_zero]
  simpa [v, sub_eq_zero] using hv0

-- The hat matrix is symmetric and idempotent, with trace the number of features.
private lemma hat_spec {X : Matrix (Fin m) ι ℝ} (hX : IsUnit (Xᵀ * X).det) :
    (LinearModel.hatMatrix X)ᵀ * LinearModel.hatMatrix X = LinearModel.hatMatrix X ∧
      trace (LinearModel.hatMatrix X) = Fintype.card ι := by
  have hU : IsUnit (Xᵀ * X) := (Matrix.isUnit_iff_isUnit_det _).2 hX
  have hsym : (LinearModel.hatMatrix X)ᵀ = LinearModel.hatMatrix X := by
    have h := LinearModel.residualMatrix_transpose X
    rw [LinearModel.residualMatrix, transpose_sub, transpose_one] at h
    have h' : (X * LinearModel.olsMatrix X)ᵀ = X * LinearModel.olsMatrix X := by
      have := congrArg (fun A => 1 - A) h
      simpa using this
    exact h'
  refine ⟨by rw [hsym, LinearModel.hatMatrix_mul_self hU], ?_⟩
  rw [LinearModel.hatMatrix, trace_mul_comm, LinearModel.olsMatrix_mul_self hU, trace_one]

-- The integral of a quadratic form in combinations of noises with zero cross moments. The theorem
-- `integral_dotProduct` treats one noise vector on a probability space; here the noises of several
-- generations are combined, under any measure.
private lemma integral_quad {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ) (ε : ℕ → Ω → Fin m → ℝ)
    (hint : ∀ s r i j, Integrable (fun ω => ε s ω i * ε r ω j) μ)
    (hcov : ∀ s r i j, ∫ ω, ε s ω i * ε r ω j ∂μ = if s = r ∧ i = j then σ ^ 2 else 0)
    (c : ℕ → ℝ) (t : ℕ) :
    ∫ ω, (H *ᵥ ∑ s ∈ range t, c s • ε s ω) ⬝ᵥ (∑ s ∈ range t, c s • ε s ω) ∂μ =
      σ ^ 2 * trace H * ∑ s ∈ range t, c s ^ 2 := by
  have hpt : ∀ ω, (H *ᵥ ∑ s ∈ range t, c s • ε s ω) ⬝ᵥ (∑ s ∈ range t, c s • ε s ω) =
      ∑ i, ∑ j, ∑ s ∈ range t, ∑ r ∈ range t, (H i j * c r * c s) * (ε s ω i * ε r ω j) := by
    intro ω
    simp only [dotProduct, mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun r _ => by ring
  have hI : ∀ i j r s, ∫ ω, (H i j * c r * c s) * (ε s ω i * ε r ω j) ∂μ =
      (H i j * c r * c s) * (if s = r ∧ i = j then σ ^ 2 else 0) := fun i j r s => by
    rw [integral_const_mul, hcov]
  have hint' : ∀ i j r s, Integrable (fun ω => (H i j * c r * c s) * (ε s ω i * ε r ω j)) μ :=
    fun i j r s => (hint s r i j).const_mul _
  calc ∫ ω, (H *ᵥ ∑ s ∈ range t, c s • ε s ω) ⬝ᵥ (∑ s ∈ range t, c s • ε s ω) ∂μ
      = ∫ ω, ∑ i, ∑ j, ∑ s ∈ range t, ∑ r ∈ range t,
          (H i j * c r * c s) * (ε s ω i * ε r ω j) ∂μ := by simp_rw [hpt]
    _ = ∑ i, ∑ j, ∑ s ∈ range t, ∑ r ∈ range t,
          (H i j * c r * c s) * (if s = r ∧ i = j then σ ^ 2 else 0) := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun r _ => hint' i j r s]
        refine sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun s _ =>
          integrable_finsetSum _ fun r _ => hint' i j r s]
        refine sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun r _ => hint' i j r s]
        refine sum_congr rfl fun s _ => ?_
        rw [integral_finsetSum _ fun r _ => hint' i j r s]
        exact sum_congr rfl fun r _ => hI i j r s
    _ = ∑ i, H i i * σ ^ 2 * ∑ s ∈ range t, c s ^ 2 := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single_of_mem i (mem_univ i) fun j _ hji => sum_eq_zero fun s _ =>
          sum_eq_zero fun r _ => by simp [Ne.symm hji], mul_sum]
        refine sum_congr rfl fun s hs => ?_
        rw [sum_eq_single_of_mem s hs fun r _ hrs => by simp [Ne.symm hrs]]
        simp only [and_self, ite_true]
        ring
    _ = σ ^ 2 * trace H * ∑ s ∈ range t, c s ^ 2 := by
        have htr : trace H = ∑ i, H i i := rfl
        rw [htr, Finset.mul_sum univ (fun i => H i i) (σ ^ 2), Finset.sum_mul]
        exact sum_congr rfl fun i _ => by ring

/-- **For a fixed design $X$ with $X^\top X$ invertible, the average of the least-squares fits of
several labels minimizes the sum of their residual sums of squares.** Let $X$ be a real matrix with
$m$ rows and columns indexed by a finite type $\iota$, with $X^\top X$ invertible, let
$y_0, \dots, y_n \in \mathbb{R}^m$ and $\bar\theta = \frac{1}{n+1} \sum_{s \le n}
(X^\top X)^{-1} X^\top y_s$. Then for every $\theta \in \mathbb{R}^\iota$,
$\sum_{s \le n} \|y_s - X\bar\theta\|^2 \le \sum_{s \le n} \|y_s - X\theta\|^2$, where
$\|z\|^2 = \sum_k z_k^2$.

Source: derived here, with its proof; it is least squares on the design $X$ repeated $n + 1$
times. -/
theorem average_fit_minimizes (X : Matrix (Fin m) ι ℝ) (hX : IsUnit (Xᵀ * X).det) (n : ℕ)
    (y : ℕ → Fin m → ℝ) (θ : ι → ℝ) :
    ∑ s ∈ range (n + 1), rss X (y s)
        (((n : ℝ) + 1)⁻¹ • ∑ s ∈ range (n + 1), (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y s)) ≤
      ∑ s ∈ range (n + 1), rss X (y s) θ := by
  set θs := ((n : ℝ) + 1)⁻¹ • ∑ s ∈ range (n + 1), (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y s) with hθs
  have e := sum_rss_eq hX n y (θ - θs)
  rw [← hθs, add_sub_cancel] at e
  rw [e]
  have h1 : 0 ≤ (X *ᵥ (θ - θs)) ⬝ᵥ (X *ᵥ (θ - θs)) := by
    simpa using dotProduct_star_self_nonneg (X *ᵥ (θ - θs))
  have h2 : 0 < (n : ℝ) + 1 := by positivity
  nlinarith

/-- **For a fixed design $X$ with $X^\top X$ invertible and $d$ features and noises whose
coordinates have second moments $\sigma^2$ and zero cross moments under $\mu$, refitting least
squares on the newest labels only gives the squared error $t\sigma^2 d$ on the design after $t$
generations, and refitting on all labels so far gives $\sigma^2 d \sum_{k=1}^{t} 1/k^2$, which is
less than $\sigma^2 d\,\pi^2/6$ when $\sigma \ne 0$ and $d \ge 1$, both as integrals over the
noises.** Let $X$ be a real matrix with $m$ rows and $d$
columns indexed by a finite type $\iota$, with $X^\top X$ invertible, let $w_0 \in \mathbb{R}^\iota$
and $\sigma \in \mathbb{R}$, and let $\varepsilon_s : \Omega \to \mathbb{R}^m$, $s \in \mathbb{N}$,
be noises with second moments under a measure $\mu$ given by
$\int \varepsilon_{s,i} \varepsilon_{r,j}\, d\mu = \sigma^2$ if $s = r$ and $i = j$, and $0$
otherwise, all these products being integrable. Every generation labels the design with the previous
model plus fresh noise. Let $w_0(\omega) = a_0(\omega) = w_0$ and, for every $t$ and every outcome
$\omega$, let $w_{t+1}(\omega)$ minimize the residual sum of squares of the labels
$X w_t(\omega) + \varepsilon_t(\omega)$ ("replace"), and $a_{t+1}(\omega)$ minimize the sum over
$s \le t$ of the residual sums of squares of the labels $X a_s(\omega) + \varepsilon_s(\omega)$
("accumulate"). Then, for every outcome:

1. $a_{t+1}(\omega) = \frac{1}{t+1} \sum_{s \le t} (X^\top X)^{-1} X^\top (X a_s(\omega) +
   \varepsilon_s(\omega))$, the average of the least-squares fits of the labels of generations
   $0, \dots, t$.

And for the squared errors $\|X(w - w_0)\|^2 = \sum_k (X(w - w_0))_k^2$:

2. $\int \|X(w_t - w_0)\|^2\, d\mu = t\,\sigma^2 d$;
3. $\int \|X(a_t - w_0)\|^2\, d\mu = \sigma^2 d \sum_{k=1}^{t} 1/k^2$;
4. if $\sigma \ne 0$ and $d \ge 1$, then $\int \|X(a_t - w_0)\|^2\, d\mu < \sigma^2 d\,\pi^2/6$.

Source: in substance, the bound by $\pi^2/6$ for accumulated data is in M. Gerstgrasser et al.,
*Is model collapse inevitable? Breaking the curse of recursion by accumulating real and synthetic
data*, arXiv preprint (2024), and the linear growth for replaced data in E. Dohmatob, Y. Feng and
J. Kempe, *Model collapse demystified: the case of regression*, arXiv preprint (2024); the
phenomenon of collapse when data is replaced is described in I. Shumailov, Z. Shumaylov, Y. Zhao,
N. Papernot, R. Anderson and Y. Gal, *AI models collapse when trained on recursively generated
data*, Nature 631 (2024). Written here with the runs given by their least-squares fits and only
second moments of the noises, and the proof is derived here. -/
theorem replace_and_accumulate_least_squares {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Matrix (Fin m) ι ℝ) (hX : IsUnit (Xᵀ * X).det) (w₀ : ι → ℝ) (σ : ℝ)
    (ε : ℕ → Ω → Fin m → ℝ) (hint : ∀ s r k l, Integrable (fun ω => ε s ω k * ε r ω l) μ)
    (hcov : ∀ s r k l, ∫ ω, ε s ω k * ε r ω l ∂μ = if s = r ∧ k = l then σ ^ 2 else 0)
    (w a : ℕ → Ω → ι → ℝ) (hw0 : ∀ ω, w 0 ω = w₀)
    (hw : ∀ t ω θ, rss X (X *ᵥ w t ω + ε t ω) (w (t + 1) ω) ≤ rss X (X *ᵥ w t ω + ε t ω) θ)
    (ha0 : ∀ ω, a 0 ω = w₀)
    (ha : ∀ t ω θ, ∑ s ∈ range (t + 1), rss X (X *ᵥ a s ω + ε s ω) (a (t + 1) ω) ≤
      ∑ s ∈ range (t + 1), rss X (X *ᵥ a s ω + ε s ω) θ) (t : ℕ) :
    (∀ ω, a (t + 1) ω = ((t : ℝ) + 1)⁻¹ •
      ∑ s ∈ range (t + 1), (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ a s ω + ε s ω))) ∧
    ∫ ω, (X *ᵥ (w t ω - w₀)) ⬝ᵥ (X *ᵥ (w t ω - w₀)) ∂μ = t * (σ ^ 2 * Fintype.card ι) ∧
    ∫ ω, (X *ᵥ (a t ω - w₀)) ⬝ᵥ (X *ᵥ (a t ω - w₀)) ∂μ =
      σ ^ 2 * Fintype.card ι * ∑ k ∈ range t, 1 / ((k : ℝ) + 1) ^ 2 ∧
    (σ ≠ 0 → 0 < Fintype.card ι →
      ∫ ω, (X *ᵥ (a t ω - w₀)) ⬝ᵥ (X *ᵥ (a t ω - w₀)) ∂μ <
        σ ^ 2 * Fintype.card ι * (π ^ 2 / 6)) := by
  have hU : IsUnit (Xᵀ * X) := (Matrix.isUnit_iff_isUnit_det _).2 hX
  obtain ⟨hHH, htr⟩ := hat_spec hX
  set H := LinearModel.hatMatrix X with hH
  set δ : ℕ → Ω → ι → ℝ := fun s ω => LinearModel.olsMatrix X *ᵥ ε s ω with hδ
  -- the fit of the labels `X θ + u` is `θ` plus the increment of `u`
  have hfit : ∀ θ u, (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ θ + u)) = θ + LinearModel.olsMatrix X *ᵥ u :=
    fun θ u => by rw [inv_gram_eq_ols, LinearModel.olsEstimator_add hU]
  have hwstep : ∀ t ω, w (t + 1) ω = w t ω + δ t ω := fun t ω => by
    have hmem : w (t + 1) ω ∈ rssMinimizers X (X *ᵥ w t ω + ε t ω) := hw t ω
    rw [rssMinimizers_eq_singleton_of_injective X _ (injective_of_gram hX),
      Set.mem_singleton_iff, ← mulVec_mulVec, hfit] at hmem
    exact hmem
  have hastep : ∀ t ω, a (t + 1) ω = ((t : ℝ) + 1)⁻¹ •
      ∑ s ∈ range (t + 1), (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ a s ω + ε s ω)) :=
    fun t ω => fit_sum_eq hX t _ (ha t ω)
  have hastep' : ∀ t ω, a (t + 1) ω = ((t : ℝ) + 1)⁻¹ • ∑ s ∈ range (t + 1), (a s ω + δ s ω) :=
    fun t ω => by
      rw [hastep]
      simp only [hfit, hδ]
  have hwc : ∀ ω, w t ω - w₀ = ∑ s ∈ range t, (1 : ℝ) • δ s ω := fun ω => by
    rw [replace_closed w₀ (fun s => δ s ω) (fun t => w t ω) (hw0 ω) (fun t => hwstep t ω) t]
    simp
  have hac : ∀ ω, a t ω - w₀ = ∑ s ∈ range t, ((s : ℝ) + 1)⁻¹ • δ s ω := fun ω => by
    rw [accumulate_closed w₀ (fun s => δ s ω) (fun t => a t ω) (ha0 ω) (fun t => hastep' t ω) t]
    simp
  -- the integral of the error of a combination of the increments
  have herr : ∀ c : ℕ → ℝ, ∫ ω, (X *ᵥ ∑ s ∈ range t, c s • δ s ω) ⬝ᵥ
      (X *ᵥ ∑ s ∈ range t, c s • δ s ω) ∂μ = σ ^ 2 * Fintype.card ι * ∑ s ∈ range t, c s ^ 2 := by
    intro c
    have hpt : ∀ ω, (X *ᵥ ∑ s ∈ range t, c s • δ s ω) ⬝ᵥ (X *ᵥ ∑ s ∈ range t, c s • δ s ω) =
        (H *ᵥ ∑ s ∈ range t, c s • ε s ω) ⬝ᵥ (∑ s ∈ range t, c s • ε s ω) := by
      intro ω
      have h1 : X *ᵥ ∑ s ∈ range t, c s • δ s ω = H *ᵥ ∑ s ∈ range t, c s • ε s ω := by
        simp only [mulVec_sum, mulVec_smul, hδ, mulVec_mulVec, hH, LinearModel.hatMatrix]
      rw [h1, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hHH]
    simp_rw [hpt]
    rw [integral_quad μ H σ ε hint hcov c t, htr]
  have hacc : ∫ ω, (X *ᵥ (a t ω - w₀)) ⬝ᵥ (X *ᵥ (a t ω - w₀)) ∂μ =
      σ ^ 2 * Fintype.card ι * ∑ k ∈ range t, 1 / ((k : ℝ) + 1) ^ 2 := by
    simp_rw [hac]
    rw [herr]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [inv_pow, one_div]
  refine ⟨hastep t, ?_, hacc, fun hσ hd => ?_⟩
  · simp_rw [hwc]
    rw [herr]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    ring
  · rw [hacc]
    have hpos : 0 < σ ^ 2 * (Fintype.card ι : ℝ) :=
      mul_pos (pow_pos (abs_pos.2 hσ) 2 |>.trans_eq (sq_abs σ)) (by exact_mod_cast hd)
    exact mul_lt_mul_of_pos_left (sum_inv_sq_lt t) hpos

end Cslib.MachineLearning.SyntheticDataCollapse
