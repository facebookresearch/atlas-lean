/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CSLibExt.MachineLearning.HedgeHoeffding
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits

/-!
# Exponentiated gradient for online linear regression

In round $t$ a learner holds weights $w_t$ on the simplex over $d$ coordinates, sees a vector
$x_t \in \mathbb{R}^d$ with $|x_{t,i}| \le R$, predicts $\hat y_t = \sum_i w_{t,i} x_{t,i}$, then
sees $y_t \in \mathbb{R}$ and pays $(\hat y_t - y_t)^2$. The exponentiated-gradient update
multiplies $w_{t,i}$ by $e^{-\eta(\hat y_t - y_t)x_{t,i}}$ and renormalizes. Against every weight
vector $u$ on the simplex, the learner's total square loss is at most a constant times that of the
fixed predictor $\langle u, x_t \rangle$ plus a term in the relative entropy of $u$ with respect to
the uniform start.

## Main results

* The relative loss bound for a step $\eta$ and a trade-off parameter $c$.
* Its tuned form, with factor $2$ on the comparator's loss and additive term $4R^2 \log d$.

The log-partition step is Hoeffding's lemma, through the one-round bound of
`CSLibExt.MachineLearning.HedgeHoeffding` applied to rescaled coordinates.

## References

* J. Kivinen and M. K. Warmuth, *Exponentiated Gradient versus Gradient Descent for Linear
  Predictors*, Information and Computation, 1997 (not read; unverified), as background.
-/

@[expose] public section

namespace Cslib.MachineLearning.ExponentiatedGradientRegression

open Finset Real

variable {d : ℕ}

-- One exponentiated-gradient step on the instance `xt` with label `yt`.
@[nolint docBlame]
noncomputable def step (η : ℝ) (xt : Fin d → ℝ) (yt : ℝ) (w : Fin d → ℝ) : Fin d → ℝ :=
  fun i => w i * exp (-η * ((∑ j, w j * xt j) - yt) * xt i) /
    ∑ j, w j * exp (-η * ((∑ k, w k * xt k) - yt) * xt j)

-- The weights at the start of round `t`, from the uniform weights `1 / d`.
@[nolint docBlame]
noncomputable def weights (η : ℝ) (x : ℕ → Fin d → ℝ) (y : ℕ → ℝ) : ℕ → Fin d → ℝ
  | 0 => fun _ => 1 / d
  | t + 1 => step η (x t) (y t) (weights η x y t)

-- The learner's prediction in round `t`.
@[nolint docBlame]
noncomputable def prediction (η : ℝ) (x : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i, weights η x y t i * x t i

private theorem weights_pos (hd : 0 < d) (η : ℝ) (x : ℕ → Fin d → ℝ) (y : ℕ → ℝ) :
    ∀ t i, 0 < weights η x y t i := by
  intro t
  induction t with
  | zero => intro i; simp only [weights]; positivity
  | succ t ih =>
    intro i
    simp only [weights, step]
    exact div_pos (mul_pos (ih i) (exp_pos _))
      (sum_pos (fun j _ => mul_pos (ih j) (exp_pos _)) ⟨⟨0, hd⟩, mem_univ _⟩)

private theorem sum_weights (hd : 0 < d) (η : ℝ) (x : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (t : ℕ) :
    ∑ i, weights η x y t i = 1 := by
  cases t with
  | zero =>
    simp only [weights, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  | succ t =>
    have hw := weights_pos hd η x y t
    simp only [weights, step, ← sum_div]
    exact div_self (sum_pos (fun j _ => mul_pos (hw j) (exp_pos _)) ⟨⟨0, hd⟩, mem_univ _⟩).ne'

-- Hoeffding's lemma for weights on coordinates in `[-R, R]`, for a nonnegative slope, through
-- the one-round bound of Hedge on the rescaled coordinates `(x i + R) / (2R)`.
private theorem sum_mul_exp_le_of_nonneg (hd : 0 < d) {R : ℝ} (hR : 0 < R) {w x : Fin d → ℝ}
    (hw : ∀ i, 0 < w i) (hx : ∀ i, |x i| ≤ R) {a : ℝ} (ha : 0 ≤ a) :
    ∑ i, w i * exp (-a * x i) ≤
      (∑ i, w i) * exp (-a * ((∑ i, w i * x i) / ∑ i, w i) + a ^ 2 * R ^ 2 / 2) := by
  set ℓ : Fin d → ℝ := fun i => (x i + R) / (2 * R)
  have hℓ0 : ∀ i, 0 ≤ ℓ i := fun i => div_nonneg (by linarith [neg_abs_le (x i), hx i])
    (by positivity)
  have hℓ1 : ∀ i, ℓ i ≤ 1 := fun i => (div_le_one (by positivity)).2
    (by linarith [le_abs_self (x i), hx i])
  have h := Hedge.total_update_le_hoeffding (η := 2 * R * a) hw hd (by positivity) hℓ0 hℓ1
  simp only [Hedge.total, Hedge.update, Hedge.roundLoss] at h
  have hW : 0 < ∑ i, w i := sum_pos (fun i _ => hw i) ⟨⟨0, hd⟩, mem_univ _⟩
  have hl : ∑ i, w i * exp (-a * x i) = exp (a * R) * ∑ i, w i * exp (-(2 * R * a) * ℓ i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← exp_add]
    congr 2
    simp only [ℓ]
    field_simp
    ring
  have hsum : ∑ i, w i * ℓ i = ((∑ i, w i * x i) + R * ∑ i, w i) / (2 * R) := by
    rw [mul_sum, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun i _ => by simp only [ℓ]; ring
  rw [hsum] at h
  rw [hl]
  calc exp (a * R) * ∑ i, w i * exp (-(2 * R * a) * ℓ i)
      ≤ exp (a * R) * ((∑ i, w i) * exp (-(2 * R * a) *
          ((((∑ i, w i * x i) + R * ∑ i, w i) / (2 * R)) / ∑ i, w i) + (2 * R * a) ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = (∑ i, w i) * exp (-a * ((∑ i, w i * x i) / ∑ i, w i) + a ^ 2 * R ^ 2 / 2) := by
        rw [mul_left_comm, ← exp_add]
        congr 2
        field_simp
        ring

-- Hoeffding's lemma for weights on coordinates in `[-R, R]`, for any real slope.
private theorem sum_mul_exp_le (hd : 0 < d) {R : ℝ} (hR : 0 < R) {w x : Fin d → ℝ}
    (hw : ∀ i, 0 < w i) (hx : ∀ i, |x i| ≤ R) (a : ℝ) :
    ∑ i, w i * exp (-a * x i) ≤
      (∑ i, w i) * exp (-a * ((∑ i, w i * x i) / ∑ i, w i) + a ^ 2 * R ^ 2 / 2) := by
  rcases le_total 0 a with ha | ha
  · exact sum_mul_exp_le_of_nonneg hd hR hw hx ha
  · have h := sum_mul_exp_le_of_nonneg hd hR hw (x := fun i => -x i)
      (fun i => by simpa using hx i) (a := -a) (by linarith)
    have e1 : ∑ i, w i * exp (-a * x i) = ∑ i, w i * exp (-(-a) * -x i) :=
      sum_congr rfl fun i _ => by congr 2; ring
    refine e1.trans_le (h.trans_eq ?_)
    congr 2
    simp only [mul_neg, sum_neg_distrib]
    ring

/-- **Relative loss bound of exponentiated gradient for online linear regression.** Let $d \ge 1$,
$R > 0$, $\eta > 0$ and $c > 0$ with $\kappa = 1 - c - \eta R^2/2 > 0$. In rounds
$t = 0, 1, 2, \dots$ let $x_t \in \mathbb{R}^d$ and $y_t \in \mathbb{R}$. Start from the weights
$w_{0,i} = 1/d$, predict $\hat y_t = \sum_i w_{t,i} x_{t,i}$, and update

$$w_{t+1,i} = \frac{w_{t,i}\, e^{-\eta(\hat y_t - y_t)x_{t,i}}}
  {\sum_j w_{t,j}\, e^{-\eta(\hat y_t - y_t)x_{t,j}}}.$$

If $|x_{t,i}| \le R$ for every $t < T$ and every $i$, then for every $u \in \mathbb{R}^d$ with
$u_i \ge 0$ and $\sum_i u_i = 1$,

$$\sum_{t < T} (\hat y_t - y_t)^2 \le \frac{1}{4c\kappa} \sum_{t < T}
  \Bigl(\sum_i u_i x_{t,i} - y_t\Bigr)^2 + \frac{1}{\eta\kappa} \sum_i u_i \log(d\, u_i),$$

where $\log$ is the natural logarithm, $0 \log 0 = 0$, and the last sum is the relative entropy
of $u$ with respect to the uniform weights.

Source: derived here. Background: J. Kivinen and M. K. Warmuth, *Exponentiated Gradient versus
Gradient Descent for Linear Predictors*, Information and Computation, 1997 (not read;
unverified). -/
theorem sum_sq_le (hd : 0 < d) {R η c : ℝ} (hR : 0 < R) (hη : 0 < η) (hc : 0 < c)
    (hκ : 0 < 1 - c - η * R ^ 2 / 2) (x : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (T : ℕ)
    (hx : ∀ t < T, ∀ i, |x t i| ≤ R) (u : Fin d → ℝ) (hu0 : ∀ i, 0 ≤ u i)
    (hu1 : ∑ i, u i = 1) :
    ∑ t ∈ range T, (prediction η x y t - y t) ^ 2 ≤
      1 / (4 * c * (1 - c - η * R ^ 2 / 2)) * ∑ t ∈ range T, ((∑ i, u i * x t i) - y t) ^ 2 +
        (∑ i, u i * log (d * u i)) / (η * (1 - c - η * R ^ 2 / 2)) := by
  set κ := 1 - c - η * R ^ 2 / 2 with hκdef
  set w := weights η x y with hwdef
  have hw := weights_pos hd η x y
  have hws := sum_weights hd η x y
  -- the potential: relative entropy of `u` with respect to the current weights
  set Φ : ℕ → ℝ := fun t => ∑ i, u i * log (u i / w t i) with hΦ
  have hΦpot : ∀ t, Φ t - Φ (t + 1) = ∑ i, u i * (log (w (t + 1) i) - log (w t i)) := by
    intro t
    simp only [hΦ, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases (hu0 i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [log_div hpos.ne' (hw t i).ne', log_div hpos.ne' (hw (t + 1) i).ne']
      ring
  -- one round
  have hround : ∀ t < T, η * κ * (prediction η x y t - y t) ^ 2 -
      η / (4 * c) * ((∑ i, u i * x t i) - y t) ^ 2 ≤ Φ t - Φ (t + 1) := by
    intro t ht
    set e := prediction η x y t - y t with he
    set δ := (∑ i, u i * x t i) - y t with hδ
    set Z := ∑ j, w t j * exp (-η * e * x t j) with hZ
    have hZpos : 0 < Z := sum_pos (fun j _ => mul_pos (hw t j) (exp_pos _)) ⟨⟨0, hd⟩, mem_univ _⟩
    have hstep : ∀ i, log (w (t + 1) i) - log (w t i) = -η * e * x t i - log Z := by
      intro i
      have : w (t + 1) i = w t i * exp (-η * e * x t i) / Z := by
        simp only [hwdef, weights, step, hZ, he, prediction]
      rw [this, log_div (mul_pos (hw t i) (exp_pos _)).ne' hZpos.ne',
        log_mul (hw t i).ne' (exp_pos _).ne', log_exp]
      ring
    have hH := sum_mul_exp_le hd hR (hw t) (hx t ht) (η * e)
    rw [hws t, div_one, one_mul] at hH
    have hlogZ : log Z ≤ -(η * e) * prediction η x y t + (η * e) ^ 2 * R ^ 2 / 2 := by
      have h1 : Z ≤ exp (-(η * e) * prediction η x y t + (η * e) ^ 2 * R ^ 2 / 2) := by
        simpa only [hZ, prediction, neg_mul, mul_assoc] using hH
      simpa using log_le_log hZpos h1
    have hpot : Φ t - Φ (t + 1) = -η * e * (∑ i, u i * x t i) - log Z := by
      rw [hΦpot t, sum_congr rfl fun i _ => by rw [hstep i], mul_sum]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hu1, one_mul]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [hpot]
    have hyhat : prediction η x y t = e + y t := by rw [he]; ring
    have hux : ∑ i, u i * x t i = δ + y t := by rw [hδ]; ring
    rw [hyhat] at hlogZ
    rw [hux]
    have hc4 : η / (4 * c) * δ ^ 2 ≥ η * (e * δ - c * e ^ 2) := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 * c * e - δ), hη.le, hc]
    nlinarith [hlogZ, hc4]
  -- sum over the rounds
  have htel : ∑ t ∈ range T, (Φ t - Φ (t + 1)) = Φ 0 - Φ T := by
    rw [sum_range_sub' Φ T]
  have hΦT : 0 ≤ Φ T := (Real.sum_mul_log_div_nonneg_eq_zero_iff u (w T) hu0
    (fun i => (hw T i).le) (fun i h => absurd h (hw T i).ne') (by rw [hu1, hws T])).1
  have hΦ0 : Φ 0 = ∑ i, u i * log (d * u i) := by
    simp only [hΦ, hwdef, weights]
    exact sum_congr rfl fun i _ => by rw [div_div_eq_mul_div, div_one, mul_comm (u i) (d : ℝ)]
  have hsum := sum_le_sum fun t ht => hround t (mem_range.1 ht)
  rw [htel, sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  have hηκ : 0 < η * κ := mul_pos hη hκ
  rw [← hΦ0]
  set S := ∑ t ∈ range T, (prediction η x y t - y t) ^ 2
  set D := ∑ t ∈ range T, ((∑ i, u i * x t i) - y t) ^ 2
  have key : S ≤ (η / (4 * c) * D + Φ 0) / (η * κ) := by
    rw [le_div_iff₀ hηκ]
    linarith
  calc S ≤ (η / (4 * c) * D + Φ 0) / (η * κ) := key
    _ = 1 / (4 * c * κ) * D + Φ 0 / (η * κ) := by field_simp

/-- **Tuned relative loss bound of exponentiated gradient for online linear regression.** Let
$d \ge 1$ and $R > 0$. In rounds $t = 0, 1, 2, \dots$ let $x_t \in \mathbb{R}^d$ and
$y_t \in \mathbb{R}$, start from the weights $w_{0,i} = 1/d$, predict
$\hat y_t = \sum_i w_{t,i} x_{t,i}$, and update

$$w_{t+1,i} = \frac{w_{t,i}\, e^{-\eta(\hat y_t - y_t)x_{t,i}}}
  {\sum_j w_{t,j}\, e^{-\eta(\hat y_t - y_t)x_{t,j}}}$$

with $\eta = 1/(2R^2)$. If $|x_{t,i}| \le R$ for every $t < T$ and every $i$, then for every
$u \in \mathbb{R}^d$ with $u_i \ge 0$ and $\sum_i u_i = 1$,

$$\sum_{t < T} (\hat y_t - y_t)^2 \le 2 \sum_{t < T} \Bigl(\sum_i u_i x_{t,i} - y_t\Bigr)^2
  + 4R^2 \log d,$$

where $\log$ is the natural logarithm.

Source: derived here. Background: J. Kivinen and M. K. Warmuth, *Exponentiated Gradient versus
Gradient Descent for Linear Predictors*, Information and Computation, 1997 (not read;
unverified). -/
theorem sum_sq_le_tuned (hd : 0 < d) {R : ℝ} (hR : 0 < R) (x : ℕ → Fin d → ℝ) (y : ℕ → ℝ)
    (T : ℕ) (hx : ∀ t < T, ∀ i, |x t i| ≤ R) (u : Fin d → ℝ) (hu0 : ∀ i, 0 ≤ u i)
    (hu1 : ∑ i, u i = 1) :
    ∑ t ∈ range T, (prediction (1 / (2 * R ^ 2)) x y t - y t) ^ 2 ≤
      2 * ∑ t ∈ range T, ((∑ i, u i * x t i) - y t) ^ 2 + 4 * R ^ 2 * log d := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hκ : 1 - 1 / 4 - 1 / (2 * R ^ 2) * R ^ 2 / 2 = 1 / 2 := by field_simp; ring
  have h := sum_sq_le hd hR (η := 1 / (2 * R ^ 2)) (c := 1 / 4) (by positivity) (by norm_num)
    (by rw [hκ]; norm_num) x y T hx u hu0 hu1
  rw [hκ] at h
  -- the relative entropy with respect to the uniform weights is at most `log d`
  have hKL : ∑ i, u i * log (d * u i) ≤ log d := by
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 hd
    calc ∑ i, u i * log (d * u i) ≤ ∑ i, u i * log d := by
          refine sum_le_sum fun i _ => ?_
          rcases (hu0 i).eq_or_lt with h0 | hpos
          · simp [← h0]
          · refine mul_le_mul_of_nonneg_left ?_ (hu0 i)
            have hu1' : u i ≤ 1 := hu1 ▸ single_le_sum (fun j _ => hu0 j) (mem_univ i)
            exact log_le_log (by positivity) (by nlinarith)
      _ = log d := by rw [← sum_mul, hu1, one_mul]
  have h2 : 1 / (4 * (1 / 4) * (1 / 2)) = (2 : ℝ) := by norm_num
  have h3 : (∑ i, u i * log (d * u i)) / (1 / (2 * R ^ 2) * (1 / 2)) =
      4 * R ^ 2 * ∑ i, u i * log (d * u i) := by
    generalize (∑ i, u i * log (d * u i)) = K
    field_simp
    ring
  rw [h2, h3] at h
  nlinarith [hKL, hR2]

end Cslib.MachineLearning.ExponentiatedGradientRegression
