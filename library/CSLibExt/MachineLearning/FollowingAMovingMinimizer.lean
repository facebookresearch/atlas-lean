/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineConvexLowerBound
public import MathlibExt.Analysis.Convex.GradientDescentStronglyConvex

/-!
# Following a moving minimizer

The minimizer of the loss may move from round to round. This file bounds how far an iterative
method stays from it, and what the movement costs.

* If one step brings the iterate closer to the current minimizer by a factor `ρ`, `0 ≤ ρ < 1`,
  `‖x_{t+1} - u_t‖ ≤ ρ ‖x_t - u_t‖`, and the minimizer moves by at most `v` per step, then
  `‖x_t - u_t‖ ≤ ρ^t ‖x_0 - u_0‖ + v (1 - ρ^t) / (1 - ρ) ≤ ρ^t ‖x_0 - u_0‖ + v / (1 - ρ)`: the
  error does not accumulate, and stays of the order of the drift per step.
* The bound is attained: for the losses `(L / 2) (x - v t)²` on the real line and gradient steps of
  size `η` with `0 < η` and `0 < η L ≤ 1`, from `x_0 = 0`, one step contracts the distance to the
  minimizer `v t` exactly by `ρ = 1 - η L`, the error is `v (1 - ρ^t) / (1 - ρ)` at every round and
  tends to `v / (1 - ρ)`, and the regret against the minimizers after `T` rounds is at least
  `(L / 2) (v / (1 - ρ))² (T - 2 / (1 - ρ))`, linear in `T` when `v ≠ 0`.
* Gradient steps on `m`-strongly convex differentiable losses with `K`-Lipschitz gradient, with
  `η > 0` and `η K² < 2 m`, contract the distance to the point where the gradient vanishes by
  `ρ = √(1 - 2 η m + η² K²) < 1`; if these points move by at most `v` per step, the excess loss at
  round `t` is at most `(K / 2) (ρ^t ‖x_0 - u_0‖ + v / (1 - ρ))²`.
* On `[-1, 1]` with losses `f_t(x) = -ε_t x` and fair signs `ε_t = ±1`, every deterministic online
  learner over `n + 1` rounds has regret `n + 1` on average over the sign sequences, against the
  best point `u_t = ε_t` of each round; the path length of these comparators is at most `2 n`.

## Statements

* `tracking_error_le`: following a moving minimizer.
* `moving_quadratic_tracking`: the bound is attained, and the regret grows linearly.
* `gradient_step_tracking_error_le`: gradient steps on moving strongly convex smooth losses.
* `moving_comparators_mean_regret`: comparators equal to the best point of each round.

## References

* M. Zinkevich, *Online Convex Programming and Generalized Infinitesimal Gradient Ascent*,
  Proceedings of the Twentieth International Conference on Machine Learning (ICML), 2003 (not
  read; unverified).
-/

@[expose] public section

open Finset Filter Topology MathlibExt.Analysis.Convex.GradientDescentStronglyConvex

namespace Cslib.MachineLearning.FollowingAMovingMinimizer

/-- **A contraction toward a moving minimizer keeps the error below the contracted initial error
plus the drift times (1 − ρ^t)/(1 − ρ).** Let $E$ be a normed group, $(x_t)$ and $(u_t)$
sequences in $E$, and $\rho$ and $v$ real numbers with $0 \le \rho < 1$, such that
$\|x_{t+1} - u_t\| \le \rho \|x_t - u_t\|$ and $\|u_{t+1} - u_t\| \le v$ for every $t$. Then for
every $t$:

1. $\|x_t - u_t\| \le \rho^t \|x_0 - u_0\| + v (1 - \rho^t) / (1 - \rho)$;
2. $\rho^t \|x_0 - u_0\| + v (1 - \rho^t) / (1 - \rho) \le \rho^t \|x_0 - u_0\| + v / (1 - \rho)$.

Source: derived here. Background: M. Zinkevich, *Online Convex Programming and Generalized
Infinitesimal Gradient Ascent*, Proceedings of the Twentieth International Conference on Machine
Learning (ICML), 2003 (not read; unverified). -/
theorem tracking_error_le {E : Type*} [NormedAddCommGroup E] (x u : ℕ → E) {ρ v : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hstep : ∀ t, ‖x (t + 1) - u t‖ ≤ ρ * ‖x t - u t‖)
    (hdrift : ∀ t, ‖u (t + 1) - u t‖ ≤ v) (t : ℕ) :
    ‖x t - u t‖ ≤ ρ ^ t * ‖x 0 - u 0‖ + v * (1 - ρ ^ t) / (1 - ρ) ∧
      ρ ^ t * ‖x 0 - u 0‖ + v * (1 - ρ ^ t) / (1 - ρ) ≤ ρ ^ t * ‖x 0 - u 0‖ + v / (1 - ρ) := by
  have hv : 0 ≤ v := (norm_nonneg _).trans (hdrift 0)
  have h1ρ : 0 < 1 - ρ := by linarith
  -- One step: the error grows by at most the drift after contracting.
  have hrec : ∀ t, ‖x (t + 1) - u (t + 1)‖ ≤ ρ * ‖x t - u t‖ + v := fun t ↦ by
    calc ‖x (t + 1) - u (t + 1)‖ = ‖(x (t + 1) - u t) - (u (t + 1) - u t)‖ := by
          congr 1; abel
      _ ≤ ‖x (t + 1) - u t‖ + ‖u (t + 1) - u t‖ := norm_sub_le _ _
      _ ≤ ρ * ‖x t - u t‖ + v := add_le_add (hstep t) (hdrift t)
  refine ⟨?_, ?_⟩
  · induction t with
    | zero => simp
    | succ t ih =>
      calc ‖x (t + 1) - u (t + 1)‖ ≤ ρ * ‖x t - u t‖ + v := hrec t
        _ ≤ ρ * (ρ ^ t * ‖x 0 - u 0‖ + v * (1 - ρ ^ t) / (1 - ρ)) + v := by
            have := mul_le_mul_of_nonneg_left ih hρ0
            linarith
        _ = ρ ^ (t + 1) * ‖x 0 - u 0‖ + v * (1 - ρ ^ (t + 1)) / (1 - ρ) := by
            field_simp
            ring
  · have hpow : 0 ≤ ρ ^ t := pow_nonneg hρ0 t
    have : v * (1 - ρ ^ t) / (1 - ρ) ≤ v / (1 - ρ) :=
      div_le_div_of_nonneg_right (by nlinarith) h1ρ.le
    linarith

/-- **Gradient steps on a quadratic loss whose minimizer moves at constant speed attain the bound
v(1 − ρ^t)/(1 − ρ), and their regret grows linearly when the speed is not 0.** Let $L$, $\eta$ and
$v$ be real numbers with $\eta > 0$, $L > 0$ and $\eta L \le 1$, and $\rho = 1 - \eta L$. For every
$t$ let $f_t(y) = (L/2)(y - vt)^2$ on the real line, with minimizer $u_t = vt$, and let $x_0 = 0$
and $x_{t+1} = x_t - \eta f_t'(x_t) = x_t - \eta L (x_t - vt)$. Then:

1. $|x_{t+1} - u_t| = \rho |x_t - u_t|$ for every $t$;
2. $|u_{t+1} - u_t| = |v|$ for every $t$;
3. $u_t - x_t = v (1 - \rho^t) / (1 - \rho)$ for every $t$;
4. $u_t - x_t$ tends to $v / (1 - \rho)$ as $t \to \infty$;
5. for every $T$,
   $\sum_{t < T} (f_t(x_t) - f_t(u_t)) \ge (L/2) (v / (1 - \rho))^2 (T - 2 / (1 - \rho))$.

Source: derived here. Background: M. Zinkevich, *Online Convex Programming and Generalized
Infinitesimal Gradient Ascent*, Proceedings of the Twentieth International Conference on Machine
Learning (ICML), 2003 (not read; unverified). -/
theorem moving_quadratic_tracking {L η v : ℝ} (hη : 0 < η) (hL : 0 < L) (hηL : η * L ≤ 1)
    (x : ℕ → ℝ) (hx0 : x 0 = 0) (hx : ∀ t : ℕ, x (t + 1) = x t - η * (L * (x t - v * t))) :
    let ρ := 1 - η * L
    (∀ t : ℕ, |x (t + 1) - v * t| = ρ * |x t - v * t|) ∧
    (∀ t : ℕ, |v * (t + 1 : ℕ) - v * t| = |v|) ∧
    (∀ t : ℕ, v * t - x t = v * (1 - ρ ^ t) / (1 - ρ)) ∧
    Tendsto (fun t : ℕ ↦ v * t - x t) atTop (𝓝 (v / (1 - ρ))) ∧
    ∀ T : ℕ, L / 2 * (v / (1 - ρ)) ^ 2 * (T - 2 / (1 - ρ)) ≤
      ∑ t ∈ range T, L / 2 * (x t - v * t) ^ 2 := by
  intro ρ
  have hρ0 : 0 ≤ ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; nlinarith
  have h1ρ : 0 < 1 - ρ := by linarith
  -- The step towards the current minimizer: `x_{t+1} - v t = ρ (x_t - v t)`.
  have hstep : ∀ t : ℕ, x (t + 1) - v * t = ρ * (x t - v * t) := fun t ↦ by
    rw [hx t]; simp only [ρ]; ring
  -- The error: `v t - x_t = v (1 - ρ^t) / (1 - ρ)`.
  have herr : ∀ t : ℕ, v * t - x t = v * (1 - ρ ^ t) / (1 - ρ) := by
    intro t
    induction t with
    | zero => simp [hx0]
    | succ t ih =>
      have h := hstep t
      push_cast
      have e : v * ((t : ℝ) + 1) - x (t + 1) = v + ρ * (v * t - x t) := by linarith
      rw [e, ih]
      field_simp
      ring
  refine ⟨fun t ↦ by rw [hstep t, abs_mul, abs_of_nonneg hρ0], fun t ↦ by
    push_cast; rw [show v * ((t : ℝ) + 1) - v * t = v by ring], herr, ?_, fun T ↦ ?_⟩
  · -- The limit, from `ρ^t → 0`.
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_sub 1 |>.const_mul v
      |>.div_const (1 - ρ)
    simp only [sub_zero, mul_one] at h
    exact h.congr fun t ↦ by rw [herr t, mul_sub, mul_one]
  · -- The regret: `(1 - ρ^t)² ≥ 1 - 2 ρ^t` and `∑_{t < T} ρ^t ≤ 1 / (1 - ρ)`.
    have hgeom : ∑ t ∈ range T, ρ ^ t ≤ 1 / (1 - ρ) := by
      rw [geom_sum_eq hρ1.ne, show (ρ ^ T - 1) / (ρ - 1) = (1 - ρ ^ T) / (1 - ρ) by
        have : ρ - 1 ≠ 0 := by linarith
        have : 1 - ρ ≠ 0 := by linarith
        field_simp
        ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0 T]) h1ρ.le
    have hterm : ∀ t ∈ range T, L / 2 * (v / (1 - ρ)) ^ 2 * (1 - 2 * ρ ^ t) ≤
        L / 2 * (x t - v * t) ^ 2 := fun t _ ↦ by
      have e : (x t - v * t) ^ 2 = (v / (1 - ρ)) ^ 2 * (1 - ρ ^ t) ^ 2 := by
        rw [show x t - v * t = -(v * t - x t) by ring, neg_sq, herr t]
        field_simp
      rw [e]
      have : 1 - 2 * ρ ^ t ≤ (1 - ρ ^ t) ^ 2 := by nlinarith [sq_nonneg (ρ ^ t)]
      have hc : 0 ≤ L / 2 * (v / (1 - ρ)) ^ 2 := by positivity
      nlinarith
    calc L / 2 * (v / (1 - ρ)) ^ 2 * (T - 2 / (1 - ρ))
        ≤ L / 2 * (v / (1 - ρ)) ^ 2 * (T - 2 * ∑ t ∈ range T, ρ ^ t) := by
          have hc : 0 ≤ L / 2 * (v / (1 - ρ)) ^ 2 := by positivity
          refine mul_le_mul_of_nonneg_left ?_ hc
          have : 2 * ∑ t ∈ range T, ρ ^ t ≤ 2 / (1 - ρ) := by
            rw [show 2 / (1 - ρ) = 2 * (1 / (1 - ρ)) by ring]; linarith
          linarith
      _ = ∑ t ∈ range T, L / 2 * (v / (1 - ρ)) ^ 2 * (1 - 2 * ρ ^ t) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
          simp
      _ ≤ ∑ t ∈ range T, L / 2 * (x t - v * t) ^ 2 := Finset.sum_le_sum hterm

/-- **Gradient steps on moving strongly convex smooth losses follow their minimizers, with an excess
loss that does not accumulate.** Let $E$ be a real Hilbert space, $m$, $\eta$ and $v$ real
numbers and $K \ge 0$, with $\eta > 0$ and $\eta K^2 < 2m$. For every $t$ let
$f_t : E \to \mathbb{R}$ be $m$-strongly convex and differentiable, with a $K$-Lipschitz gradient,
and $u_t$ a point where the gradient of $f_t$ vanishes, with $\|u_{t+1} - u_t\| \le v$. Let
$x_{t+1} = x_t - \eta \nabla f_t(x_t)$ and $\rho = \sqrt{1 - 2\eta m + \eta^2 K^2}$. Then:

1. $0 \le \rho < 1$;
2. $\|x_{t+1} - u_t\| \le \rho \|x_t - u_t\|$ for every $t$;
3. $\|x_t - u_t\| \le \rho^t \|x_0 - u_0\| + v / (1 - \rho)$ for every $t$;
4. $f_t(x_t) - f_t(u_t) \le (K/2) (\rho^t \|x_0 - u_0\| + v / (1 - \rho))^2$ for every $t$.

Source: derived here. Background: M. Zinkevich, *Online Convex Programming and Generalized
Infinitesimal Gradient Ascent*, Proceedings of the Twentieth International Conference on Machine
Learning (ICML), 2003 (not read; unverified). -/
theorem gradient_step_tracking_error_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m η v : ℝ} {K : NNReal} (hη : 0 < η)
    (hηK : η * (K : ℝ) ^ 2 < 2 * m) (f : ℕ → E → ℝ) (hf : ∀ t, StrongConvexOn Set.univ m (f t))
    (hdiff : ∀ t, Differentiable ℝ (f t)) (hsmooth : ∀ t, LipschitzWith K (gradient (f t)))
    (u : ℕ → E) (hu : ∀ t, gradient (f t) (u t) = 0) (hdrift : ∀ t, ‖u (t + 1) - u t‖ ≤ v)
    (x : ℕ → E) (hx : ∀ t, x (t + 1) = x t - η • gradient (f t) (x t)) :
    let ρ := Real.sqrt (1 - 2 * η * m + η ^ 2 * (K : ℝ) ^ 2)
    0 ≤ ρ ∧ ρ < 1 ∧ (∀ t, ‖x (t + 1) - u t‖ ≤ ρ * ‖x t - u t‖) ∧
      (∀ t, ‖x t - u t‖ ≤ ρ ^ t * ‖x 0 - u 0‖ + v / (1 - ρ)) ∧
      ∀ t, f t (x t) - f t (u t) ≤ K / 2 * (ρ ^ t * ‖x 0 - u 0‖ + v / (1 - ρ)) ^ 2 := by
  intro ρ
  set a := 1 - 2 * η * m + η ^ 2 * (K : ℝ) ^ 2 with ha
  have ha1 : a < 1 := by
    have : η * (η * (K : ℝ) ^ 2 - 2 * m) < 0 := mul_neg_of_pos_of_neg hη (by linarith)
    nlinarith
  have hρ1 : ρ < 1 := by
    rcases le_or_gt a 0 with h | h
    · change Real.sqrt a < 1
      rw [Real.sqrt_eq_zero'.2 h]; norm_num
    · exact (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact ha1)
  -- One gradient step contracts the distance to the current minimizer by `ρ`.
  have hstep : ∀ t, ‖x (t + 1) - u t‖ ≤ ρ * ‖x t - u t‖ := fun t ↦ by
    set y := x t with hy
    set w := u t with hw
    set g := gradient (f t) y with hg
    have hgy : HasGradientAt (f t) g y := (hdiff t y).hasGradientAt
    have hgw : HasGradientAt (f t) (gradient (f t) w) w := (hdiff t w).hasGradientAt
    rw [hu t] at hgw
    have h1 := add_inner_add_le_of_strongConvexOn (hf t) (Set.mem_univ y) (Set.mem_univ w) hgy
    have h2 := add_inner_add_le_of_strongConvexOn (hf t) (Set.mem_univ w) (Set.mem_univ y) hgw
    simp only [inner_zero_left, add_zero] at h2
    -- Strong monotonicity: `⟪g, y - w⟫ ≥ m ‖y - w‖²`.
    have hmono : m * ‖y - w‖ ^ 2 ≤ inner ℝ g (y - w) := by
      have e : inner ℝ g (w - y) = -inner ℝ g (y - w) := by
        rw [← inner_neg_right, neg_sub]
      rw [e, norm_sub_rev w y] at h1
      linarith
    -- Lipschitz gradient: `‖g‖ ≤ K ‖y - w‖`.
    have hlip : ‖g‖ ≤ K * ‖y - w‖ := by
      have := (hsmooth t).dist_le_mul y w
      rw [dist_eq_norm, dist_eq_norm, hu t, sub_zero] at this
      exact this
    have hsq : ‖x (t + 1) - w‖ ^ 2 ≤ a * ‖y - w‖ ^ 2 := by
      rw [hx t]
      have e : y - η • g - w = (y - w) - η • g := by abel
      rw [e, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hη,
        real_inner_comm]
      have hg2 : ‖g‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖y - w‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
      have h3 := mul_le_mul_of_nonneg_left hmono (by linarith : (0 : ℝ) ≤ 2 * η)
      have h4 := mul_le_mul_of_nonneg_left hg2 (sq_nonneg η)
      have e2 : (η * ‖g‖) ^ 2 = η ^ 2 * ‖g‖ ^ 2 := by ring
      rw [e2, ha]
      linarith
    calc ‖x (t + 1) - w‖ = Real.sqrt (‖x (t + 1) - w‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (a * ‖y - w‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ρ * ‖y - w‖ := by
          rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have htrack : ∀ t, ‖x t - u t‖ ≤ ρ ^ t * ‖x 0 - u 0‖ + v / (1 - ρ) := fun t ↦ by
    obtain ⟨h1, h2⟩ := tracking_error_le x u hρ0 hρ1 hstep hdrift t
    exact h1.trans h2
  refine ⟨hρ0, hρ1, hstep, htrack, fun t ↦ ?_⟩
  -- The loss exceeds its minimum by at most `K / 2` times the squared distance.
  have hdesc := MetaMathlibExt.gradientDescent_descent_lemma (f := f t) K.2 (hdiff t)
    (hsmooth t) (u t) (x t - u t)
  rw [hu t, inner_zero_left, add_zero, add_sub_cancel] at hdesc
  have hsq : ‖x t - u t‖ ^ 2 ≤ (ρ ^ t * ‖x 0 - u 0‖ + v / (1 - ρ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (htrack t) 2
  have hK : (0 : ℝ) ≤ K / 2 := by positivity
  have := mul_le_mul_of_nonneg_left hsq hK
  exact (sub_le_iff_le_add'.2 hdesc).trans this

open Cslib.MachineLearning.OnlineConvexLowerBound BooleanCube in
/-- **Against the best point of each round, every deterministic online learner has mean regret n +
1 over n + 1 rounds of linear losses with fair signs.** Consider $n + 1$ rounds on $[-1, 1]$ with
the losses $f_t(x) = -\varepsilon_t x$, where $\varepsilon_t = 1$ if $\sigma_t$ is true and $-1$
otherwise, for a sequence $\sigma$ of true or false values. A deterministic online learner plays at
round $t$ a real number $x_t$ that depends only on $\sigma_0, \dots, \sigma_{t-1}$. Then for every
such learner:

1. the regret $\sum_t (f_t(x_t) - f_t(u_t))$ against $u_t = \varepsilon_t$, the minimizer of $f_t$
   on $[-1, 1]$, has mean $n + 1$ over the $2^{n+1}$ sequences $\sigma$;
2. for every sequence $\sigma$, the path length of the comparators is at most $2n$:
   $\sum_{t < n} |u_{t+1} - u_t| \le 2n$.

Source: derived here. Background: M. Zinkevich, *Online Convex Programming and Generalized
Infinitesimal Gradient Ascent*, Proceedings of the Twentieth International Conference on Machine
Learning (ICML), 2003 (not read; unverified). -/
theorem moving_comparators_mean_regret (n : ℕ) (A : ∀ t : ℕ, (Fin t → Bool) → ℝ) :
    (∑ σ : Fin (n + 1) → Bool, ∑ t, (-cubeVal (σ t) * playAt (n + 1) A σ t -
        -cubeVal (σ t) * cubeVal (σ t))) / 2 ^ (n + 1) = n + 1 ∧
      ∀ σ : Fin (n + 1) → Bool,
        ∑ t : Fin n, |cubeVal (σ t.succ) - cubeVal (σ t.castSucc)| ≤ 2 * n := by
  -- The plays have mean zero against the signs, summed over all sign sequences.
  have hzero : ∑ σ : Fin (n + 1) → Bool, ∑ t, cubeVal (σ t) * playAt (n + 1) A σ t = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun t _ ↦ online_play_expectation_zero (n + 1) A t
  -- The regret against `u_t = ε_t` is `(n + 1) - ∑_t ε_t x_t`.
  have hreg : ∀ σ : Fin (n + 1) → Bool,
      ∑ t, (-cubeVal (σ t) * playAt (n + 1) A σ t - -cubeVal (σ t) * cubeVal (σ t)) =
        (n + 1) - ∑ t, cubeVal (σ t) * playAt (n + 1) A σ t := fun σ ↦ by
    simp only [neg_mul, sub_neg_eq_add, cubeVal_mul_self, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    push_cast
    ring
  refine ⟨?_, fun σ ↦ ?_⟩
  · simp only [hreg, Finset.sum_sub_distrib, hzero, sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  · calc ∑ t : Fin n, |cubeVal (σ t.succ) - cubeVal (σ t.castSucc)| ≤ ∑ _t : Fin n, (2 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ by
            calc |cubeVal (σ t.succ) - cubeVal (σ t.castSucc)|
                ≤ |cubeVal (σ t.succ)| + |cubeVal (σ t.castSucc)| := abs_sub _ _
              _ = 2 := by rw [abs_cubeVal, abs_cubeVal]; norm_num
      _ = 2 * n := by simp; ring

end Cslib.MachineLearning.FollowingAMovingMinimizer
