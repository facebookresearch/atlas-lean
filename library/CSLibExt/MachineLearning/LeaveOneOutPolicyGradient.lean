/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# A policy-gradient estimate that corrects a critic with one return

In one state, the policy gradient `G = ∑ a, Q^π(a) g_a`, with `g_a` the gradient of the probability
of the action `a` under the target policy, is estimated from one action `A` drawn from a behaviour
law `μ`, one return `R` whose mean given the action is `Q^π(A)`, and a critic `Q` for all the
actions:
`Ĝ_β = β(A) (R - Q(A)) g_A + ∑ b, Q(b) g_b` (`estimate`). The return is modelled by a finite noise
space: given the action `a`, the noise `ω` has the law `w(a, ·)` and the return is `R(a, ω)`, with
mean `Q^π(a)` (`trueQ`) and variance `v(a)` (`returnVar`). Write `e(a) = Q(a) - Q^π(a)` for the
error of the critic.

* `leaveOneOut_bias_variance`: the bias is `∑ a, (1 - μ(a) β(a)) e(a) g_a`; the variance is
  `∑ a, μ(a) β(a)² (v(a) + e(a)²) ‖g_a‖² - ‖∑ a, μ(a) β(a) e(a) g_a‖²`; and for the truncated
  coefficients `β(a) = min(c, 1/μ(a))` the bias is at most
  `∑_{c μ(a) < 1} (1 - c μ(a)) |e(a)| ‖g_a‖`, the first term of the variance is at most
  `c ∑ a, (v(a) + e(a)²) ‖g_a‖²`, and there is no bias when `c μ(a) ≥ 1` for every action.
* `leaveOneOut_best_coefficient`: for pairwise orthogonal vectors `g_a`, the mean squared error is a
  sum over the actions, and it is smallest for `β*(a) = e(a)² / (e(a)² + v(a))`, the share of the
  squared critic error in the mean squared distance `e(a)² + v(a)` between the return and the
  critic; it does not depend on `μ`.

Orthogonality holds when the vectors `g_a` are the unit vectors of `ℝ^A`: then `G` is the vector of
the action values, and the estimate is a critic whose entry of the visited action is corrected by
the return. It does not hold for a policy gradient: the probabilities of a policy sum to `1`, so
their gradients sum to `0`, and vectors that are pairwise orthogonal and sum to `0` all vanish.
There the errors of different actions interact, and `β*` need not be the best choice.

The bias and the variance come from the conditional mean `β(a) (Q^π(a) - Q(a)) g_a` and the
conditional second moment `β(a)² (v(a) + e(a)²) ‖g_a‖²` of the correction term. For the truncated
coefficients, `1 - μ(a) β(a)` is `0` when `c μ(a) ≥ 1` and at most `1 - c μ(a)` in absolute value
otherwise, and `μ(a) β(a)² ≤ c`; this holds for weights `μ(a)` of any sign. For orthogonal vectors,
the error of the action `a` is `e² - 2 μ β e² + μ β² (v + e²)`, which exceeds its value at `β*` by
`μ (e² + v) (β - β*)²`.

## References

* A. Gruslys, W. Dabney, M. G. Azar, B. Piot, M. G. Bellemare and R. Munos, *The Reactor: A Fast and
  Sample-Efficient Actor-Critic Agent for Reinforcement Learning*, International Conference on
  Learning Representations (ICLR), 2018 (read: Section 3.1 and its appendix).
-/

@[expose] public section

open Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace Cslib.MachineLearning.LeaveOneOutPolicyGradient

variable {A Ω E : Type*} [Fintype A] [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The estimate -/

-- The action value `Q^π(a)`: the mean of the return given the action.
@[nolint docBlame]
def trueQ (w R : A → Ω → ℝ) (a : A) : ℝ := ∑ ω, w a ω * R a ω

-- The variance of the return given the action.
@[nolint docBlame]
def returnVar (w R : A → Ω → ℝ) (a : A) : ℝ := ∑ ω, w a ω * (R a ω - trueQ w R a) ^ 2

-- The estimate `β(a) (R - Q(a)) g_a + ∑ b, Q(b) g_b` from the action `a` and the noise `ω`.
@[nolint docBlame]
def estimate (β Q : A → ℝ) (g : A → E) (R : A → Ω → ℝ) (a : A) (ω : Ω) : E :=
  (β a * (R a ω - Q a)) • g a + ∑ b, Q b • g b

-- The policy gradient `∑ a, Q^π(a) g_a`.
@[nolint docBlame]
def pgTarget (w R : A → Ω → ℝ) (g : A → E) : E := ∑ a, trueQ w R a • g a

-- The mean of the estimate under the behaviour law `μ` and the noise law `w`.
@[nolint docBlame]
def meanEst (μ : A → ℝ) (w : A → Ω → ℝ) (β Q : A → ℝ) (g : A → E) (R : A → Ω → ℝ) : E :=
  ∑ a, ∑ ω, (μ a * w a ω) • estimate β Q g R a ω

-- The variance of the estimate.
@[nolint docBlame]
def varEst (μ : A → ℝ) (w : A → Ω → ℝ) (β Q : A → ℝ) (g : A → E) (R : A → Ω → ℝ) : ℝ :=
  ∑ a, ∑ ω, μ a * w a ω * ‖estimate β Q g R a ω - meanEst μ w β Q g R‖ ^ 2

-- The mean squared error of the estimate.
@[nolint docBlame]
def mseEst (μ : A → ℝ) (w : A → Ω → ℝ) (β Q : A → ℝ) (g : A → E) (R : A → Ω → ℝ) : ℝ :=
  ∑ a, ∑ ω, μ a * w a ω * ‖estimate β Q g R a ω - pgTarget w R g‖ ^ 2

/-! ### Moments -/

-- The weights `μ a w a ω` sum to `1`.
private theorem sum_sum_weights {μ : A → ℝ} {w : A → Ω → ℝ} (hμ : ∑ a, μ a = 1)
    (hw : ∀ a, ∑ ω, w a ω = 1) : ∑ a, ∑ ω, μ a * w a ω = 1 := by
  simp only [← mul_sum, hw, mul_one, hμ]

-- `E ‖X - y‖² = E ‖X‖² - 2 ⟪E X, y⟫ + ‖y‖²`.
private theorem sum_sum_norm_sub_sq {μ : A → ℝ} {w : A → Ω → ℝ} (hμ : ∑ a, μ a = 1)
    (hw : ∀ a, ∑ ω, w a ω = 1) (X : A → Ω → E) (y : E) :
    ∑ a, ∑ ω, μ a * w a ω * ‖X a ω - y‖ ^ 2 =
      ∑ a, ∑ ω, μ a * w a ω * ‖X a ω‖ ^ 2 -
        2 * ⟪∑ a, ∑ ω, (μ a * w a ω) • X a ω, y⟫ + ‖y‖ ^ 2 := by
  have h1 : ⟪∑ a, ∑ ω, (μ a * w a ω) • X a ω, y⟫ = ∑ a, ∑ ω, μ a * w a ω * ⟪X a ω, y⟫ := by
    simp only [sum_inner, inner_smul_left, conj_trivial]
  have h2 : ∑ a, ∑ ω, μ a * w a ω * ‖y‖ ^ 2 = ‖y‖ ^ 2 := by
    simp only [← sum_mul, sum_sum_weights hμ hw, one_mul]
  rw [h1, ← h2, mul_sum]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun ω _ ↦ ?_
  rw [norm_sub_sq_real]
  ring

-- The mean of `(β a (R - Q a)) • g a` is `∑ a, (μ a β a (Q^π a - Q a)) • g a`.
private theorem mean_correction {μ : A → ℝ} {w : A → Ω → ℝ} (hw : ∀ a, ∑ ω, w a ω = 1)
    (β Q : A → ℝ) (g : A → E) (R : A → Ω → ℝ) :
    ∑ a, ∑ ω, (μ a * w a ω) • ((β a * (R a ω - Q a)) • g a) =
      ∑ a, (μ a * β a * (trueQ w R a - Q a)) • g a := by
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [smul_smul, ← sum_smul]
  congr 1
  have : ∑ ω, w a ω * (R a ω - Q a) = trueQ w R a - Q a := by
    simp only [trueQ, mul_sub, sum_sub_distrib, ← sum_mul, hw, one_mul]
  rw [← this, mul_sum]
  exact sum_congr rfl fun ω _ ↦ by ring

-- The mean of the estimate.
private theorem meanEst_eq {μ : A → ℝ} {w : A → Ω → ℝ} (hμ : ∑ a, μ a = 1)
    (hw : ∀ a, ∑ ω, w a ω = 1) (β Q : A → ℝ) (g : A → E) (R : A → Ω → ℝ) :
    meanEst μ w β Q g R =
      ∑ a, (μ a * β a * (trueQ w R a - Q a)) • g a + ∑ b, Q b • g b := by
  rw [← mean_correction hw β Q g R]
  simp only [meanEst, estimate, smul_add, sum_add_distrib]
  congr 1
  simp only [← sum_smul, sum_sum_weights hμ hw, one_smul]

omit [Fintype A] in
-- The second moment of the return around the critic: `∑ w (R - Q)² = v + (Q^π - Q)²`.
private theorem sum_mul_sub_sq {w : A → Ω → ℝ} (hw : ∀ a, ∑ ω, w a ω = 1) (R : A → Ω → ℝ)
    (Q : A → ℝ) (a : A) :
    ∑ ω, w a ω * (R a ω - Q a) ^ 2 = returnVar w R a + (Q a - trueQ w R a) ^ 2 := by
  have h0 : ∑ ω, w a ω * (R a ω - trueQ w R a) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw, one_mul, trueQ, sub_self]
  have e : ∀ ω, w a ω * (R a ω - Q a) ^ 2 = w a ω * (R a ω - trueQ w R a) ^ 2 +
      2 * (trueQ w R a - Q a) * (w a ω * (R a ω - trueQ w R a)) + (Q a - trueQ w R a) ^ 2 * w a ω :=
    fun ω ↦ by ring
  simp only [e, sum_add_distrib, ← mul_sum, h0, mul_zero, add_zero, hw, mul_one, returnVar]

/-! ### Truncated coefficients -/

-- Below the threshold, `|1 - m min(c, 1/m)| ≤ 1 - c m`.
private theorem abs_one_sub_mul_min_le {c m : ℝ} (hc : 0 ≤ c) (hm : c * m < 1) :
    |1 - m * min c m⁻¹| ≤ 1 - c * m := by
  rcases lt_trichotomy m 0 with h | h | h
  · have hmin : min c m⁻¹ = m⁻¹ := min_eq_right ((inv_neg''.2 h).le.trans hc)
    rw [hmin, mul_inv_cancel₀ h.ne, sub_self, abs_zero]
    nlinarith
  · subst h
    simp [hc]
  · have hcm : c < m⁻¹ := by
      rw [← one_div, lt_div_iff₀ h]
      linarith
    rw [min_eq_left hcm.le, abs_of_nonneg (by nlinarith), mul_comm]

-- Above the threshold, `1 - m min(c, 1/m) = 0`.
private theorem one_sub_mul_min_eq_zero {c m : ℝ} (hc : 0 ≤ c) (hm : 1 ≤ c * m) :
    1 - m * min c m⁻¹ = 0 := by
  have hm0 : 0 < m := by
    by_contra h
    push Not at h
    nlinarith
  have hle : m⁻¹ ≤ c := by
    rw [inv_le_iff_one_le_mul₀' hm0]; linarith
  rw [min_eq_right hle, mul_inv_cancel₀ hm0.ne', sub_self]

-- `m min(c, 1/m)² ≤ c`.
private theorem mul_min_sq_le {c m : ℝ} (hc : 0 ≤ c) : m * min c m⁻¹ ^ 2 ≤ c := by
  rcases lt_trichotomy m 0 with h | h | h
  · have hmin : min c m⁻¹ = m⁻¹ := min_eq_right ((inv_neg''.2 h).le.trans hc)
    rw [hmin, sq, ← mul_assoc, mul_inv_cancel₀ h.ne, one_mul]
    exact (inv_neg''.2 h).le.trans hc
  · subst h; simp [hc]
  · have h0 : 0 ≤ min c m⁻¹ := le_min hc (inv_pos.2 h).le
    have h1 : m * min c m⁻¹ ≤ 1 := by
      calc m * min c m⁻¹ ≤ m * m⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) h.le
        _ = 1 := mul_inv_cancel₀ h.ne'
    calc m * min c m⁻¹ ^ 2 = (m * min c m⁻¹) * min c m⁻¹ := by ring
      _ ≤ 1 * min c m⁻¹ := mul_le_mul_of_nonneg_right h1 h0
      _ ≤ c := by rw [one_mul]; exact min_le_left _ _

/-! ### Bias, variance and truncation -/

/-- **The bias and the variance of a policy-gradient estimate that corrects a critic with one
return, and their control by truncated coefficients.** Let $A$ be a finite set of actions,
$\mu(a)$ real weights of a behaviour law with $\sum_a \mu(a) = 1$, and for every action $a$ let
the return be $R(a, \omega)$ for $\omega$ in a finite set, with real weights $w(a, \omega)$,
$\sum_\omega w(a, \omega) = 1$. Let $Q^\pi(a) = \sum_\omega w(a, \omega) R(a, \omega)$,
$v(a) = \sum_\omega w(a, \omega) (R(a, \omega) - Q^\pi(a))^2$, $Q : A \to \mathbb{R}$ a critic,
$e(a) = Q(a) - Q^\pi(a)$, and $g_a$ vectors of a real inner product space (the gradients of the
probabilities of the actions under the target policy). For coefficients $\beta : A \to \mathbb{R}$
the estimate from the action $a$ and the noise $\omega$ is
$$\hat G_\beta(a, \omega) = \beta(a) \bigl(R(a, \omega) - Q(a)\bigr) g_a + \sum_b Q(b) g_b,$$
and $G = \sum_a Q^\pi(a) g_a$. Means and variances are taken under the weights
$\mu(a) w(a, \omega)$.

1. $\mathbb{E}\hat G_\beta - G = \sum_a \bigl(1 - \mu(a)\beta(a)\bigr) e(a) g_a$.
2. $\mathbb{E}\|\hat G_\beta - \mathbb{E}\hat G_\beta\|^2 = \sum_a \mu(a) \beta(a)^2
   \bigl(v(a) + e(a)^2\bigr) \|g_a\|^2 - \bigl\|\sum_a \mu(a) \beta(a) e(a) g_a\bigr\|^2$.
3. Let $c \ge 0$ and $\beta_c(a) = \min(c, 1/\mu(a))$, with $1/0 = 0$. Then
   $\|\mathbb{E}\hat G_{\beta_c} - G\| \le \sum_{a : c\mu(a) < 1} (1 - c\mu(a)) |e(a)| \|g_a\|$;
   if the weights $w$ are nonnegative, the first sum of item 2 for $\beta_c$ is at most
   $c \sum_a (v(a) + e(a)^2) \|g_a\|^2$; and if $c \mu(a) \ge 1$ for every action, then
   $\mathbb{E}\hat G_{\beta_c} = G$.

Source: A. Gruslys, W. Dabney, M. G. Azar, B. Piot, M. G. Bellemare and R. Munos, *The Reactor:
A Fast and Sample-Efficient Actor-Critic Agent for Reinforcement Learning*, International
Conference on Learning Representations (ICLR), 2018 (read: Section 3.1 and its appendix), who
define the estimate and give its bias. Derived here: the variance and the truncation bounds. -/
theorem leaveOneOut_bias_variance (μ : A → ℝ) (w R : A → Ω → ℝ) (Q : A → ℝ) (g : A → E)
    (hμ : ∑ a, μ a = 1) (hw : ∀ a, ∑ ω, w a ω = 1) :
    (∀ β : A → ℝ, meanEst μ w β Q g R - pgTarget w R g =
      ∑ a, ((1 - μ a * β a) * (Q a - trueQ w R a)) • g a) ∧
    (∀ β : A → ℝ, varEst μ w β Q g R =
      ∑ a, μ a * β a ^ 2 * (returnVar w R a + (Q a - trueQ w R a) ^ 2) * ‖g a‖ ^ 2 -
        ‖∑ a, (μ a * β a * (Q a - trueQ w R a)) • g a‖ ^ 2) ∧
    ∀ c : ℝ, 0 ≤ c →
      ‖meanEst μ w (fun a ↦ min c (μ a)⁻¹) Q g R - pgTarget w R g‖ ≤
          ∑ a ∈ univ.filter (fun a ↦ c * μ a < 1), (1 - c * μ a) * |Q a - trueQ w R a| * ‖g a‖ ∧
      ((∀ a ω, 0 ≤ w a ω) →
        ∑ a, μ a * min c (μ a)⁻¹ ^ 2 * (returnVar w R a + (Q a - trueQ w R a) ^ 2) * ‖g a‖ ^ 2 ≤
          c * ∑ a, (returnVar w R a + (Q a - trueQ w R a) ^ 2) * ‖g a‖ ^ 2) ∧
      ((∀ a, 1 ≤ c * μ a) → meanEst μ w (fun a ↦ min c (μ a)⁻¹) Q g R = pgTarget w R g) := by
  have hbias : ∀ β : A → ℝ, meanEst μ w β Q g R - pgTarget w R g =
      ∑ a, ((1 - μ a * β a) * (Q a - trueQ w R a)) • g a := by
    intro β
    rw [meanEst_eq hμ hw, pgTarget, add_sub_assoc, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← sub_smul, ← add_smul]
    congr 1
    ring
  refine ⟨hbias, fun β ↦ ?_, fun c hc ↦ ⟨?_, fun hw0 ↦ ?_, fun hge ↦ ?_⟩⟩
  · -- The variance of the correction term.
    set X : A → Ω → E := fun a ω ↦ (β a * (R a ω - Q a)) • g a
    set m := ∑ a, (μ a * β a * (trueQ w R a - Q a)) • g a
    have hdiff : ∀ a ω, estimate β Q g R a ω - meanEst μ w β Q g R = X a ω - m := by
      intro a ω
      rw [meanEst_eq hμ hw]
      simp only [estimate, X, m]
      abel
    have hmean : ∑ a, ∑ ω, (μ a * w a ω) • X a ω = m := mean_correction hw β Q g R
    have hX : ∑ a, ∑ ω, μ a * w a ω * ‖X a ω‖ ^ 2 =
        ∑ a, μ a * β a ^ 2 * (returnVar w R a + (Q a - trueQ w R a) ^ 2) * ‖g a‖ ^ 2 := by
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← sum_mul_sub_sq hw R Q a, mul_sum, sum_mul]
      refine sum_congr rfl fun ω _ ↦ ?_
      simp only [X, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have hm : ‖m‖ = ‖∑ a, (μ a * β a * (Q a - trueQ w R a)) • g a‖ := by
      rw [← norm_neg, ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← neg_smul]
      congr 1
      ring
    simp only [varEst, hdiff]
    rw [sum_sum_norm_sub_sq hμ hw, hX, hmean, real_inner_self_eq_norm_sq, hm]
    ring
  · -- The bias of the truncated coefficients.
    rw [hbias]
    refine (norm_sum_le _ _).trans ?_
    rw [sum_filter]
    refine sum_le_sum fun a _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (abs_one_sub_mul_min_le hc h) (abs_nonneg _)) (norm_nonneg _)
    · push Not at h
      rw [one_sub_mul_min_eq_zero hc h, abs_zero, zero_mul, zero_mul]
  · -- The second moment of the truncated correction.
    rw [mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    have hv : 0 ≤ returnVar w R a :=
      sum_nonneg fun ω _ ↦ mul_nonneg (hw0 a ω) (sq_nonneg _)
    have hnn : 0 ≤ (returnVar w R a + (Q a - trueQ w R a) ^ 2) * ‖g a‖ ^ 2 := by positivity
    calc μ a * min c (μ a)⁻¹ ^ 2 * (returnVar w R a + (Q a - trueQ w R a) ^ 2) * ‖g a‖ ^ 2
        = μ a * min c (μ a)⁻¹ ^ 2 * ((returnVar w R a + (Q a - trueQ w R a) ^ 2) * ‖g a‖ ^ 2) := by
          ring
      _ ≤ c * ((returnVar w R a + (Q a - trueQ w R a) ^ 2) * ‖g a‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_min_sq_le hc) hnn
  · -- No bias when every `c μ(a) ≥ 1`.
    rw [← sub_eq_zero, hbias]
    refine sum_eq_zero fun a _ ↦ ?_
    rw [one_sub_mul_min_eq_zero hc (hge a), zero_mul, zero_smul]

/-! ### The best coefficients for orthogonal gradients -/

-- The mean squared error is the squared bias plus the variance.
private theorem mseEst_eq {μ : A → ℝ} {w : A → Ω → ℝ} (hμ : ∑ a, μ a = 1)
    (hw : ∀ a, ∑ ω, w a ω = 1) (β Q : A → ℝ) (g : A → E) (R : A → Ω → ℝ) :
    mseEst μ w β Q g R = ‖meanEst μ w β Q g R - pgTarget w R g‖ ^ 2 + varEst μ w β Q g R := by
  simp only [mseEst, varEst]
  rw [sum_sum_norm_sub_sq hμ hw, sum_sum_norm_sub_sq hμ hw, norm_sub_sq_real]
  change _ - 2 * ⟪meanEst μ w β Q g R, _⟫ + _ = _ + (_ - 2 * ⟪meanEst μ w β Q g R, _⟫ + _)
  rw [real_inner_self_eq_norm_sq]
  ring

-- For pairwise orthogonal vectors, `‖∑ a, c a • g a‖² = ∑ a, c a² ‖g a‖²`.
private theorem norm_sum_smul_sq {g : A → E} (horth : Pairwise fun a b ↦ ⟪g a, g b⟫ = 0)
    (c : A → ℝ) : ‖∑ a, c a • g a‖ ^ 2 = ∑ a, c a ^ 2 * ‖g a‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [inner_sum, sum_eq_single a (fun b _ hb ↦ by
    rw [inner_smul_left, inner_smul_right, horth (Ne.symm hb)]; simp) (by simp),
    inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  ring

/-- **For orthogonal vectors, the mean squared error of a critic corrected by one return is smallest
when the coefficient of each action is the share of the squared critic error in the squared error of
the return.** Let $A$ be a finite set of actions, $\mu(a) \ge 0$ the weights of a behaviour law with
$\sum_a \mu(a) = 1$, and for every action $a$ let the return be $R(a, \omega)$ for $\omega$ in a
finite set, with weights $w(a, \omega) \ge 0$, $\sum_\omega w(a, \omega) = 1$. Let
$Q^\pi(a) = \sum_\omega w(a, \omega) R(a, \omega)$,
$v(a) = \sum_\omega w(a, \omega) (R(a, \omega) - Q^\pi(a))^2$, $Q : A \to \mathbb{R}$ a critic,
$e(a) = Q(a) - Q^\pi(a)$, and $g_a$ pairwise orthogonal vectors of a real inner product space (for
the unit vectors $g_a$ of $\mathbb{R}^A$, the target $G$ below is the vector of the action values
$Q^\pi$). For coefficients $\beta : A \to \mathbb{R}$ let
$\hat G_\beta(a, \omega) = \beta(a) (R(a, \omega) - Q(a)) g_a + \sum_b Q(b) g_b$, let
$G = \sum_a Q^\pi(a) g_a$, and take means under the weights $\mu(a) w(a, \omega)$.

1. $\mathbb{E}\|\hat G_\beta - G\|^2 = \sum_a \bigl(e(a)^2 - 2\mu(a)\beta(a)e(a)^2 +
   \mu(a)\beta(a)^2 (v(a) + e(a)^2)\bigr) \|g_a\|^2$.
2. For every action $a$, the squared error of the return about the critic is
   $\sum_\omega w(a, \omega) (R(a, \omega) - Q(a))^2 = e(a)^2 + v(a)$, and its share
   $\beta^*(a) = e(a)^2 / (e(a)^2 + v(a))$ of the squared critic error (with $0/0 = 0$) satisfies
   $0 \le \beta^*(a) \le 1$.
3. $\mathbb{E}\|\hat G_{\beta^*} - G\|^2 \le \mathbb{E}\|\hat G_\beta - G\|^2$ for all
   coefficients $\beta$.

Source: derived here. Background: A. Gruslys, W. Dabney, M. G. Azar, B. Piot, M. G. Bellemare
and R. Munos, *The Reactor: A Fast and Sample-Efficient Actor-Critic Agent for Reinforcement
Learning*, International Conference on Learning Representations (ICLR), 2018 (read: Section 3.1
and its appendix). -/
theorem leaveOneOut_best_coefficient (μ : A → ℝ) (w R : A → Ω → ℝ) (Q : A → ℝ) (g : A → E)
    (hμ : ∑ a, μ a = 1) (hw : ∀ a, ∑ ω, w a ω = 1) (hμ0 : ∀ a, 0 ≤ μ a)
    (hw0 : ∀ a ω, 0 ≤ w a ω) (horth : Pairwise fun a b ↦ ⟪g a, g b⟫ = 0) :
    (∀ β : A → ℝ, mseEst μ w β Q g R = ∑ a, ((Q a - trueQ w R a) ^ 2 -
      2 * μ a * β a * (Q a - trueQ w R a) ^ 2 +
        μ a * β a ^ 2 * (returnVar w R a + (Q a - trueQ w R a) ^ 2)) * ‖g a‖ ^ 2) ∧
    (∀ a, ∑ ω, w a ω * (R a ω - Q a) ^ 2 = (Q a - trueQ w R a) ^ 2 + returnVar w R a ∧
      0 ≤ (Q a - trueQ w R a) ^ 2 / ((Q a - trueQ w R a) ^ 2 + returnVar w R a) ∧
      (Q a - trueQ w R a) ^ 2 / ((Q a - trueQ w R a) ^ 2 + returnVar w R a) ≤ 1) ∧
    ∀ β : A → ℝ, mseEst μ w (fun a ↦ (Q a - trueQ w R a) ^ 2 /
      ((Q a - trueQ w R a) ^ 2 + returnVar w R a)) Q g R ≤ mseEst μ w β Q g R := by
  obtain ⟨hbias, hvar, -⟩ := leaveOneOut_bias_variance μ w R Q g hμ hw
  have hv : ∀ a, 0 ≤ returnVar w R a := fun a ↦
    sum_nonneg fun ω _ ↦ mul_nonneg (hw0 a ω) (sq_nonneg _)
  -- The mean squared error as a sum over the actions.
  have hmse : ∀ β : A → ℝ, mseEst μ w β Q g R = ∑ a, ((Q a - trueQ w R a) ^ 2 -
      2 * μ a * β a * (Q a - trueQ w R a) ^ 2 +
        μ a * β a ^ 2 * (returnVar w R a + (Q a - trueQ w R a) ^ 2)) * ‖g a‖ ^ 2 := by
    intro β
    rw [mseEst_eq hμ hw, hbias, hvar, norm_sum_smul_sq horth, norm_sum_smul_sq horth,
      add_sub_assoc', ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    ring
  refine ⟨hmse, fun a ↦ ⟨by rw [sum_mul_sub_sq hw R Q a, add_comm],
    div_nonneg (sq_nonneg _) (by linarith [hv a, sq_nonneg (Q a - trueQ w R a)]),
    div_le_one_of_le₀ (by linarith [hv a]) (by linarith [hv a, sq_nonneg (Q a - trueQ w R a)])⟩,
    fun β ↦ ?_⟩
  rw [hmse, hmse]
  refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  set e2 := (Q a - trueQ w R a) ^ 2
  set v := returnVar w R a
  have he2 : 0 ≤ e2 := sq_nonneg _
  rcases (add_nonneg he2 (hv a)).eq_or_lt with hD | hD
  · -- No error and no noise: every coefficient gives `0`.
    have he : e2 = 0 := by linarith [hv a]
    have hv0 : v = 0 := by linarith [hv a]
    simp [he, hv0]
  · -- Otherwise the difference is `μ (e² + v) (β - β*)²`.
    have hne : e2 + v ≠ 0 := hD.ne'
    have key : e2 - 2 * μ a * β a * e2 + μ a * β a ^ 2 * (v + e2) -
        (e2 - 2 * μ a * (e2 / (e2 + v)) * e2 + μ a * (e2 / (e2 + v)) ^ 2 * (v + e2)) =
        μ a * (e2 + v) * (β a - e2 / (e2 + v)) ^ 2 := by
      field_simp
      ring
    have := mul_nonneg (mul_nonneg (hμ0 a) hD.le) (sq_nonneg (β a - e2 / (e2 + v)))
    linarith

end Cslib.MachineLearning.LeaveOneOutPolicyGradient
