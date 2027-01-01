/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Logic.Function.Iterate
import MathlibExt.Algebra.AffineRecurrenceConvergence
import MathlibExt.Algebra.AffineRecurrenceMultiplier
import Mathlib.Tactic

/-!
# Retraining a forecast that changes its event: the self-fulfilling forecast need not be the best

Retraining here is exact: at each step it publishes the forecast with the least expected squared
loss under the exact probability that the previous forecast produced, with no sampling. A model
publishes a forecast $\theta \in [0, 1]$ of the probability of an event, and the forecast changes
that probability to $a + b\theta$, with $a$ and $a + b$ in $[0, 1]$; a published risk of default
changes how the borrowers act, for example. Under a probability $p \in [0, 1]$ the expected squared
loss of a forecast $\theta$ is $p(1 - p) + (\theta - p)^2$
(`ProperScoring.integral_bernoulli_squared_error`), least at $\theta = p$, so retraining from
$\theta_0$ publishes $\theta_{k+1} = a + b\theta_k$. For $|b| < 1$ it converges geometrically, from
every start, to the self-fulfilling forecast $\theta^* = a/(1 - b)$, unique for $b \ne 1$, at which
the event has the probability that is forecast. For $b < 1/2$ the performative risk, which for
$\theta \in [0, 1]$ is the expected squared loss of $\theta$ under the probability that it produces,
has instead the unique minimizer $(2a - b)/(2(1 - 2b))$ over the reals, hence over $[0, 1]$ when
this point lies in $[0, 1]$, and $\theta^*$ is a minimizer over the reals exactly when $b = 0$ or
$\theta^* = 1/2$.

* `perfRisk`: the performative risk $(a + b\theta)(1 - \theta)^2 + (1 - a - b\theta)\theta^2$.
  Retraining from $\theta_0$ is the iterate of $\theta \mapsto a + b\theta$.
* `retrain_sub`: for $b \ne 1$ and every step $k$,
  $\theta_k - \theta^* = b^k(\theta_0 - \theta^*)$.
* `add_mul_eq_self_iff`: for $b \ne 1$, $a + b\theta = \theta$ exactly when $\theta = \theta^*$.
* `tendsto_retrain`: for $|b| < 1$, retraining from every start converges to $\theta^*$.
* `perfRisk_eq`: for $b < 1/2$, the performative risk has the unique minimizer
  $(2a - b)/(2(1 - 2b))$ over the reals, with an explicit quadratic gap.
* `stable_isMin_iff`: for $b < 1/2$, $\theta^*$ minimizes the performative risk over the reals
  exactly when $b = 0$ or $\theta^* = 1/2$.

**Reading.** For $a = b = 1/4$, retraining settles at the self-fulfilling forecast $1/3$, whose
expected squared loss is $2/9$. The forecast $1/4$ has the smaller expected loss $7/32$, although
the event then has probability $5/16$, not $1/4$: the best forecast is not self-fulfilling.

## References

* J. Perdomo, T. Zrnic, C. Mendler-Dünner and M. Hardt, *Performative prediction*, Proceedings of
  the 37th International Conference on Machine Learning (2020).
* G. W. Brier, *Verification of forecasts expressed in terms of probability*, Monthly Weather Review
  78 (1950).
-/

@[expose] public section

namespace Cslib.MachineLearning.PerformativePrediction

open Filter Topology

/-- **The performative risk of a forecast $\theta$: its squared loss weighted by the weight
$a + b\theta$ that it produces, $(a + b\theta)(1 - \theta)^2 + (1 - a - b\theta)\theta^2$.** For
reals $a$, $b$ and $\theta$, the weighted sum
$(a + b\theta)(1 - \theta)^2 + (1 - (a + b\theta))\theta^2$. For $a$ and $a + b$ in $[0, 1]$ and
$\theta$ in $[0, 1]$, the number $a + b\theta$ lies in $[0, 1]$, and the sum is the expected squared
loss of the forecast $\theta$ under the probability $a + b\theta$ that its publication produces.

Source: in substance, the performative risk of J. Perdomo, T. Zrnic, C. Mendler-Dünner and M. Hardt,
*Performative prediction*, Proceedings of the 37th International Conference on Machine Learning
(2020), here for one binary event that responds linearly to the forecast; the squared loss of a
probability forecast is that of G. W. Brier, *Verification of forecasts expressed in terms of
probability*, Monthly Weather Review 78 (1950). -/
def perfRisk (a b θ : ℝ) : ℝ := (a + b * θ) * (1 - θ) ^ 2 + (1 - (a + b * θ)) * θ ^ 2

-- Retraining is an affine recurrence: each step maps the forecast `θ` to `b θ + a`.
private lemma isAffineRecurrence_iterate (a b θ₀ : ℝ) :
    MathlibExt.AffineRecurrence.IsAffineRecurrence b a (fun k => (fun θ => a + b * θ)^[k] θ₀) := by
  intro n
  simp only [Function.iterate_succ_apply']
  ring

/-- **For $b \ne 1$, retraining from $\theta_0$, the iterate of $\theta \mapsto a + b\theta$,
satisfies $\theta_k - a/(1 - b) = b^k(\theta_0 - a/(1 - b))$ at every step $k$.** For reals $a$,
$b \ne 1$ and $\theta_0$, and every natural number $k$, the $k$-th iterate of
$\theta \mapsto a + b\theta$ from $\theta_0$, which is $\theta_0$ at $k = 0$, minus $a/(1 - b)$
equals $b^k$ times $\theta_0 - a/(1 - b)$.

Source: a case of the closed form of the affine recurrence $x_{k+1} = b x_k + a$ off the slope $1$;
in substance, repeated risk minimization of J. Perdomo, T. Zrnic, C. Mendler-Dünner and M. Hardt,
*Performative prediction*, Proceedings of the 37th International Conference on Machine Learning
(2020). -/
theorem retrain_sub (a b θ₀ : ℝ) (hb : b ≠ 1) (k : ℕ) :
    (fun θ => a + b * θ)^[k] θ₀ - a / (1 - b) = b ^ k * (θ₀ - a / (1 - b)) := by
  have h := (isAffineRecurrence_iterate a b θ₀).eq_fixedPoint_add hb k
  simp only [Function.iterate_zero_apply] at h
  linarith

/-- **For $b \ne 1$, $a + b\theta = \theta$ exactly when $\theta = a/(1 - b)$.** For reals $a$ and
$b \ne 1$, the number $a/(1 - b)$ is the unique real fixed point of $\theta \mapsto a + b\theta$.
For $a$ and $a + b$ in $[0, 1]$ it is the unique self-fulfilling forecast, at which the event has
the probability that is forecast.

Source: the fixed point of an affine recurrence with slope other than $1$; in substance, the
performatively stable point of J. Perdomo, T. Zrnic, C. Mendler-Dünner and M. Hardt, *Performative
prediction*, Proceedings of the 37th International Conference on Machine Learning (2020). -/
theorem add_mul_eq_self_iff {a b : ℝ} (hb : b ≠ 1) (θ : ℝ) : a + b * θ = θ ↔ θ = a / (1 - b) := by
  have h := ((MathlibExt.AffineRecurrence.affineRecurrence_by_multiplier
    (isAffineRecurrence_iterate a b θ)).2.1 hb).1 θ
  rw [← h, add_comm a, eq_comm]

/-- **For $|b| < 1$, retraining from every start converges to the fixed point $a/(1 - b)$.** For
reals $a$ and $b$ with $|b| < 1$ and every real $\theta_0$, the iterates of
$\theta \mapsto a + b\theta$ from $\theta_0$ converge to $a/(1 - b)$.

Source: a case of the convergence of an affine recurrence with slope of absolute value below $1$ to
its fixed point; in substance, the convergence of repeated risk minimization to a performatively
stable point in J. Perdomo, T. Zrnic, C. Mendler-Dünner and M. Hardt, *Performative prediction*,
Proceedings of the 37th International Conference on Machine Learning (2020). -/
theorem tendsto_retrain {a b : ℝ} (hb : |b| < 1) (θ₀ : ℝ) :
    Tendsto (fun k => (fun θ => a + b * θ)^[k] θ₀) atTop (𝓝 (a / (1 - b))) :=
  MathlibExt.AffineRecurrence.affine_tendsto_fixedPoint (isAffineRecurrence_iterate a b θ₀) hb

/-- **For $b < 1/2$, the performative risk has the unique minimizer
$\theta^\circ = (2a - b)/(2(1 - 2b))$ over the reals.** For reals $a$ and $b < 1/2$, write
$R(\theta)$ for the performative risk and $\theta^\circ = (2a - b)/(2(1 - 2b))$. Then:

1. for every real $\theta$, $R(\theta) = R(\theta^\circ) + (1 - 2b)(\theta - \theta^\circ)^2$;
2. for every real $\theta \ne \theta^\circ$, $R(\theta^\circ) < R(\theta)$.

In particular, when $\theta^\circ$ lies in $[0, 1]$ it is the unique minimizer of $R$ over $[0, 1]$.

Source: in substance, the performatively optimal point of J. Perdomo, T. Zrnic, C. Mendler-Dünner
and M. Hardt, *Performative prediction*, Proceedings of the 37th International Conference on Machine
Learning (2020); derived here for this model. -/
theorem perfRisk_eq {a b : ℝ} (hb : b < 1 / 2) :
    (∀ θ, perfRisk a b θ = perfRisk a b ((2 * a - b) / (2 * (1 - 2 * b))) +
      (1 - 2 * b) * (θ - (2 * a - b) / (2 * (1 - 2 * b))) ^ 2) ∧
    ∀ θ, θ ≠ (2 * a - b) / (2 * (1 - 2 * b)) →
      perfRisk a b ((2 * a - b) / (2 * (1 - 2 * b))) < perfRisk a b θ := by
  have h : (1 : ℝ) - 2 * b ≠ 0 := by linarith
  set t := (2 * a - b) / (2 * (1 - 2 * b)) with ht
  have htt : 2 * (1 - 2 * b) * t = 2 * a - b := by
    rw [ht]; field_simp
  have key : ∀ θ, perfRisk a b θ = perfRisk a b t + (1 - 2 * b) * (θ - t) ^ 2 := by
    intro θ
    unfold perfRisk
    linear_combination (θ - t) * htt
  refine ⟨key, fun θ hθ => ?_⟩
  rw [key θ]
  have : 0 < (θ - t) ^ 2 := by positivity
  nlinarith

/-- **For $b < 1/2$, the self-fulfilling forecast $a/(1 - b)$ minimizes the performative risk over
the reals exactly when $b = 0$ or $a/(1 - b) = 1/2$.** For reals $a$ and $b < 1/2$, the performative
risk at $a/(1 - b)$ is at most its value at every real $\theta$ if and only if $b = 0$ or
$a/(1 - b) = 1/2$.

Source: in substance, that a performatively stable point need not be performatively optimal is in J.
Perdomo, T. Zrnic, C. Mendler-Dünner and M. Hardt, *Performative prediction*, Proceedings of the
37th International Conference on Machine Learning (2020). Derived here: the condition for this
model. -/
theorem stable_isMin_iff {a b : ℝ} (hb : b < 1 / 2) :
    (∀ θ, perfRisk a b (a / (1 - b)) ≤ perfRisk a b θ) ↔ b = 0 ∨ a / (1 - b) = 1 / 2 := by
  have h1 : (1 : ℝ) - b ≠ 0 := by linarith
  have h2 : (1 : ℝ) - 2 * b ≠ 0 := by linarith
  have hpos : 0 < 1 - 2 * b := by linarith
  set t := (2 * a - b) / (2 * (1 - 2 * b)) with ht
  have key : ∀ θ, perfRisk a b θ = perfRisk a b t + (1 - 2 * b) * (θ - t) ^ 2 := (perfRisk_eq hb).1
  -- the stable forecast is a minimizer exactly when it is `t`
  have hmin : (∀ θ, perfRisk a b (a / (1 - b)) ≤ perfRisk a b θ) ↔ a / (1 - b) = t := by
    constructor
    · intro h
      have := h t
      rw [key (a / (1 - b))] at this
      have hsq : (1 - 2 * b) * (a / (1 - b) - t) ^ 2 ≤ 0 := by linarith
      have : (a / (1 - b) - t) ^ 2 = 0 := by
        nlinarith [sq_nonneg (a / (1 - b) - t)]
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      linarith
    · intro h θ
      rw [h, key θ, key t]
      nlinarith [sq_nonneg (θ - t), sub_self t]
  rw [hmin, ht]
  constructor
  · intro h
    rw [div_eq_div_iff h1 (by positivity)] at h
    have : b * (1 - b - 2 * a) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact Or.inl h0
    · right
      rw [div_eq_iff h1]
      linarith
  · rintro (h0 | h0)
    · subst h0; field_simp; ring
    · rw [div_eq_iff h1] at h0
      rw [div_eq_div_iff h1 (by positivity)]
      nlinarith

end Cslib.MachineLearning.PerformativePrediction
