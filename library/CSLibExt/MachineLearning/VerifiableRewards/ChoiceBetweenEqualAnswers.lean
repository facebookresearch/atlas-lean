/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# A choice between two equally good answers

Two answers to a question are equally good: their rewards have the same law, so the law of the
reward does not depend on the answer. Sampled policy gradient has nothing to learn there. Does the
policy keep both answers? For how much of the training does it give nearly all its probability to
one of them, and what sets the speed?

The two answers have logits $\theta_1, \theta_0$, log-odds $\ell = \theta_1 - \theta_0$ and
probabilities $p = \sigma(\ell) = 1/(1 + e^{-\ell})$ and $1 - p$. A step draws an answer, then a
reward $R$ with a law that does not depend on the answer, and moves the log-odds by $u (1 - p)$
after the first answer and by $-u\, p$ after the second, where $u = 2\eta(R - b)$ for the step size
$\eta$ and the baseline $b$. The reward takes finitely many values, $v$ is the second moment of $u$,
and $E$ is the mean over the chain of log-odds $\ell_0, \ell_1, \dots$ started at $\ell_0$, computed
by propagating its law exactly.

* `stepMean`: the mean of a function of the log-odds after one step.
* `meanAfter`: the mean of a function of the log-odds after $T$ steps.
* `no_drift`: one step has mean change $0$ and mean squared change $v\, p (1 - p)$, for every law of
  the reward that does not depend on the answer and every baseline; the step on the logits gives
  this step on the log-odds; for $v = 0$ the log-odds never move.
* `noise_account`: for such a reward, $E\, \ell_T = \ell_0$ and
  $E\, \ell_T^2 = \ell_0^2 + v \sum_{t < T} E[p_t (1 - p_t)]$.
* `log_odds_grow_slowly`: for such a reward and steps with $|u| \le h$, $h > 0$,
  $E[e^{\ell_T} + e^{-\ell_T}] \le e^{\ell_0} + e^{-\ell_0} + \kappa T$, where
  $\kappa = v (e^h - 1 - h)/h^2$.
* `near_one_answer`: for such a reward, steps with $|u| \le h$, $h > 0$, and $v > 0$, the mean over
  the first $T \ge 1$ steps of $E[p_t (1 - p_t)]$ is at most
  $B_T = (\log(e + e^{\ell_0} + e^{-\ell_0} + \kappa T))^2/(v T)$, which tends to $0$; for every
  $\delta > 0$ the mean share of these steps at which both answers have probability at least
  $\delta$ is at most $2 B_T/\delta$.

**Reading.** Every sentence here is about the chain of log-odds started at $\ell_0$, with a reward
whose law does not depend on the answer. On average the log-odds do not move, but their spread grows
by $v\, E[p_t (1 - p_t)]$ at each step, while $E[e^{\ell_T} + e^{-\ell_T}]$ grows at most linearly
in $T$. Together these bound the time spent with both answers likely: for every $\delta > 0$, the
share of the training in which both answers have probability at least $\delta$ tends to $0$ in mean.
So, in mean, for most of a long training the policy gives nearly all its probability to one of the
two answers, although nothing is gained by it. The bound depends on the law of the reward only
through $v$, the second moment of $2\eta(R - b)$, and the largest step $h$. A noisy reward does
this, and so does a sure reward that differs from the baseline, with $\eta \ne 0$, which gives
$v > 0$ without any noise in the reward; with a baseline equal to a sure reward, $v = 0$ and the
log-odds never move. The mean is defined by exact propagation of the law of the chain over finitely
many rewards; its identification with a mean on a probability space is not formalized. Not claimed:
more than two answers, shared parameters, an entropy bonus, natural gradient steps, the exact speed,
or almost sure statements.

## References

* S. Bernstein (1924); see Boucheron, Lugosi and Massart, *Concentration Inequalities* (2013),
  Section 2.7 (not read; unverified).
* W. Chung, V. Thomas, M. C. Machado and N. Le Roux, *Beyond Variance Reduction: Understanding the
  True Impact of Baselines on Policy Optimization*, ICML 2021 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.ChoiceBetweenEqualAnswers

open Finset Real Filter Topology

variable {ι : Type*} [Fintype ι]

/-- **The mean of a function of the log-odds after one step.** For real numbers $w_i$ and $u_i$,
indexed by a finite set, a real function $f$ and a real number $\ell$, with
$p = \sigma(\ell) = 1/(1 + e^{-\ell})$, the one-step mean is

$$M f(\ell) = \sum_i w_i \bigl(p\, f(\ell + u_i (1 - p)) + (1 - p)\, f(\ell - u_i\, p)\bigr).$$

When $w_i \ge 0$, $\sum_i w_i = 1$, and the log-odds $\ell$ move by $u_i (1 - p)$ with probability
$p\, w_i$ and by $-u_i\, p$ with probability $(1 - p)\, w_i$, it is the mean of $f$ at the log-odds
after one step from $\ell$.

Source: introduced here. -/
noncomputable def stepMean (w u : ι → ℝ) (f : ℝ → ℝ) (ℓ : ℝ) : ℝ :=
  ∑ i, w i * (sigmoid ℓ * f (ℓ + u i * (1 - sigmoid ℓ)) +
    (1 - sigmoid ℓ) * f (ℓ - u i * sigmoid ℓ))

/-- **The mean of a function of the log-odds after $T$ steps.** For real numbers $w_i$ and $u_i$,
indexed by a finite set, a natural number $T$, a real function $f$ and a real number $\ell$, let
$E_0 f = f$ and $E_{T+1} f = M (E_T f)$, where
$M g(\ell) = \sum_i w_i \bigl(p\, g(\ell + u_i (1 - p)) + (1 - p)\, g(\ell - u_i\, p)\bigr)$ with
$p = \sigma(\ell) = 1/(1 + e^{-\ell})$. When $w_i \ge 0$ and $\sum_i w_i = 1$, $E_T f(\ell)$ is the
mean of $f(\ell_T)$ for the Markov chain of the log-odds started at $\ell_0 = \ell$ that moves from
$\ell_t$ by $u_i (1 - p_t)$ with probability $p_t\, w_i$ and by $-u_i\, p_t$ with probability
$(1 - p_t)\, w_i$, where $p_t = \sigma(\ell_t)$.

Source: introduced here. -/
noncomputable def meanAfter (w u : ι → ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | T + 1, f => stepMean w u (meanAfter w u T f)

-- One step of the mean is linear in the function.
private theorem stepMean_add (w u : ι → ℝ) (f g : ℝ → ℝ) (ℓ : ℝ) :
    stepMean w u (fun x => f x + g x) ℓ = stepMean w u f ℓ + stepMean w u g ℓ := by
  simp only [stepMean, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

-- One step of the mean commutes with a constant factor.
private theorem stepMean_const_mul (w u : ι → ℝ) (c : ℝ) (f : ℝ → ℝ) (ℓ : ℝ) :
    stepMean w u (fun x => c * f x) ℓ = c * stepMean w u f ℓ := by
  simp only [stepMean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

-- One step of the mean of a finite sum.
private theorem stepMean_sum (w u : ι → ℝ) (s : Finset ℕ) (F : ℕ → ℝ → ℝ) (ℓ : ℝ) :
    stepMean w u (fun x => ∑ t ∈ s, F t x) ℓ = ∑ t ∈ s, stepMean w u (F t) ℓ := by
  simp only [stepMean]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]

-- One step of the mean keeps constants.
private theorem stepMean_const (w u : ι → ℝ) (hw : ∑ i, w i = 1) (c ℓ : ℝ) :
    stepMean w u (fun _ => c) ℓ = c := by
  simp only [stepMean]
  rw [show (∑ i, w i * (sigmoid ℓ * c + (1 - sigmoid ℓ) * c)) = (∑ i, w i) * c by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring, hw, one_mul]

-- One step of the mean is monotone for nonnegative weights.
private theorem stepMean_mono (w u : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) {f g : ℝ → ℝ}
    (hfg : ∀ x, f x ≤ g x) (ℓ : ℝ) : stepMean w u f ℓ ≤ stepMean w u g ℓ := by
  have hp := sigmoid_nonneg ℓ
  have hq : 0 ≤ 1 - sigmoid ℓ := by linarith [sigmoid_le_one ℓ]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw0 i)
  exact add_le_add (mul_le_mul_of_nonneg_left (hfg _) hp) (mul_le_mul_of_nonneg_left (hfg _) hq)

-- The mean after `T` steps is linear, keeps constants and is monotone.
private theorem meanAfter_add (w u : ι → ℝ) (T : ℕ) (f g : ℝ → ℝ) (ℓ : ℝ) :
    meanAfter w u T (fun x => f x + g x) ℓ = meanAfter w u T f ℓ + meanAfter w u T g ℓ := by
  induction T generalizing ℓ with
  | zero => rfl
  | succ T ih =>
    simp only [meanAfter]
    rw [show meanAfter w u T (fun x => f x + g x) =
      fun x => meanAfter w u T f x + meanAfter w u T g x from funext ih, stepMean_add]

-- The mean after `T` steps commutes with a constant factor.
private theorem meanAfter_const_mul (w u : ι → ℝ) (T : ℕ) (c : ℝ) (f : ℝ → ℝ) (ℓ : ℝ) :
    meanAfter w u T (fun x => c * f x) ℓ = c * meanAfter w u T f ℓ := by
  induction T generalizing ℓ with
  | zero => rfl
  | succ T ih =>
    simp only [meanAfter]
    rw [show meanAfter w u T (fun x => c * f x) = fun x => c * meanAfter w u T f x from
      funext ih, stepMean_const_mul]

-- The mean after `T` steps keeps constants.
private theorem meanAfter_const (w u : ι → ℝ) (hw : ∑ i, w i = 1) (T : ℕ) (c ℓ : ℝ) :
    meanAfter w u T (fun _ => c) ℓ = c := by
  induction T generalizing ℓ with
  | zero => rfl
  | succ T ih =>
    simp only [meanAfter]
    rw [show meanAfter w u T (fun _ => c) = fun _ => c from funext ih, stepMean_const w u hw]

-- The mean after `T` steps is monotone for nonnegative weights.
private theorem meanAfter_mono (w u : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (T : ℕ) {f g : ℝ → ℝ}
    (hfg : ∀ x, f x ≤ g x) (ℓ : ℝ) : meanAfter w u T f ℓ ≤ meanAfter w u T g ℓ := by
  induction T generalizing ℓ with
  | zero => exact hfg ℓ
  | succ T ih => exact stepMean_mono w u hw0 ih ℓ

-- One step of the mean of the square.
private theorem stepMean_sq (w u : ι → ℝ) (hw : ∑ i, w i = 1) (c ℓ : ℝ) :
    stepMean w u (fun x => (x - c) ^ 2) ℓ =
      (ℓ - c) ^ 2 + (∑ i, w i * u i ^ 2) * (sigmoid ℓ * (1 - sigmoid ℓ)) := by
  simp only [stepMean]
  rw [show (ℓ - c) ^ 2 = (∑ i, w i) * (ℓ - c) ^ 2 by rw [hw, one_mul], Finset.sum_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **For two answers and a reward whose law does not depend on the answer, one step of sampled
policy gradient leaves the log-odds unchanged on average and moves them by a mean square
$v\, p (1 - p)$, where $v$ is the second moment of the step $u = 2\eta(R - b)$ and $p$ the
probability of the first answer; when $v = 0$, as for a baseline equal to a sure reward, the
log-odds never move.** Two answers to a question, the first and the second, have logits $\theta_1$
and $\theta_0$; the log-odds are $\ell = \theta_1 - \theta_0$, and the first answer has probability
$p = \sigma(\ell) = 1/(1 + e^{-\ell})$. At each step an answer $a$ is drawn with probabilities $p$
and $1 - p$, and a reward $R$ whose law does not depend on the answer: $R = R_i$ with probability
$w_i \ge 0$, for $i$ in a finite set, $\sum_i w_i = 1$. Sampled policy gradient with the step size
$\eta$ and the baseline $b$ then moves the log-odds by $u_i (1 - p)$ after the first answer and by
$-u_i\, p$ after the second, where $u_i = 2 \eta (R_i - b)$. Let $v = \sum_i w_i u_i^2$ be the
second moment of the step $u = 2\eta(R - b)$, let $\ell_0, \ell_1, \dots$ be the log-odds of this
chain started at $\ell_0$, $p_t = \sigma(\ell_t)$, and let $E$ be the mean over this chain. Then,
for every $\ell$ and every law of the reward:

1. $E[\ell_1] = \ell_0$;
2. $E[(\ell_1 - \ell_0)^2] = v\, p_0 (1 - p_0)$;
3. for logits $\theta_1, \theta_0$, the softmax probability
   $\pi(1) = e^{\theta_1}/(e^{\theta_1} + e^{\theta_0})$ of the first answer is
   $\sigma(\theta_1 - \theta_0)$, and after the update
   $\theta_y \leftarrow \theta_y + \eta (R - b)(\mathbf{1}\{y = a\} - \pi(y))$ the log-odds are
   $\ell + 2\eta(R - b)(1 - \pi(1))$ if $a$ is the first answer and $\ell - 2\eta(R - b)\, \pi(1)$
   if $a$ is the second;
4. if $v = 0$, then $E f(\ell_T) = f(\ell_0)$ for every function $f$ and every $T$.

Items 1 to 3 hold for all real numbers $w_i$ with $\sum_i w_i = 1$, with $E$ the corresponding sum.

Source: derived here. -/
theorem no_drift (w u : ι → ℝ) (hw : ∑ i, w i = 1) (ℓ : ℝ) :
    stepMean w u (fun x => x) ℓ = ℓ ∧
    stepMean w u (fun x => (x - ℓ) ^ 2) ℓ = (∑ i, w i * u i ^ 2) * (sigmoid ℓ * (1 - sigmoid ℓ)) ∧
    (∀ (θ : Bool → ℝ) (η R b : ℝ) (a : Bool),
      let pr : Bool → ℝ := fun y => exp (θ y) / (exp (θ true) + exp (θ false))
      let θ' : Bool → ℝ := fun y => θ y + η * (R - b) * ((if y = a then 1 else 0) - pr y)
      pr true = sigmoid (θ true - θ false) ∧
      θ' true - θ' false = (θ true - θ false) +
        (if a then 2 * η * (R - b) * (1 - pr true) else -(2 * η * (R - b) * pr true))) ∧
    ((∀ i, 0 ≤ w i) → ∑ i, w i * u i ^ 2 = 0 → ∀ T f, meanAfter w u T f ℓ = f ℓ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [stepMean]
    rw [Finset.sum_congr rfl fun i _ => (show w i * (sigmoid ℓ * (ℓ + u i * (1 - sigmoid ℓ)) +
      (1 - sigmoid ℓ) * (ℓ - u i * sigmoid ℓ)) = w i * ℓ by ring), ← Finset.sum_mul, hw, one_mul]
  · have h := stepMean_sq w u hw ℓ ℓ
    simpa using h
  · intro θ η R b a
    have hS : 0 < exp (θ true) + exp (θ false) := by positivity
    have hpr : exp (θ true) / (exp (θ true) + exp (θ false)) = sigmoid (θ true - θ false) := by
      rw [sigmoid_def, neg_sub, exp_sub]
      field_simp
    have hsum : exp (θ false) / (exp (θ true) + exp (θ false)) =
        1 - exp (θ true) / (exp (θ true) + exp (θ false)) := by
      field_simp
      ring
    refine ⟨hpr, ?_⟩
    cases a <;> simp only [hsum, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] <;> ring
  · intro hw0 hv T f
    have hzero : ∀ i, w i * u i ^ 2 = 0 :=
      fun i => (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hw0 j) (sq_nonneg _)).1 hv i (Finset.mem_univ i)
    have hstep : ∀ (g : ℝ → ℝ) (x : ℝ), stepMean w u g x = g x := by
      intro g x
      simp only [stepMean]
      rw [show g x = (∑ i, w i) * g x by rw [hw, one_mul], Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases mul_eq_zero.1 (hzero i) with h | h
      · rw [h]; ring
      · rw [pow_eq_zero_iff two_ne_zero] at h
        rw [h]; ring_nf
    induction T generalizing ℓ with
    | zero => rfl
    | succ T ih =>
      simp only [meanAfter]
      rw [hstep]
      exact ih ℓ

/-- **For two answers and a reward whose law does not depend on the answer, under sampled policy
gradient the log-odds keep their mean, $E\, \ell_T = \ell_0$, and
$E\, \ell_T^2 = \ell_0^2 + v \sum_{t < T} E[p_t (1 - p_t)]$, where $v$ is the second moment of the
step $u = 2\eta(R - b)$ and $p_t$ the probability of the first answer at step $t$.** Two answers to
a question, the first and the second, have logits $\theta_1$ and $\theta_0$; the log-odds are
$\ell = \theta_1 - \theta_0$, and the first answer has probability
$p = \sigma(\ell) = 1/(1 + e^{-\ell})$. At each step an answer $a$ is drawn with probabilities $p$
and $1 - p$, and a reward $R$ whose law does not depend on the answer: $R = R_i$ with probability
$w_i \ge 0$, for $i$ in a finite set, $\sum_i w_i = 1$. Sampled policy gradient with the step size
$\eta$ and the baseline $b$ then moves the log-odds by $u_i (1 - p)$ after the first answer and by
$-u_i\, p$ after the second, where $u_i = 2 \eta (R_i - b)$. Let $v = \sum_i w_i u_i^2$ be the
second moment of the step $u = 2\eta(R - b)$, let $\ell_0, \ell_1, \dots$ be the log-odds of this
chain started at $\ell_0$, $p_t = \sigma(\ell_t)$, and let $E$ be the mean over this chain. Then,
for every natural number $T$:

1. $E\, \ell_T = \ell_0$;
2. $E\, \ell_T^2 = \ell_0^2 + v \sum_{t < T} E[p_t (1 - p_t)]$.

Both identities hold for all real numbers $w_i$ with $\sum_i w_i = 1$, with $E$ the corresponding
sum.

Source: derived here. -/
theorem noise_account (w u : ι → ℝ) (hw : ∑ i, w i = 1) (T : ℕ) (ℓ₀ : ℝ) :
    meanAfter w u T (fun x => x) ℓ₀ = ℓ₀ ∧
    meanAfter w u T (fun x => x ^ 2) ℓ₀ = ℓ₀ ^ 2 + (∑ i, w i * u i ^ 2) *
      ∑ t ∈ range T, meanAfter w u t (fun x => sigmoid x * (1 - sigmoid x)) ℓ₀ := by
  constructor
  · induction T generalizing ℓ₀ with
    | zero => rfl
    | succ T ih =>
      simp only [meanAfter]
      rw [show meanAfter w u T (fun x => x) = fun x => x from funext ih]
      exact (no_drift w u hw ℓ₀).1
  · induction T generalizing ℓ₀ with
    | zero => simp [meanAfter]
    | succ T ih =>
      simp only [meanAfter]
      rw [show meanAfter w u T (fun x => x ^ 2) = fun x => x ^ 2 + (∑ i, w i * u i ^ 2) *
        ∑ t ∈ range T, meanAfter w u t (fun x => sigmoid x * (1 - sigmoid x)) x from funext ih,
        stepMean_add, stepMean_const_mul, stepMean_sum, Finset.sum_range_succ']
      have h := stepMean_sq w u hw 0 ℓ₀
      simp only [sub_zero] at h
      rw [h]
      simp only [meanAfter]
      ring

-- The scalar step of Bernstein's inequality: `e^x ≤ 1 + x + ((e^h - 1 - h)/h^2) x^2` for
-- `|x| ≤ h`, through the power series of the exponential.
private theorem exp_sub_one_sub (y : ℝ) :
    exp y - 1 - y = ∑' k : ℕ, y ^ (k + 2) / ((k + 2).factorial : ℝ) := by
  have hS := Real.summable_pow_div_factorial y
  have hE : exp y = ∑' n : ℕ, y ^ n / (n.factorial : ℝ) := by
    simp only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have h1 : Summable (fun b => y ^ (b + 1) / ((b + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr hS
  rw [hS.tsum_eq_zero_add, h1.tsum_eq_zero_add] at hE
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one,
    Nat.factorial_one] at hE
  have : ∀ b : ℕ, b + 1 + 1 = b + 2 := fun b => rfl
  simp only [this] at hE
  linarith

-- The scalar step of Bernstein's inequality.
private theorem exp_le_quadratic {h x : ℝ} (hh : 0 < h) (hx : |x| ≤ h) :
    exp x ≤ 1 + x + ((exp h - 1 - h) / h ^ 2) * x ^ 2 := by
  have hT1 : Summable (fun k : ℕ => x ^ (k + 2) / ((k + 2).factorial : ℝ)) :=
    (summable_nat_add_iff 2).mpr (Real.summable_pow_div_factorial x)
  have hT2 : Summable (fun k : ℕ => h ^ (k + 2) / ((k + 2).factorial : ℝ)) :=
    (summable_nat_add_iff 2).mpr (Real.summable_pow_div_factorial h)
  have hh2 : (0 : ℝ) < h ^ 2 := pow_pos hh 2
  have hle : (∑' k : ℕ, x ^ (k + 2) / ((k + 2).factorial : ℝ)) ≤
      ∑' k : ℕ, (x ^ 2 / h ^ 2) * (h ^ (k + 2) / ((k + 2).factorial : ℝ)) := by
    refine Summable.tsum_le_tsum (fun k => ?_) hT1 (hT2.mul_left _)
    have hF : (0 : ℝ) < ((k + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hx2 : x ^ (k + 2) ≤ x ^ 2 * h ^ k := by
      calc x ^ (k + 2) ≤ |x| ^ (k + 2) := by rw [← abs_pow]; exact le_abs_self _
        _ = x ^ 2 * |x| ^ k := by rw [pow_add, sq_abs]; ring
        _ ≤ x ^ 2 * h ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx k) (sq_nonneg x)
    have h1 : x ^ (k + 2) ≤ (x ^ 2 / h ^ 2) * h ^ (k + 2) := by
      refine hx2.trans_eq ?_
      field_simp
      ring
    calc x ^ (k + 2) / ((k + 2).factorial : ℝ)
        ≤ ((x ^ 2 / h ^ 2) * h ^ (k + 2)) / ((k + 2).factorial : ℝ) :=
          (div_le_div_iff_of_pos_right hF).mpr h1
      _ = (x ^ 2 / h ^ 2) * (h ^ (k + 2) / ((k + 2).factorial : ℝ)) := by ring
  rw [tsum_mul_left, ← exp_sub_one_sub, ← exp_sub_one_sub] at hle
  have hring : (x ^ 2 / h ^ 2) * (exp h - 1 - h) = ((exp h - 1 - h) / h ^ 2) * x ^ 2 := by ring
  linarith

-- One step of the mean of `e^ℓ + e^{-ℓ}` grows by at most `κ`.
private theorem stepMean_cosh_le (w u : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    {h : ℝ} (hh : 0 < h) (hu : ∀ i, |u i| ≤ h) (ℓ : ℝ) :
    stepMean w u (fun x => exp x + exp (-x)) ℓ ≤ exp ℓ + exp (-ℓ) +
      (∑ i, w i * u i ^ 2) * ((exp h - 1 - h) / h ^ 2) := by
  set c := (exp h - 1 - h) / h ^ 2 with hc
  set p := sigmoid ℓ with hp
  have hp0 : 0 ≤ p := sigmoid_nonneg ℓ
  have hp1 : p ≤ 1 := sigmoid_le_one ℓ
  have hc0 : 0 ≤ c := by
    have := Real.add_one_le_exp h
    exact div_nonneg (by linarith) (pow_nonneg hh.le 2)
  -- `1 - p = p e^{-ℓ}`
  have hq : 1 - p = p * exp (-ℓ) := by rw [hp, sigmoid_mul_rexp_neg, sigmoid_neg]
  have hexp : exp ℓ * exp (-ℓ) = 1 := by rw [← exp_add]; simp
  have hterm : ∀ i, p * (exp (ℓ + u i * (1 - p)) + exp (-(ℓ + u i * (1 - p)))) +
      (1 - p) * (exp (ℓ - u i * p) + exp (-(ℓ - u i * p))) ≤
      exp ℓ + exp (-ℓ) + c * u i ^ 2 * (p * (1 - p) * (exp ℓ + exp (-ℓ))) := by
    intro i
    have hb1 : |u i * (1 - p)| ≤ h := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - p)]
      nlinarith [hu i, abs_nonneg (u i)]
    have hb2 : |-(u i * p)| ≤ h := by
      rw [abs_neg, abs_mul, abs_of_nonneg hp0]
      nlinarith [hu i, abs_nonneg (u i)]
    have hb3 : |-(u i * (1 - p))| ≤ h := by rwa [abs_neg]
    have hb4 : |u i * p| ≤ h := by rwa [abs_neg] at hb2
    have e1 := exp_le_quadratic hh hb1
    have e2 := exp_le_quadratic hh hb2
    have e3 := exp_le_quadratic hh hb3
    have e4 := exp_le_quadratic hh hb4
    rw [← hc] at e1 e2 e3 e4
    have s1 : exp (ℓ + u i * (1 - p)) = exp ℓ * exp (u i * (1 - p)) := exp_add _ _
    have s2 : exp (-(ℓ + u i * (1 - p))) = exp (-ℓ) * exp (-(u i * (1 - p))) := by
      rw [neg_add, exp_add]
    have s3 : exp (ℓ - u i * p) = exp ℓ * exp (-(u i * p)) := by rw [sub_eq_add_neg, exp_add]
    have s4 : exp (-(ℓ - u i * p)) = exp (-ℓ) * exp (u i * p) := by
      rw [neg_sub, sub_eq_add_neg, add_comm, exp_add]
    rw [s1, s2, s3, s4]
    have hA := exp_pos ℓ
    have hB := exp_pos (-ℓ)
    have k1 : p * (exp ℓ * exp (u i * (1 - p))) + (1 - p) * (exp ℓ * exp (-(u i * p))) ≤
        exp ℓ * (p * (1 + u i * (1 - p) + c * (u i * (1 - p)) ^ 2) +
          (1 - p) * (1 + -(u i * p) + c * (-(u i * p)) ^ 2)) := by
      have := mul_le_mul_of_nonneg_left e1 (mul_nonneg hp0 hA.le)
      have := mul_le_mul_of_nonneg_left e2 (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p) hA.le)
      nlinarith
    have k2 : p * (exp (-ℓ) * exp (-(u i * (1 - p)))) + (1 - p) * (exp (-ℓ) * exp (u i * p)) ≤
        exp (-ℓ) * (p * (1 + -(u i * (1 - p)) + c * (-(u i * (1 - p))) ^ 2) +
          (1 - p) * (1 + u i * p + c * (u i * p) ^ 2)) := by
      have := mul_le_mul_of_nonneg_left e3 (mul_nonneg hp0 hB.le)
      have := mul_le_mul_of_nonneg_left e4 (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p) hB.le)
      nlinarith
    nlinarith [k1, k2]
  -- `p (1 - p) (e^ℓ + e^{-ℓ}) = p^2 + (1 - p)^2 ≤ 1`
  have hpq : p * (1 - p) * (exp ℓ + exp (-ℓ)) ≤ 1 := by
    have e : p * (1 - p) * (exp ℓ + exp (-ℓ)) = p ^ 2 + (1 - p) ^ 2 := by
      have : p * (1 - p) * exp ℓ = p ^ 2 := by
        rw [hq]
        have : p * (p * exp (-ℓ)) * exp ℓ = p ^ 2 * (exp ℓ * exp (-ℓ)) := by ring
        rw [this, hexp, mul_one]
      have h2 : p * (1 - p) * exp (-ℓ) = (1 - p) ^ 2 := by
        rw [show p * (1 - p) * exp (-ℓ) = (1 - p) * (p * exp (-ℓ)) by ring, ← hq]
        ring
      linarith
    rw [e]
    nlinarith
  simp only [stepMean]
  calc ∑ i, w i * (p * (exp (ℓ + u i * (1 - p)) + exp (-(ℓ + u i * (1 - p)))) +
        (1 - p) * (exp (ℓ - u i * p) + exp (-(ℓ - u i * p))))
      ≤ ∑ i, w i * (exp ℓ + exp (-ℓ) + c * u i ^ 2 * (p * (1 - p) * (exp ℓ + exp (-ℓ)))) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) (hw0 i)
    _ ≤ ∑ i, w i * (exp ℓ + exp (-ℓ) + c * u i ^ 2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
          have : c * u i ^ 2 * (p * (1 - p) * (exp ℓ + exp (-ℓ))) ≤ c * u i ^ 2 :=
            mul_le_of_le_one_right (mul_nonneg hc0 (sq_nonneg _)) hpq
          linarith) (hw0 i)
    _ = exp ℓ + exp (-ℓ) + (∑ i, w i * u i ^ 2) * c := by
        have e : ∀ i, w i * (exp ℓ + exp (-ℓ) + c * u i ^ 2) =
            w i * (exp ℓ + exp (-ℓ)) + w i * u i ^ 2 * c := fun i => by ring
        rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul, hw, one_mul]

/-- **For two answers and a reward whose law does not depend on the answer, with steps
$u = 2\eta(R - b)$ of absolute value at most $h > 0$, under sampled policy gradient
$E[e^{\ell_T} + e^{-\ell_T}] \le e^{\ell_0} + e^{-\ell_0} + \kappa T$ for every $T$, where
$\kappa = v (e^h - 1 - h)/h^2$ and $v$ is the second moment of the step.** Two answers to a
question, the first and the second, have logits $\theta_1$ and $\theta_0$; the log-odds are
$\ell = \theta_1 - \theta_0$, and the first answer has probability
$p = \sigma(\ell) = 1/(1 + e^{-\ell})$. At each step an answer $a$ is drawn with probabilities $p$
and $1 - p$, and a reward $R$ whose law does not depend on the answer: $R = R_i$ with probability
$w_i \ge 0$, for $i$ in a finite set, $\sum_i w_i = 1$. Sampled policy gradient with the step size
$\eta$ and the baseline $b$ then moves the log-odds by $u_i (1 - p)$ after the first answer and by
$-u_i\, p$ after the second, where $u_i = 2 \eta (R_i - b)$. Let $v = \sum_i w_i u_i^2$ be the
second moment of the step $u = 2\eta(R - b)$, let $\ell_0, \ell_1, \dots$ be the log-odds of this
chain started at $\ell_0$, $p_t = \sigma(\ell_t)$, and let $E$ be the mean over this chain. Assume
$|u_i| \le h$ for every $i$, where $h > 0$, and let
$\kappa = v (e^h - 1 - h)/h^2$. Then

$$E\bigl[e^{\ell_T} + e^{-\ell_T}\bigr] \le e^{\ell_0} + e^{-\ell_0} + \kappa T$$

for every natural number $T$.

Source: derived here; the one-step bound $e^x \le 1 + x + ((e^h - 1 - h)/h^2)\, x^2$ for $|x| \le h$
is the scalar step of Bernstein's inequality: S. Bernstein (1924); see Boucheron, Lugosi and
Massart, *Concentration Inequalities* (2013), Section 2.7 (not read; unverified). -/
theorem log_odds_grow_slowly (w u : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    {h : ℝ} (hh : 0 < h) (hu : ∀ i, |u i| ≤ h) (T : ℕ) (ℓ₀ : ℝ) :
    meanAfter w u T (fun x => exp x + exp (-x)) ℓ₀ ≤ exp ℓ₀ + exp (-ℓ₀) +
      (∑ i, w i * u i ^ 2) * ((exp h - 1 - h) / h ^ 2) * T := by
  induction T generalizing ℓ₀ with
  | zero => simp [meanAfter]
  | succ T ih =>
    simp only [meanAfter]
    calc stepMean w u (meanAfter w u T fun x => exp x + exp (-x)) ℓ₀
        ≤ stepMean w u (fun x => (exp x + exp (-x)) +
          (∑ i, w i * u i ^ 2) * ((exp h - 1 - h) / h ^ 2) * T) ℓ₀ :=
          stepMean_mono w u hw0 (fun x => by have := ih x; linarith) ℓ₀
      _ = stepMean w u (fun x => exp x + exp (-x)) ℓ₀ +
          (∑ i, w i * u i ^ 2) * ((exp h - 1 - h) / h ^ 2) * T := by
          rw [stepMean_add, stepMean_const w u hw]
      _ ≤ _ := by
          have := stepMean_cosh_le w u hw0 hw hh hu ℓ₀
          push_cast
          linarith

-- `ℓ^2 ≤ (log (e + e^ℓ + e^{-ℓ}))^2`.
private theorem sq_le_log_sq (x : ℝ) : x ^ 2 ≤ log (exp 1 + (exp x + exp (-x))) ^ 2 := by
  have hpos : 0 < exp 1 + (exp x + exp (-x)) := by positivity
  have habs : |x| ≤ log (exp 1 + (exp x + exp (-x))) := by
    rw [Real.le_log_iff_exp_le hpos]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; have := exp_pos 1; have := exp_pos (-x); linarith
    · rw [abs_of_nonpos hx]; have := exp_pos 1; have := exp_pos x; linarith
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg x) habs 2

-- The tangent line of `t ↦ (log t)^2`, which is concave for `t ≥ e`.
private theorem log_sq_tangent {a x : ℝ} (ha : exp 1 ≤ a) (hx : exp 1 ≤ x) :
    log x ^ 2 ≤ log a ^ 2 + 2 * (log a / a) * (x - a) := by
  have he : 0 < exp 1 := exp_pos 1
  have hderiv : ∀ t, 0 < t → HasDerivAt (fun t => log t ^ 2) (2 * (log t / t)) t := by
    intro t ht
    have := (Real.hasDerivAt_log ht.ne').pow 2
    convert this using 1
    field_simp
    ring
  have hcont : ∀ p q : ℝ, exp 1 ≤ p → ContinuousOn (fun t => log t ^ 2) (Set.Icc p q) :=
    fun p q hp t ht => (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt
  rcases lt_trichotomy a x with hax | rfl | hxa
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun t => log t ^ 2)
      (fun t => 2 * (log t / t)) hax (hcont a x ha) fun t ht => hderiv t (by linarith [ht.1])
    have hmono : log c / c ≤ log a / a :=
      Real.log_div_self_antitoneOn (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans hc.1.le)) hc.1.le
    have hxa' : 0 < x - a := by linarith
    have e : log x ^ 2 - log a ^ 2 = 2 * (log c / c) * (x - a) := by
      rw [hcd]; field_simp
    nlinarith
  · simp
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun t => log t ^ 2)
      (fun t => 2 * (log t / t)) hxa (hcont x a hx) fun t ht => hderiv t (by linarith [ht.1])
    have hmono : log a / a ≤ log c / c :=
      Real.log_div_self_antitoneOn (Set.mem_Ici.2 (hx.trans hc.1.le)) (Set.mem_Ici.2 ha) hc.2.le
    have hax' : 0 < a - x := by linarith
    have e : log a ^ 2 - log x ^ 2 = 2 * (log c / c) * (a - x) := by
      rw [hcd]; field_simp
    nlinarith

/-- **For two answers and a reward whose law does not depend on the answer, with steps
$u = 2\eta(R - b)$ of absolute value at most $h > 0$ and second moment $v > 0$, under sampled policy
gradient the mean over the first $T \ge 1$ steps of $E[p_t (1 - p_t)]$ is at most
$B_T = (\log(e + e^{\ell_0} + e^{-\ell_0} + \kappa T))^2/(v T)$, where
$\kappa = v (e^h - 1 - h)/h^2$ and $p_t$ is the probability of the first answer at step $t$; $B_T$
tends to $0$, and for every $\delta > 0$ the mean share of the first $T$ steps at which both answers
have probability at least $\delta$ is at most $2 B_T/\delta$.** Two answers to a question, the first
and the second, have logits $\theta_1$ and $\theta_0$; the log-odds are
$\ell = \theta_1 - \theta_0$, and the first answer has probability
$p = \sigma(\ell) = 1/(1 + e^{-\ell})$. At each step an answer $a$ is drawn with probabilities $p$
and $1 - p$, and a reward $R$ whose law does not depend on the answer: $R = R_i$ with probability
$w_i \ge 0$, for $i$ in a finite set, $\sum_i w_i = 1$. Sampled policy gradient with the step size
$\eta$ and the baseline $b$ then moves the log-odds by $u_i (1 - p)$ after the first answer and by
$-u_i\, p$ after the second, where $u_i = 2 \eta (R_i - b)$. Let $v = \sum_i w_i u_i^2$ be the
second moment of the step $u = 2\eta(R - b)$, let $\ell_0, \ell_1, \dots$ be the log-odds of this
chain started at $\ell_0$, $p_t = \sigma(\ell_t)$, and let $E$ be the mean over this chain. Assume
$|u_i| \le h$ for every $i$, where $h > 0$, and $v > 0$, let $\kappa = v (e^h - 1 - h)/h^2$ and

$$B_T = \frac{\bigl(\log(e + e^{\ell_0} + e^{-\ell_0} + \kappa T)\bigr)^2}{v\, T},$$

with $\log$ the natural logarithm. Then:

1. $\frac{1}{T} \sum_{t < T} E[p_t (1 - p_t)] \le B_T$ for every $T \ge 1$;
2. $\frac{1}{T} \sum_{t < T} E[\min(p_t, 1 - p_t)] \le 2 B_T$ for every $T \ge 1$;
3. for every $\delta > 0$ and every $T \ge 1$,
   $\frac{1}{T} \sum_{t < T} P(\min(p_t, 1 - p_t) \ge \delta) \le 2 B_T/\delta$, where $P(A)$ is the
   mean of the indicator of $A$;
4. $B_T \to 0$ as $T \to \infty$.

Source: derived here. Background: W. Chung, V. Thomas, M. C. Machado and N. Le Roux, *Beyond
Variance Reduction: Understanding the True Impact of Baselines on Policy Optimization*, ICML 2021
(not read; unverified). -/
theorem near_one_answer (w u : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    {h : ℝ} (hh : 0 < h) (hu : ∀ i, |u i| ≤ h) (hv : 0 < ∑ i, w i * u i ^ 2) (ℓ₀ : ℝ) :
    let v := ∑ i, w i * u i ^ 2
    let κ := v * ((exp h - 1 - h) / h ^ 2)
    let bound : ℕ → ℝ := fun T => log (exp 1 + exp ℓ₀ + exp (-ℓ₀) + κ * T) ^ 2 / (v * T)
    (∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ range T, meanAfter w u t (fun x => sigmoid x * (1 - sigmoid x)) ℓ₀) / T ≤ bound T) ∧
    (∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ range T, meanAfter w u t (fun x => min (sigmoid x) (1 - sigmoid x)) ℓ₀) / T ≤
        2 * bound T) ∧
    (∀ δ : ℝ, 0 < δ → ∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ range T, meanAfter w u t
        (fun x => if δ ≤ min (sigmoid x) (1 - sigmoid x) then 1 else 0) ℓ₀) / T ≤
        2 * bound T / δ) ∧
    Tendsto bound atTop (𝓝 0) := by
  intro v κ bound
  have hv' : 0 < v := hv
  have hc0 : 0 < (exp h - 1 - h) / h ^ 2 := by
    have : 1 + h + h ^ 2 / 2 ≤ exp h := by
      nlinarith [Real.quadratic_le_exp_of_nonneg hh.le]
    exact div_pos (by nlinarith) (pow_pos hh 2)
  have hκ : 0 < κ := mul_pos hv' hc0
  set M₀ := exp ℓ₀ + exp (-ℓ₀) with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  -- `E ℓ_T^2 ≤ (log (e + M₀ + κ T))^2`
  have hsq : ∀ T : ℕ, meanAfter w u T (fun x => x ^ 2) ℓ₀ ≤
      log (exp 1 + exp ℓ₀ + exp (-ℓ₀) + κ * T) ^ 2 := by
    intro T
    set M := meanAfter w u T (fun x => exp x + exp (-x)) ℓ₀ with hM
    have hM0 : 0 ≤ M := by
      have := meanAfter_mono w u hw0 T (f := fun _ => (0 : ℝ))
        (g := fun x => exp x + exp (-x)) (fun x => by positivity) ℓ₀
      rwa [meanAfter_const w u hw] at this
    set A := log (exp 1 + M) ^ 2
    set B := 2 * (log (exp 1 + M) / (exp 1 + M))
    have hpt : ∀ x : ℝ, x ^ 2 ≤ A + B * ((exp x + exp (-x)) - M) := by
      intro x
      have h1 := sq_le_log_sq x
      have h2 := log_sq_tangent (a := exp 1 + M) (x := exp 1 + (exp x + exp (-x)))
        (by linarith) (by have : 0 < exp x + exp (-x) := by positivity
                          linarith)
      have : exp 1 + (exp x + exp (-x)) - (exp 1 + M) = (exp x + exp (-x)) - M := by ring
      rw [this] at h2
      linarith
    have hlin : meanAfter w u T (fun x => A + B * ((exp x + exp (-x)) - M)) ℓ₀ = A := by
      have e : (fun x => A + B * ((exp x + exp (-x)) - M)) =
          fun x => (A - B * M) + B * (exp x + exp (-x)) := funext fun x => by ring
      rw [e, meanAfter_add w u T (fun _ => A - B * M), meanAfter_const w u hw,
        meanAfter_const_mul, ← hM]
      ring
    calc meanAfter w u T (fun x => x ^ 2) ℓ₀
        ≤ meanAfter w u T (fun x => A + B * ((exp x + exp (-x)) - M)) ℓ₀ :=
          meanAfter_mono w u hw0 T hpt ℓ₀
      _ = A := hlin
      _ ≤ _ := by
          have hY := log_odds_grow_slowly w u hw0 hw hh hu T ℓ₀
          rw [← hM] at hY
          have hpos : 0 < exp 1 + M := by positivity
          have hle : exp 1 + M ≤ exp 1 + exp ℓ₀ + exp (-ℓ₀) + κ * T := by
            simp only [κ, v] at hY ⊢
            linarith
          have hl0 : 0 ≤ log (exp 1 + M) :=
            Real.log_nonneg (by have := Real.add_one_le_exp 1; linarith)
          exact pow_le_pow_left₀ hl0 (Real.log_le_log hpos hle) 2
  -- the account of the noise
  have hsum : ∀ T : ℕ, v * ∑ t ∈ range T, meanAfter w u t (fun x => sigmoid x * (1 - sigmoid x)) ℓ₀
      ≤ log (exp 1 + exp ℓ₀ + exp (-ℓ₀) + κ * T) ^ 2 := by
    intro T
    have h2 := (noise_account w u hw T ℓ₀).2
    have := hsq T
    nlinarith [sq_nonneg ℓ₀]
  have hfirst : ∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ range T, meanAfter w u t (fun x => sigmoid x * (1 - sigmoid x)) ℓ₀) / T ≤
        bound T := by
    intro T hT
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    simp only [bound]
    rw [div_le_div_iff₀ hT0 (mul_pos hv' hT0)]
    have := hsum T
    nlinarith
  -- `min (p, 1 - p) ≤ 2 p (1 - p)`
  have hmin : ∀ T : ℕ,
      (∑ t ∈ range T, meanAfter w u t (fun x => min (sigmoid x) (1 - sigmoid x)) ℓ₀)
      ≤ 2 * ∑ t ∈ range T, meanAfter w u t (fun x => sigmoid x * (1 - sigmoid x)) ℓ₀ := by
    intro T
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← meanAfter_const_mul]
    refine meanAfter_mono w u hw0 t (fun x => ?_) ℓ₀
    have h0 := sigmoid_nonneg x
    have h1 := sigmoid_le_one x
    rcases le_total (sigmoid x) (1 - sigmoid x) with hle | hle
    · rw [min_eq_left hle]; nlinarith
    · rw [min_eq_right hle]; nlinarith
  refine ⟨hfirst, fun T hT => ?_, fun δ hδ T hT => ?_, ?_⟩
  · have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    have := hfirst T hT
    calc (∑ t ∈ range T, meanAfter w u t (fun x => min (sigmoid x) (1 - sigmoid x)) ℓ₀) / T
        ≤ (2 * ∑ t ∈ range T, meanAfter w u t (fun x => sigmoid x * (1 - sigmoid x)) ℓ₀) / T :=
          div_le_div_of_nonneg_right (hmin T) hT0.le
      _ ≤ 2 * bound T := by rw [mul_div_assoc]; linarith
  · have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    have hind : (∑ t ∈ range T, meanAfter w u t
        (fun x => if δ ≤ min (sigmoid x) (1 - sigmoid x) then 1 else 0) ℓ₀) ≤
        (∑ t ∈ range T, meanAfter w u t (fun x => min (sigmoid x) (1 - sigmoid x)) ℓ₀) / δ := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [div_eq_inv_mul, ← meanAfter_const_mul]
      refine meanAfter_mono w u hw0 t (fun x => ?_) ℓ₀
      have hm0 : 0 ≤ min (sigmoid x) (1 - sigmoid x) :=
        le_min (sigmoid_nonneg x) (by linarith [sigmoid_le_one x])
      split_ifs with hd
      · rw [inv_mul_eq_div, le_div_iff₀ hδ]; linarith
      · positivity
    have h2 := hfirst T hT
    have h3 : (∑ t ∈ range T, meanAfter w u t (fun x => min (sigmoid x) (1 - sigmoid x)) ℓ₀) / T
        ≤ 2 * bound T := by
      calc _ ≤ (2 * ∑ t ∈ range T, meanAfter w u t (fun x => sigmoid x * (1 - sigmoid x)) ℓ₀) /
            T := div_le_div_of_nonneg_right (hmin T) hT0.le
        _ ≤ 2 * bound T := by rw [mul_div_assoc]; linarith
    calc (∑ t ∈ range T, meanAfter w u t
          (fun x => if δ ≤ min (sigmoid x) (1 - sigmoid x) then 1 else 0) ℓ₀) / T
        ≤ ((∑ t ∈ range T, meanAfter w u t (fun x => min (sigmoid x) (1 - sigmoid x)) ℓ₀) / δ) /
          T := div_le_div_of_nonneg_right hind hT0.le
      _ = ((∑ t ∈ range T, meanAfter w u t (fun x => min (sigmoid x) (1 - sigmoid x)) ℓ₀) / T) /
          δ := by ring
      _ ≤ 2 * bound T / δ := div_le_div_of_nonneg_right h3 hδ.le
  · -- `(log x)^2 / (a x + b) → 0` along `x = e + M₀ + κ T`
    set c := exp 1 + exp ℓ₀ + exp (-ℓ₀)
    have hx : Tendsto (fun T : ℕ => c + κ * T) atTop atTop :=
      tendsto_atTop_add_const_left _ c
        (tendsto_natCast_atTop_atTop.const_mul_atTop hκ)
    have hl := (Real.tendsto_pow_log_div_mul_add_atTop (v / κ) (-(v / κ) * c) 2
      (div_pos hv' hκ).ne').comp hx
    refine hl.congr fun T => ?_
    simp only [Function.comp, bound]
    congr 1
    field_simp
    ring

end Cslib.MachineLearning.ChoiceBetweenEqualAnswers
