/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import MathlibExt.Analysis.SpecialFunctions.SigmoidLogOdds
public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Analysis.SpecialFunctions.SoftmaxEntropy
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Softmax policy gradient against the replicator equation

Let $\mathcal{A}$ be a finite nonempty set of actions, $t \mapsto y(t) \in \mathbb{R}^{\mathcal{A}}$
a differentiable curve of logits, $\pi_t = \mathrm{softmax}(y(t))$ the policy, $q$ the payoffs and
$J = \sum_a \pi(a) q(a)$ the expected payoff.

* Along every curve, $\pi'(a) = \pi(a)\bigl(y'(a) - \sum_b \pi(b) y'(b)\bigr)$. When the logits move
  with the payoffs, $y' = q + c$, this is the replicator equation $\pi'(a) = \pi(a)(q(a) - J)$. The
  choice $c = -J$ gives the replicator logit velocity $q(a) - J$. The policy-gradient logit velocity
  $y'(a) = \pi(a)(q(a) - J)$ is the replicator velocity of the probability $\pi(a)$, not of the
  logit. The policy-gradient logit and policy velocities and the replicator dynamics are given in
  equations (6) to (8) of Hennes et al. (not read; unverified).
* With two actions and a payoff gap $\Delta > 0$, both dynamics have closed forms: the log-odds
  of the better action grow at rate $\Delta$ under the replicator equation, and a second function
  of its probability grows at rate $2 \Delta$ under policy gradient. From a probability $p_0$ of
  the better action with $p_0 < 1/2$, reaching $1/2$ takes the time
  $\log((1 - p_0)/p_0)/\Delta$ under the replicator equation and the time
  $(2 \log((1 - p_0)/p_0) + (1 - p_0)/p_0 - p_0/(1 - p_0))/(2 \Delta)$ under policy gradient.

## References

* D. Hennes, D. Morrill, S. Omidshafiei, R. Munos, J. Perolat, M. Lanctot, A. Gruslys,
  J.-B. Lespiau, P. Parmas, E. Duéñez-Guzmán and K. Tuyls, *Neural Replicator Dynamics*,
  arXiv:1906.00190, 2019, Section 3.1, equations (6) and (7), pp. 3–4, Section 3.2, equation (8),
  p. 4, and Appendix A.1 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.SoftmaxReplicator

open Finset Real

variable {A : Type*} [Fintype A] [Nonempty A]

/-- **Softmax policy dynamics under payoff and policy-gradient updates of the logits.** Let
$\mathcal{A}$ be a finite nonempty set, $q : \mathcal{A} \to \mathbb{R}$ a vector of payoffs and
$s \mapsto y(s) \in \mathbb{R}^{\mathcal{A}}$ a curve of logits whose coordinates are
differentiable at time $t$, with derivative $y' \in \mathbb{R}^{\mathcal{A}}$. Write
$\mathrm{softmax}(z)(a) = e^{z(a)} / \sum_b e^{z(b)}$, $\pi_s = \mathrm{softmax}(y(s))$,
$\pi = \pi_t$ and $J = \sum_a \pi(a)\, q(a)$, and let $\pi'(a)$ and $J'$ be the derivatives at $t$
of $s \mapsto \pi_s(a)$ and of $s \mapsto \sum_a \pi_s(a)\, q(a)$.

1. $\pi'(a) = \pi(a) \bigl(y'(a) - \sum_b \pi(b)\, y'(b)\bigr)$ for every $a$, and
   $J' = \sum_a \pi(a)\, y'(a)\, (q(a) - J)$.
2. If $y'(a) = q(a) + c$ for a real $c$ and every $a$, then $\pi'(a) = \pi(a)(q(a) - J)$ for every
   $a$, the replicator equation, and $J' = \sum_a \pi(a)(q(a) - J)^2$.
3. If $y'(a) = \pi(a)(q(a) - J)$ for every $a$, that is, if $y'$ is the gradient at $y(t)$ of the
   expected payoff $z \mapsto \sum_a \mathrm{softmax}(z)(a)\, q(a)$, then for every $a$
   $$\pi'(a) = \pi(a) \Bigl(\pi(a)(q(a) - J) - \sum_b \pi(b)^2 (q(b) - J)\Bigr)$$
   and $J' = \sum_a \pi(a)^2 (q(a) - J)^2$.

Source: the dynamics of $\pi$ in items 2 and 3 are D. Hennes, D. Morrill, S. Omidshafiei, R. Munos,
J. Perolat, M. Lanctot, A. Gruslys, J.-B. Lespiau, P. Parmas, E. Duéñez-Guzmán and K. Tuyls, *Neural
Replicator Dynamics*, arXiv:1906.00190, 2019: item 2 is Section 3.2, equation (8), p. 4, the
replicator dynamics with the logits moving at the rate $q - v$, the case $c = -J$ here; and item 3
is Section 3.1, equation (7), p. 4, for the softmax policy-gradient velocity of the logits of
equation (6), p. 3, derived in Appendix A.1 (not read; unverified). For at least two actions, the
formula for $\pi'$ in item 1 also follows by the chain rule from the Jacobian
$\operatorname{diag}(\pi) - \pi \pi^\top$ of the softmax (not formalized): H. Kim, G. Papamakarios
and A. Mnih, *The Lipschitz constant of self-attention*, Proceedings of the 38th International
Conference on Machine Learning (ICML 2021), PMLR 139, 5562–5571, Appendix A (softmax Jacobian) and
proof of Theorem 3.1 (not read; unverified). Derived here: the formulas for $J'$ in items 1 to 3,
the case of one action and the extension in item 2 to an arbitrary common shift $c$ of the logit
velocities. -/
theorem hasDerivAt_softmax_policyGradient_replicator (y : ℝ → A → ℝ) (y' q : A → ℝ) (t : ℝ)
    (hy : ∀ a, HasDerivAt (fun t => y t a) (y' a) t) :
    ((∀ a, HasDerivAt (fun t => softmax (y t) a)
        (softmax (y t) a * (y' a - ∑ b, softmax (y t) b * y' b)) t) ∧
      HasDerivAt (fun t => ∑ a, softmax (y t) a * q a)
        (∑ a, softmax (y t) a * y' a * (q a - ∑ b, softmax (y t) b * q b)) t) ∧
    ((∃ c, ∀ a, y' a = q a + c) →
      (∀ a, HasDerivAt (fun t => softmax (y t) a)
        (softmax (y t) a * (q a - ∑ b, softmax (y t) b * q b)) t) ∧
      HasDerivAt (fun t => ∑ a, softmax (y t) a * q a)
        (∑ a, softmax (y t) a * (q a - ∑ b, softmax (y t) b * q b) ^ 2) t) ∧
    ((∀ a, y' a = softmax (y t) a * (q a - ∑ b, softmax (y t) b * q b)) →
      (∀ a, HasDerivAt (fun t => softmax (y t) a)
        (softmax (y t) a * (softmax (y t) a * (q a - ∑ b, softmax (y t) b * q b) -
          ∑ b, softmax (y t) b ^ 2 * (q b - ∑ b', softmax (y t) b' * q b'))) t) ∧
      HasDerivAt (fun t => ∑ a, softmax (y t) a * q a)
        (∑ a, softmax (y t) a ^ 2 * (q a - ∑ b, softmax (y t) b * q b) ^ 2) t) := by
  -- The derivative of each softmax coordinate, composed with the curve of logits.
  have hP : ∀ a, HasDerivAt (fun t => softmax (y t) a)
      (softmax (y t) a * (y' a - ∑ b, softmax (y t) b * y' b)) t := fun a =>
    ((hasFDerivAt_softmax_apply (y t) a).comp_hasDerivAt t (hasDerivAt_pi.2 hy)).congr_deriv
      (by simp [dotL_apply, dotProduct, mul_comm])
  set P := softmax (y t) with hPdef
  set J := ∑ b, P b * q b with hJ
  have hsum : ∑ b, P b = 1 := sum_softmax _
  have key : ∀ w : A → ℝ, ∑ a, P a * (w a - ∑ b, P b * w b) * q a =
      ∑ a, P a * w a * (q a - J) := fun w => by
    rw [show ∑ a, P a * (w a - ∑ b, P b * w b) * q a =
        ∑ a, P a * w a * q a - (∑ b, P b * w b) * J by
      rw [hJ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact sum_congr rfl fun a _ => by ring, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  have hJd : ∀ w : A → ℝ, (∀ a, HasDerivAt (fun t => softmax (y t) a)
      (P a * (w a - ∑ b, P b * w b)) t) →
      HasDerivAt (fun t => ∑ a, softmax (y t) a * q a) (∑ a, P a * w a * (q a - J)) t :=
    fun w hw => by
      rw [← key]
      exact HasDerivAt.fun_sum fun a _ => (hw a).mul_const (q a)
  refine ⟨⟨hP, hJd y' hP⟩, fun ⟨c, hc⟩ => ?_, fun hp => ?_⟩
  · have hm : ∑ b, P b * y' b = J + c := by
      rw [hJ]
      simp only [hc, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
    have hπ2 : ∀ a, HasDerivAt (fun t => softmax (y t) a) (P a * (q a - J)) t :=
      fun a => (hP a).congr_deriv (by rw [hc a, hm]; ring)
    have h0 : ∑ a, P a * (q a - J) = 0 := by
      rw [show ∑ a, P a * (q a - J) = J - J * ∑ a, P a by
        rw [Finset.mul_sum, hJ, ← Finset.sum_sub_distrib]
        exact sum_congr rfl fun a _ => by ring, hsum]
      ring
    refine ⟨hπ2, (hJd q hπ2).congr_deriv ?_⟩
    rw [show ∑ a, P a * q a * (q a - J) = ∑ a, P a * (q a - J) ^ 2 + J * ∑ a, P a * (q a - J) by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun a _ => by ring, h0, mul_zero, add_zero]
  · have hm : ∑ b, P b * y' b = ∑ b, P b ^ 2 * (q b - J) :=
      sum_congr rfl fun b _ => by rw [hp b]; ring
    exact ⟨fun a => (hP a).congr_deriv (by rw [hp a, hm]),
      (hJd y' hP).congr_deriv (sum_congr rfl fun a _ => by rw [hp a]; ring)⟩

/-- **Log-odds of a probability.** For a real number $p$, $\log (p / (1 - p))$. It is the usual
log-odds for $0 < p < 1$; elsewhere it is given by the conventions $\log 0 = 0$, $\log (-x) = \log
x$ and that a division by $0$ is $0$. It is another name for `Real.logOdds`.

Source: introduced here as notation. -/
noncomputable abbrev logOdds (p : ℝ) : ℝ := Real.logOdds p

/-- **Clock of the policy-gradient dynamics with two actions.** For a real number $p$, $$2 \log
\frac{p}{1 - p} + \frac{p}{1 - p} - \frac{1 - p}{p},$$ with a division by $0$ read as $0$ and the
conventions $\log 0 = 0$ and $\log(-x) = \log x$. Under the softmax policy-gradient dynamics with
two actions and constant payoffs $q(1) > q(2)$, this function of the probability $p \in (0, 1)$ of
the first action grows at the constant rate $2\Delta$, where $\Delta = q(1) - q(2)$.

Source: introduced here. -/
noncomputable def pgClock (p : ℝ) : ℝ := 2 * logOdds p + p / (1 - p) - (1 - p) / p

-- The softmax probability of the first of two actions is the logistic function of the logit gap.
private theorem softmax_two (w : Fin 2 → ℝ) : softmax w 0 = sigmoid (w 0 - w 1) := by
  rw [softmax, Fin.sum_univ_two, sigmoid_def, neg_sub, exp_sub]
  field_simp

-- The odds `σ(z) / (1 - σ(z))` of the logistic function are `e^z`.
private theorem sigmoid_odds (z : ℝ) : sigmoid z / (1 - sigmoid z) = exp z := by
  rw [← sigmoid_neg, ← sigmoid_mul_rexp_neg, div_mul_eq_div_div, div_self (sigmoid_pos z).ne',
    one_div, exp_neg, inv_inv]

-- A function with constant derivative `k` is affine.
private theorem eq_add_mul_of_hasDerivAt {f : ℝ → ℝ} {k : ℝ} (hf : ∀ t, HasDerivAt f k t)
    (t : ℝ) : f t = f 0 + k * t := by
  have hg : ∀ t, HasDerivAt (fun t => f t - k * t) 0 t := fun t => by
    simpa using (hf t).fun_sub ((hasDerivAt_id t).const_mul k)
  have := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) t 0
  simp only [mul_zero, sub_zero] at this
  linarith

/-- **Exact adaptation times of the two dynamics with two actions.** Let there be two actions with
payoffs $q(1) > q(2)$, gap $\Delta = q(1) - q(2)$, and let $t \mapsto y(t) \in \mathbb{R}^2$ be a
curve of logits whose coordinates are differentiable at every real $t$, with derivative $y'(t)$.
Let $\pi_t = \mathrm{softmax}(y(t))$, so that $\pi_t(1) = e^{y_1(t)} / (e^{y_1(t)} + e^{y_2(t)})$,
let $p_0 = \pi_0(1)$ and $J_t = \pi_t(1)\, q(1) + \pi_t(2)\, q(2)$, and for $p \in (0, 1)$ let
$\operatorname{logit}(p) = \log(p / (1 - p))$ and
$G(p) = 2 \operatorname{logit}(p) + p / (1 - p) - (1 - p) / p$.

1. If $y'(t)(a) = q(a) + c(t)$ for a function $c$ and all $t$ and $a$, then
   $\operatorname{logit}(\pi_t(1)) = \operatorname{logit}(p_0) + \Delta t$ for every real $t$, and
   for every $p \in (0, 1)$ and every real $t$, $\pi_t(1) \ge p$ if and only if
   $t \ge (\operatorname{logit}(p) - \operatorname{logit}(p_0)) / \Delta$.
2. If $y'(t)(a) = \pi_t(a)(q(a) - J_t)$ for all $t$ and $a$, then
   $G(\pi_t(1)) = G(p_0) + 2 \Delta t$ for every real $t$, and for every $p \in (0, 1)$ and every
   real $t$, $\pi_t(1) \ge p$ if and only if $t \ge (G(p) - G(p_0)) / (2 \Delta)$.

In the formal statement the actions $1$ and $2$ are indexed by $0$ and $1$.

Source: derived here: the two closed forms and the threshold equivalences, with their proofs. The
policy dynamics are those of D. Hennes, D. Morrill, S. Omidshafiei, R. Munos, J. Perolat, M.
Lanctot, A. Gruslys, J.-B. Lespiau, P. Parmas, E. Duéñez-Guzmán and K. Tuyls, *Neural Replicator
Dynamics*, arXiv:1906.00190, 2019, Section 3.1, equations (6) and (7), pp. 3–4, and Section 3.2,
equation (8), p. 4 (not read; unverified). In item 1 the common shift $c(t)$ may be arbitrary; the
choice $c(t) = -J_t$ gives the cited replicator logit velocity. -/
theorem softmax_two_actions_adaptation_time (y : ℝ → Fin 2 → ℝ) (q : Fin 2 → ℝ) (hq : q 1 < q 0) :
    ((∃ c : ℝ → ℝ, ∀ t a, HasDerivAt (fun s => y s a) (q a + c t) t) →
      (∀ t, logOdds (softmax (y t) 0) = logOdds (softmax (y 0) 0) + (q 0 - q 1) * t) ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ t, p ≤ softmax (y t) 0 ↔
        (logOdds p - logOdds (softmax (y 0) 0)) / (q 0 - q 1) ≤ t) ∧
    ((∀ t a, HasDerivAt (fun s => y s a)
        (softmax (y t) a * (q a - ∑ b, softmax (y t) b * q b)) t) →
      (∀ t, pgClock (softmax (y t) 0) = pgClock (softmax (y 0) 0) + 2 * (q 0 - q 1) * t) ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ t, p ≤ softmax (y t) 0 ↔
        (pgClock p - pgClock (softmax (y 0) 0)) / (2 * (q 0 - q 1)) ≤ t) := by
  have hΔ : 0 < q 0 - q 1 := sub_pos.2 hq
  set z : ℝ → ℝ := fun t => y t 0 - y t 1 with hzdef
  have hz : ∀ t, softmax (y t) 0 = sigmoid (z t) := fun t => softmax_two (y t)
  have hlogit : ∀ w, logOdds (sigmoid w) = w := fun w => by
    rw [logOdds, Real.logOdds, sigmoid_odds, log_exp]
  refine ⟨fun ⟨c, hc⟩ => ?_, fun hpg => ?_⟩
  · have hzd : ∀ t, HasDerivAt z (q 0 - q 1) t := fun t =>
      ((hc t 0).fun_sub (hc t 1)).congr_deriv (by ring)
    have hzt : ∀ t, z t = z 0 + (q 0 - q 1) * t := eq_add_mul_of_hasDerivAt hzd
    refine ⟨fun t => by rw [hz, hz, hlogit, hlogit, hzt t], fun p hp t => ?_⟩
    rw [← range_sigmoid] at hp
    obtain ⟨w, rfl⟩ := hp
    rw [hz, hz, sigmoid_le_iff, hlogit, hlogit, hzt t, div_le_iff₀ hΔ]
    constructor <;> intro h <;> linarith [mul_comm t (q 0 - q 1)]
  · have hzd : ∀ t, HasDerivAt z (2 * sigmoid (z t) * (1 - sigmoid (z t)) * (q 0 - q 1)) t := by
      intro t
      have h1 : softmax (y t) 1 = 1 - sigmoid (z t) := by
        rw [← hz, ← sum_softmax (y t), Fin.sum_univ_two]
        ring
      refine ((hpg t 0).fun_sub (hpg t 1)).congr_deriv ?_
      rw [Fin.sum_univ_two, h1, hz]
      ring
    set H : ℝ → ℝ := fun w => 2 * w + exp w - exp (-w) with hHdef
    have hHd : ∀ t, HasDerivAt (fun t => H (z t)) (2 * (q 0 - q 1)) t := by
      intro t
      refine ((((hzd t).const_mul 2).fun_add (hzd t).exp).fun_sub
        (hzd t).fun_neg.exp).congr_deriv ?_
      have hs := sigmoid_pos (z t)
      have hs1 : 1 - sigmoid (z t) ≠ 0 := (sub_pos.2 (sigmoid_lt_one (z t))).ne'
      have e1 : exp (z t) = sigmoid (z t) / (1 - sigmoid (z t)) := (sigmoid_odds _).symm
      have e2 : exp (-z t) = (1 - sigmoid (z t)) / sigmoid (z t) := by
        rw [exp_neg, e1, inv_div]
      rw [e1, e2]
      field_simp
      ring
    have hHmono : StrictMono H := fun a b hab => by
      have := exp_lt_exp.2 hab
      have := exp_lt_exp.2 (neg_lt_neg hab)
      simp only [hHdef]
      linarith
    have hG : ∀ w, pgClock (sigmoid w) = H w := fun w => by
      rw [pgClock, hlogit, sigmoid_odds, ← inv_div, sigmoid_odds, ← exp_neg, hHdef]
    have hHt : ∀ t, H (z t) = H (z 0) + 2 * (q 0 - q 1) * t := eq_add_mul_of_hasDerivAt hHd
    refine ⟨fun t => by rw [hz, hz, hG, hG, hHt t], fun p hp t => ?_⟩
    rw [← range_sigmoid] at hp
    obtain ⟨w, rfl⟩ := hp
    rw [hz, hz, hG, hG, sigmoid_le_iff, ← hHmono.le_iff_le, hHt t,
      div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (q 0 - q 1))]
    constructor <;> intro h <;> linarith [mul_comm t (2 * (q 0 - q 1))]

end Cslib.Algorithms.Lean.MarkovDecision.SoftmaxReplicator
