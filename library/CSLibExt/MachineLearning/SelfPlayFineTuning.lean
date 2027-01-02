/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Analysis.SpecialFunctions.Softplus

/-!
# The exact iterates of self-play fine-tuning

Self-play fine-tuning improves a language model without a reward model: the new policy $q'$ is
trained to tell the answers of the data, drawn from a law $p$, from the answers of the present
policy $q$, with the logistic loss of the scaled log-ratio $\beta \log (q'/q)$, and the procedure
is repeated. Here one step is solved exactly on a finite set of answers, and the iteration is
followed to its limit.

For positive weights $p, q$ on a finite set $Y$ and a reward $f : Y \to \mathbb{R}$, the
objective is $L(f) = \sum_{y, y'} p(y)\, q(y') \log \sigma(f(y) - f(y'))$, with
$\sigma(x) = 1/(1 + e^{-x})$: the expected log-likelihood of the right order of a pair made of an
answer of the data and an answer of the policy.

* `spin_step`: $L$ is maximized exactly by the rewards $\log (p/q) + c$; so for $\beta \ne 0$ and
  $Y$ nonempty the step has exactly one maximizer among the laws with full support, $q^+ \propto
  p^{1/\beta} q^{1 - 1/\beta}$.
* `spin_iterates`: starting from $q_0$, the iterates are $q_t \propto p^{1 - \kappa^t}
  q_0^{\kappa^t}$ with $\kappa = 1 - 1/\beta$; for $\beta > 1/2$ they converge to the data from
  every start, and for $\beta \le 1/2$ from no start other than the data; for $\beta = 1$ one step
  suffices, and for $\beta = 1/2$, $q_2 = q_0$.

## Implementation notes

The objective is half the sum over ordered pairs $(a, b)$ of $u \log \sigma(d) + v \log \sigma(-d)$
with $u = p(a) q(b)$, $v = p(b) q(a)$ and $d = f(a) - f(b)$. This weighted logistic loss of a pair
is largest exactly at the log odds $d = \log u - \log v$
(`Real.mul_softplus_neg_add_mul_softplus_lt_of_ne_log_div`), which is the difference of
$\log (p/q)$ at $a$ and $b$. So $\log (p/q)$ maximizes every pair term at once, and a reward
maximizes $L$ exactly when it has the same differences. A law $q'$ gives the reward
$\beta \log (q'/q) = \log (p/q) + c$ exactly when $q' \propto p^{1/\beta} q^{1 - 1/\beta}$. For the
iterates, the step does not change when $q$ is multiplied by a positive constant, and it maps
$p^{1 - s} q_0^s$ to a multiple of $p^{1 - \kappa s} q_0^{\kappa s}$, since $1/\beta + \kappa = 1$;
induction gives the closed form and the log-ratios. When $|\kappa| < 1$, $\kappa^t \to 0$ and the
closed form is continuous in $\kappa^t$. When $|\kappa| \ge 1$ and $q_0 \ne p$, some difference of
log-ratios is not zero, and $\kappa^t$ times it cannot tend to zero; $|\kappa| < 1$ exactly when
$\beta > 1/2$.

## Conventions

Laws are positive real weights with sum one on a finite set; the objective's description of one
step needs neither normalization. The step is defined for every real $\beta$; the statements
assume $\beta \ne 0$, which includes negative $\beta$ (for which $\kappa > 1$). Only one prompt is
considered.

## References

* Z. Chen, Y. Deng, H. Yuan, K. Ji and Q. Gu, *Self-Play Fine-Tuning Converts Weak Language Models
  to Strong Language Models*, ICML 2024, arXiv:2401.01335v3: Lemmas C.1 and C.2, pp. 20–21; Theorem
  5.4, p. 6, proof p. 22; Remark 5.5 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.SelfPlayFineTuning

open Finset Filter Topology
open Real (sigmoid)

variable {Y : Type*} [Fintype Y]

/-- **The objective of self-play fine-tuning.** For a finite set $Y$ of answers, real weights $p$
and $q$ on $Y$ and a reward $f : Y \to \mathbb{R}$, $L(f) = \sum_{y, y'} p(y)\, q(y') \log
\sigma(f(y) - f(y'))$, with $\sigma(x) = 1/(1 + e^{-x})$; for laws $p$ and $q$ it is the expected
log-likelihood of the right order of a pair made of an answer drawn from $p$ and an answer drawn
from $q$.

Source: the objective of Z. Chen, Y. Deng, H. Yuan, K. Ji and Q. Gu, *Self-Play Fine-Tuning Converts
Weak Language Models to Strong Language Models*, ICML 2024 (not read; unverified), with the logistic
loss, for one prompt and a finite set of answers. -/
noncomputable def objective (p q f : Y → ℝ) : ℝ :=
  ∑ y, ∑ y', p y * q y' * Real.log (sigmoid (f y - f y'))

/-- **One step of self-play fine-tuning in closed form.** For a finite set $Y$, positive weights $p$
and $q$ on $Y$ and a real number $\beta$, $q^+(y) = p(y)^{1/\beta} q(y)^{1 - 1/\beta} / \sum_{y'}
p(y')^{1/\beta} q(y')^{1 - 1/\beta}$, where $1/0$ is read as $0$, so that $q^+$ is $q$ normalized
for $\beta = 0$.

Source: the closed form of one step in Theorem 5.4 of Z. Chen, Y. Deng, H. Yuan, K. Ji and Q. Gu,
*Self-Play Fine-Tuning Converts Weak Language Models to Strong Language Models*, ICML 2024,
arXiv:2401.01335v3, p. 6 (not read; unverified), for the logistic loss and $\beta > 0$; defined here
for every real $\beta$. -/
noncomputable def step (β : ℝ) (p q : Y → ℝ) (y : Y) : ℝ :=
  p y ^ (1 / β) * q y ^ (1 - 1 / β) / ∑ y', p y' ^ (1 / β) * q y' ^ (1 - 1 / β)

/-! ### The logistic loss of a pair -/

-- `log σ(d) = -softplus (-d)`.
private lemma log_sigmoid (d : ℝ) : Real.log (sigmoid d) = -Real.softplus (-d) := by
  rw [Real.sigmoid_def, Real.log_inv, Real.softplus]

-- For positive `u, v`, `u log σ(d) + v log σ(-d)` is largest at `d = log u - log v`, and only
-- there.
private lemma pair_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (d : ℝ) :
    u * Real.log (sigmoid d) + v * Real.log (sigmoid (-d)) ≤
      u * Real.log (sigmoid (Real.log u - Real.log v)) +
        v * Real.log (sigmoid (-(Real.log u - Real.log v))) ∧
    (d ≠ Real.log u - Real.log v →
      u * Real.log (sigmoid d) + v * Real.log (sigmoid (-d)) <
        u * Real.log (sigmoid (Real.log u - Real.log v)) +
          v * Real.log (sigmoid (-(Real.log u - Real.log v)))) := by
  have h : d ≠ Real.log u - Real.log v →
      u * Real.log (sigmoid d) + v * Real.log (sigmoid (-d)) <
        u * Real.log (sigmoid (Real.log u - Real.log v)) +
          v * Real.log (sigmoid (-(Real.log u - Real.log v))) := fun hd => by
    have h := Real.mul_softplus_neg_add_mul_softplus_lt_of_ne_log_div hu hv (u := d)
      (by rwa [Real.log_div hu.ne' hv.ne'])
    rw [Real.log_div hu.ne' hv.ne'] at h
    simp only [log_sigmoid, neg_neg]
    linarith
  refine ⟨?_, h⟩
  rcases eq_or_ne d (Real.log u - Real.log v) with hd | hd
  · rw [hd]
  · exact (h hd).le

/-! ### The maximizers of the objective -/

section Objective

variable {p q : Y → ℝ}

-- The two ordered pairs of `a` and `b` together.
private noncomputable def pairTerm (p q f : Y → ℝ) (a b : Y) : ℝ :=
  p a * q b * Real.log (sigmoid (f a - f b)) + p b * q a * Real.log (sigmoid (f b - f a))

-- The objective is half the sum of the pair terms.
private lemma two_mul_objective (f : Y → ℝ) :
    2 * objective p q f = ∑ a, ∑ b, pairTerm p q f a b := by
  simp only [pairTerm, sum_add_distrib, objective]
  rw [sum_comm (f := fun a b => p b * q a * Real.log (sigmoid (f b - f a)))]
  ring

omit [Fintype Y] in
-- Each pair term is largest at `g = log (p / q)`, and only when the differences agree.
private lemma pairTerm_le (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (f : Y → ℝ) (a b : Y) :
    pairTerm p q f a b ≤ pairTerm p q (fun y => Real.log (p y / q y)) a b ∧
    (f a - f b ≠ Real.log (p a / q a) - Real.log (p b / q b) →
      pairTerm p q f a b < pairTerm p q (fun y => Real.log (p y / q y)) a b) := by
  have hu : 0 < p a * q b := mul_pos (hp a) (hq b)
  have hv : 0 < p b * q a := mul_pos (hp b) (hq a)
  have he : Real.log (p a / q a) - Real.log (p b / q b) =
      Real.log (p a * q b) - Real.log (p b * q a) := by
    rw [Real.log_div (hp a).ne' (hq a).ne', Real.log_div (hp b).ne' (hq b).ne',
      Real.log_mul (hp a).ne' (hq b).ne', Real.log_mul (hp b).ne' (hq a).ne']
    ring
  have hneg : ∀ x y : ℝ, y - x = -(x - y) := fun x y => by ring
  have h := pair_le hu hv (f a - f b)
  simp only [pairTerm, he]
  rw [hneg (f a), hneg (Real.log (p a / q a)), he]
  exact h

-- `g = log (p / q)` maximizes the objective, and exactly the rewards with the same differences
-- reach its value.
private lemma objective_le (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (f : Y → ℝ) :
    objective p q f ≤ objective p q (fun y => Real.log (p y / q y)) ∧
    (objective p q f = objective p q (fun y => Real.log (p y / q y)) →
      ∀ a b, f a - f b = Real.log (p a / q a) - Real.log (p b / q b)) := by
  set g : Y → ℝ := fun y => Real.log (p y / q y) with hg
  have h2 : ∀ w, objective p q w = (∑ a, ∑ b, pairTerm p q w a b) / 2 := fun w => by
    rw [← two_mul_objective]
    ring
  have hle : ∀ a b, pairTerm p q f a b ≤ pairTerm p q g a b := fun a b =>
    (pairTerm_le hp hq f a b).1
  refine ⟨?_, fun heq a b => ?_⟩
  · rw [h2, h2]
    have := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) => hle a b
    linarith
  · by_contra hne
    have hlt := (pairTerm_le hp hq f a b).2 hne
    have hsum : ∑ a, ∑ b, pairTerm p q f a b < ∑ a, ∑ b, pairTerm p q g a b := by
      refine sum_lt_sum (fun a _ => sum_le_sum fun b _ => hle a b) ⟨a, mem_univ a, ?_⟩
      exact sum_lt_sum (fun b _ => hle a b) ⟨b, mem_univ b, hlt⟩
    rw [h2, h2] at heq
    linarith

-- The objective depends only on the differences of the reward.
private lemma objective_congr {f f' : Y → ℝ} (h : ∀ a b, f a - f b = f' a - f' b) :
    objective p q f = objective p q f' := by
  simp only [objective, h]

-- The maximizers of the objective over all rewards.
private lemma isMax_iff [Nonempty Y] (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (f : Y → ℝ) :
    (∀ g, objective p q g ≤ objective p q f) ↔ ∃ c : ℝ, ∀ y, f y = Real.log (p y / q y) + c := by
  constructor
  · intro hf
    have heq := le_antisymm (objective_le hp hq f).1 (hf _)
    have hd := (objective_le hp hq f).2 heq
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine ⟨f y₀ - Real.log (p y₀ / q y₀), fun y => ?_⟩
    have := hd y y₀
    linarith
  · rintro ⟨c, hc⟩ g
    rw [objective_congr (f := f) (f' := fun y => Real.log (p y / q y))
      (fun a b => by rw [hc a, hc b]; ring)]
    exact (objective_le hp hq g).1

end Objective

/-! ### One step -/

section Step

variable {p q : Y → ℝ}

omit [Fintype Y] in
-- The unnormalized weights of the step are positive.
private lemma weight_pos (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (β : ℝ) (y : Y) :
    0 < p y ^ (1 / β) * q y ^ (1 - 1 / β) :=
  mul_pos (Real.rpow_pos_of_pos (hp y) _) (Real.rpow_pos_of_pos (hq y) _)

omit [Fintype Y] in
-- Their logarithm.
private lemma log_weight (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (β : ℝ) (y : Y) :
    Real.log (p y ^ (1 / β) * q y ^ (1 - 1 / β)) =
      1 / β * Real.log (p y) + (1 - 1 / β) * Real.log (q y) := by
  rw [Real.log_mul (Real.rpow_pos_of_pos (hp y) _).ne' (Real.rpow_pos_of_pos (hq y) _).ne',
    Real.log_rpow (hp y), Real.log_rpow (hq y)]

-- The step is a law with full support.
private lemma step_pos (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (β : ℝ) (y : Y) :
    0 < step β p q y :=
  div_pos (weight_pos hp hq β y)
    (sum_pos (fun y' _ => weight_pos hp hq β y') ⟨y, mem_univ y⟩)

-- Its weights sum to one.
private lemma sum_step [Nonempty Y] (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (β : ℝ) :
    ∑ y, step β p q y = 1 := by
  simp only [step]
  rw [← sum_div, div_self (sum_pos (fun y' _ => weight_pos hp hq β y') univ_nonempty).ne']

-- The reward `β log (q⁺ / q)` of the step is `log (p / q)` plus a constant.
private lemma log_step (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) {β : ℝ} (hβ : β ≠ 0) (y : Y) :
    β * Real.log (step β p q y / q y) = Real.log (p y / q y) -
      β * Real.log (∑ y', p y' ^ (1 / β) * q y' ^ (1 - 1 / β)) := by
  have hZ : 0 < ∑ y', p y' ^ (1 / β) * q y' ^ (1 - 1 / β) :=
    sum_pos (fun y' _ => weight_pos hp hq β y') ⟨y, mem_univ y⟩
  rw [step, Real.log_div (div_pos (weight_pos hp hq β y) hZ).ne' (hq y).ne',
    Real.log_div (weight_pos hp hq β y).ne' hZ.ne', log_weight hp hq β y,
    Real.log_div (hp y).ne' (hq y).ne']
  field_simp
  ring

-- A law whose reward `β log (q' / q)` is `log (p / q)` plus a constant is the step.
private lemma eq_step (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) {β : ℝ} (hβ : β ≠ 0)
    {q' : Y → ℝ} (hq' : ∀ y, 0 < q' y) (hq'1 : ∑ y, q' y = 1) {c : ℝ}
    (hc : ∀ y, β * Real.log (q' y / q y) = Real.log (p y / q y) + c) : q' = step β p q := by
  have hw : ∀ y, q' y = Real.exp (c / β) * (p y ^ (1 / β) * q y ^ (1 - 1 / β)) := by
    intro y
    have h := hc y
    rw [Real.log_div (hq' y).ne' (hq y).ne', Real.log_div (hp y).ne' (hq y).ne'] at h
    have hl : Real.log (q' y) = c / β + Real.log (p y ^ (1 / β) * q y ^ (1 - 1 / β)) := by
      rw [log_weight hp hq β y]
      field_simp
      linarith
    rw [← Real.exp_log (hq' y), hl, Real.exp_add, Real.exp_log (weight_pos hp hq β y)]
  have hZ : Real.exp (c / β) * ∑ y', p y' ^ (1 / β) * q y' ^ (1 - 1 / β) = 1 := by
    have hs : ∑ y, q' y = ∑ y, Real.exp (c / β) * (p y ^ (1 / β) * q y ^ (1 - 1 / β)) :=
      sum_congr rfl fun y _ => hw y
    rw [mul_sum, ← hs, hq'1]
  funext y
  rw [hw y, step, eq_div_iff (by
    intro h0
    rw [h0, mul_zero] at hZ
    exact zero_ne_one hZ)]
  rw [mul_comm (Real.exp (c / β)) _, mul_assoc, hZ, mul_one]

end Step

/-! ### All steps -/

section Iterates

variable {p q₀ : Y → ℝ}

-- The geometric interpolation `p^{1 - s} q₀^s`, before normalization.
private noncomputable def geom (p q₀ : Y → ℝ) (s : ℝ) (y : Y) : ℝ := p y ^ (1 - s) * q₀ y ^ s

omit [Fintype Y] in
-- The interpolation is positive.
private lemma geom_pos (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q₀ y) (s : ℝ) (y : Y) :
    0 < geom p q₀ s y :=
  mul_pos (Real.rpow_pos_of_pos (hp y) _) (Real.rpow_pos_of_pos (hq y) _)

-- The step does not change when the present law is multiplied by a positive constant.
private lemma step_smul {q : Y → ℝ} (hq : ∀ y, 0 < q y) (β : ℝ) {c : ℝ} (hc : 0 < c) :
    step β p (fun y => c * q y) = step β p q := by
  funext y
  have hw : ∀ y, p y ^ (1 / β) * (c * q y) ^ (1 - 1 / β) =
      c ^ (1 - 1 / β) * (p y ^ (1 / β) * q y ^ (1 - 1 / β)) := fun y => by
    rw [Real.mul_rpow hc.le (hq y).le]
    ring
  simp only [step, hw, ← mul_sum]
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc _).ne'

-- One step maps the interpolation of parameter `s` to that of parameter `(1 - 1/β) s`.
private lemma step_geom (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q₀ y) (β s : ℝ) :
    step β p (geom p q₀ s) =
      fun y => geom p q₀ ((1 - 1 / β) * s) y / ∑ y', geom p q₀ ((1 - 1 / β) * s) y' := by
  have hw : ∀ y, p y ^ (1 / β) * geom p q₀ s y ^ (1 - 1 / β) =
      geom p q₀ ((1 - 1 / β) * s) y := fun y => by
    simp only [geom]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos (hp y) _).le (Real.rpow_pos_of_pos (hq y) _).le,
      ← Real.rpow_mul (hp y).le, ← Real.rpow_mul (hq y).le, ← mul_assoc,
      ← Real.rpow_add (hp y)]
    congr 2 <;> ring
  funext y
  simp only [step, hw]

-- The closed form of the iterates.
private lemma iterate_step (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q₀ y) (hq1 : ∑ y, q₀ y = 1)
    (β : ℝ) (t : ℕ) :
    (step β p)^[t] q₀ =
      fun y => geom p q₀ ((1 - 1 / β) ^ t) y / ∑ y', geom p q₀ ((1 - 1 / β) ^ t) y' := by
  induction t with
  | zero =>
    funext y
    simp [geom, hq1]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    have hS : 0 < ∑ y', geom p q₀ ((1 - 1 / β) ^ t) y' := by
      obtain ⟨y₀, -⟩ : (univ : Finset Y).Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        simp [h] at hq1
      exact sum_pos (fun y _ => geom_pos hp hq _ y) ⟨y₀, mem_univ y₀⟩
    have e : (fun y => geom p q₀ ((1 - 1 / β) ^ t) y / ∑ y', geom p q₀ ((1 - 1 / β) ^ t) y') =
        fun y => (∑ y', geom p q₀ ((1 - 1 / β) ^ t) y')⁻¹ * geom p q₀ ((1 - 1 / β) ^ t) y := by
      funext y
      ring
    rw [e, step_smul (geom_pos hp hq _) β (inv_pos.2 hS), step_geom hp hq, pow_succ',
      mul_comm (1 - 1 / β)]

end Iterates

/-- **For positive weights on a finite nonempty set of answers and $\beta \ne 0$, one exact step of
self-play fine-tuning gives the policy $q^+ \propto p^{1/\beta} q^{1 - 1/\beta}$.** Let $Y$ be a
finite nonempty set and let $p, q : Y \to \mathbb{R}$ be positive (the data and the present policy).
For $f : Y \to \mathbb{R}$ let $$L(f) = \sum_{y \in Y} \sum_{y' \in Y} p(y)\, q(y') \log
\sigma\bigl(f(y) - f(y')\bigr), \qquad \sigma(x) = \frac{1}{1 + e^{-x}}.$$ Then:

1. $f$ maximizes $L$ over all real functions on $Y$ if and only if there is a real $c$ with
   $f(y) = \log (p(y)/q(y)) + c$ for every $y$;
2. for every real $\beta \ne 0$, the weights
   $q^+(y) = p(y)^{1/\beta} q(y)^{1 - 1/\beta} / \sum_{y'} p(y')^{1/\beta} q(y')^{1 - 1/\beta}$
   are positive with sum $1$, and a law $q'$ on $Y$ with positive weights maximizes
   $q'' \mapsto L(\beta \log (q''/q))$ over the laws with positive weights if and only if
   $q' = q^+$.

Source: item 1 is Lemma C.2 of Z. Chen, Y. Deng, H. Yuan, K. Ji and Q. Gu, *Self-Play Fine-Tuning
Converts Weak Language Models to Strong Language Models*, ICML 2024, arXiv:2401.01335v3, p. 20,
proof pp. 20–21 (not read; unverified), proved there through their lemma on a pair, Lemma C.1 (not
read; unverified), for the logistic loss; item 2 for $\beta > 0$ is their Theorem 5.4, p. 6, proof
p. 22 (not read; unverified), with their $\lambda$ in place of $\beta$: the maximizer is $q^+
\propto q\,(p/q)^{1/\beta}$. Derived here: item 2 for $\beta < 0$, and, on a finite set of answers,
that $q^+$ is the only maximizer among the laws with positive weights, with their proofs. -/
theorem spin_step [Nonempty Y] {p q : Y → ℝ} (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) :
    (∀ f : Y → ℝ, (∀ g, objective p q g ≤ objective p q f) ↔
      ∃ c : ℝ, ∀ y, f y = Real.log (p y / q y) + c) ∧
    ∀ β : ℝ, β ≠ 0 → (∀ y, 0 < step β p q y) ∧ ∑ y, step β p q y = 1 ∧
      ∀ q' : Y → ℝ, (∀ y, 0 < q' y) → ∑ y, q' y = 1 →
        ((∀ q'' : Y → ℝ, (∀ y, 0 < q'' y) → ∑ y, q'' y = 1 →
            objective p q (fun y => β * Real.log (q'' y / q y)) ≤
              objective p q (fun y => β * Real.log (q' y / q y))) ↔ q' = step β p q) := by
  refine ⟨isMax_iff hp hq, fun β hβ => ⟨step_pos hp hq β, sum_step hp hq β,
    fun q' hq' hq'1 => ⟨fun hmax => ?_, fun hq'eq q'' _ _ => ?_⟩⟩⟩
  · -- The step reaches the largest value of the objective, so `q'` does too.
    have hstep : ∀ g, objective p q g ≤
        objective p q (fun y => β * Real.log (step β p q y / q y)) :=
      (isMax_iff hp hq _).2 ⟨-(β * Real.log (∑ y', p y' ^ (1 / β) * q y' ^ (1 - 1 / β))),
        fun y => by rw [log_step hp hq hβ y]; ring⟩
    have hq'max : ∀ g, objective p q g ≤ objective p q (fun y => β * Real.log (q' y / q y)) :=
      fun g => (hstep g).trans (hmax _ (step_pos hp hq β) (sum_step hp hq β))
    obtain ⟨c, hc⟩ := (isMax_iff hp hq _).1 hq'max
    exact eq_step hp hq hβ hq' hq'1 hc
  · subst hq'eq
    exact (isMax_iff hp hq _).2
      ⟨-(β * Real.log (∑ y', p y' ^ (1 / β) * q y' ^ (1 - 1 / β))),
        fun y => by rw [log_step hp hq hβ y]; ring⟩ _

/-- **On a finite set of answers, for laws with positive weights and $\beta \ne 0$, the iterates of
exact self-play fine-tuning are explicit, converge to the data from every start when $\beta > 1/2$,
and from no start other than the data when $\beta \le 1/2$.** Let $Y$ be a finite set, let $p$ and
$q_0$ be laws on $Y$ with positive weights, let $\beta \ne 0$ and $\kappa = 1 - 1/\beta$, and let
$$q_{t+1}(y) = \frac{p(y)^{1/\beta} q_t(y)^{1 - 1/\beta}} {\sum_{y'} p(y')^{1/\beta} q_t(y')^{1 -
1/\beta}}.$$ Then:

1. for every $t \ge 0$ and $y$,
   $q_t(y) = p(y)^{1 - \kappa^t} q_0(y)^{\kappa^t} / \sum_{y'} p(y')^{1 - \kappa^t}
   q_0(y')^{\kappa^t}$;
2. for every $t \ge 0$ and $y, y'$, $\log (q_t(y)/p(y)) - \log (q_t(y')/p(y')) =
   \kappa^t \bigl(\log (q_0(y)/p(y)) - \log (q_0(y')/p(y'))\bigr)$;
3. if $\beta > 1/2$, then $q_t(y) \to p(y)$ as $t \to \infty$, for every $y$;
4. if $\beta \le 1/2$ and $q_0 \ne p$, then $q_t(y)$ does not converge to $p(y)$ for some $y$;
5. if $\beta = 1$, then $q_1 = p$;
6. if $\beta = 1/2$, then $q_2 = q_0$.

Source: derived here. The iteration is that of Z. Chen, Y. Deng, H. Yuan, K. Ji and Q. Gu,
*Self-Play Fine-Tuning Converts Weak Language Models to Strong Language Models*, ICML 2024,
arXiv:2401.01335v3, whose Remark 5.5 discusses the iterates informally, without a closed form or a
threshold (not read; unverified). -/
theorem spin_iterates {β : ℝ} (hβ : β ≠ 0) {p q₀ : Y → ℝ} (hp : ∀ y, 0 < p y)
    (hp1 : ∑ y, p y = 1) (hq : ∀ y, 0 < q₀ y) (hq1 : ∑ y, q₀ y = 1) :
    (∀ (t : ℕ) (y : Y), (step β p)^[t] q₀ y = p y ^ (1 - (1 - 1 / β) ^ t) *
      q₀ y ^ ((1 - 1 / β) ^ t) / ∑ y', p y' ^ (1 - (1 - 1 / β) ^ t) * q₀ y' ^ ((1 - 1 / β) ^ t)) ∧
    (∀ (t : ℕ) (y y' : Y), Real.log ((step β p)^[t] q₀ y / p y) -
      Real.log ((step β p)^[t] q₀ y' / p y') =
        (1 - 1 / β) ^ t * (Real.log (q₀ y / p y) - Real.log (q₀ y' / p y'))) ∧
    (1 / 2 < β → ∀ y, Tendsto (fun t => (step β p)^[t] q₀ y) atTop (𝓝 (p y))) ∧
    (β ≤ 1 / 2 → q₀ ≠ p → ∃ y, ¬ Tendsto (fun t => (step β p)^[t] q₀ y) atTop (𝓝 (p y))) ∧
    (β = 1 → step β p q₀ = p) ∧
    (β = 1 / 2 → (step β p)^[2] q₀ = q₀) := by
  set κ := 1 - 1 / β with hκ
  have hne : (univ : Finset Y).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hp1
  have hS : ∀ s, 0 < ∑ y', geom p q₀ s y' := fun s =>
    sum_pos (fun y _ => geom_pos hp hq s y) hne
  have hclosed := iterate_step hp hq hq1 β
  -- The log-ratios.
  have hlog : ∀ (t : ℕ) (y y' : Y), Real.log ((step β p)^[t] q₀ y / p y) -
      Real.log ((step β p)^[t] q₀ y' / p y') =
        κ ^ t * (Real.log (q₀ y / p y) - Real.log (q₀ y' / p y')) := by
    intro t y y'
    have hl : ∀ y, Real.log ((step β p)^[t] q₀ y / p y) =
        κ ^ t * Real.log (q₀ y / p y) - Real.log (∑ y', geom p q₀ (κ ^ t) y') := by
      intro y
      rw [hclosed t, Real.log_div (div_pos (geom_pos hp hq _ y) (hS _)).ne' (hp y).ne',
        Real.log_div (geom_pos hp hq _ y).ne' (hS _).ne', geom,
        Real.log_mul (Real.rpow_pos_of_pos (hp y) _).ne' (Real.rpow_pos_of_pos (hq y) _).ne',
        Real.log_rpow (hp y), Real.log_rpow (hq y), Real.log_div (hq y).ne' (hp y).ne']
      ring
    rw [hl y, hl y']
    ring
  -- The iterates as a continuous function of `κ ^ t`.
  have hcont : ∀ y, Continuous fun s : ℝ => geom p q₀ s y / ∑ y', geom p q₀ s y' := by
    intro y
    have hg : ∀ y, Continuous fun s : ℝ => geom p q₀ s y := fun y =>
      (continuous_const.rpow (continuous_const.sub continuous_id)
        fun _ => Or.inl (hp y).ne').mul
      (continuous_const.rpow continuous_id fun _ => Or.inl (hq y).ne')
    exact (hg y).div (continuous_finsetSum _ fun y' _ => hg y') fun s => (hS s).ne'
  have hlim0 : ∀ y, geom p q₀ 0 y / ∑ y', geom p q₀ 0 y' = p y := fun y => by
    simp [geom, hp1]
  refine ⟨fun t y => by rw [hclosed t]; rfl, hlog, fun hβ2 y => ?_, fun hβ2 hq₀ => ?_,
    fun hβ1 => ?_, fun hβ2 => ?_⟩
  · -- Convergence for `|κ| < 1`.
    have hβ0 : 0 < β := by linarith
    have hκ1 : |κ| < 1 := by
      have h1 : 0 < 1 / β := by positivity
      have h2 : 1 / β < 2 := by
        rw [div_lt_iff₀ hβ0]
        linarith
      rw [abs_lt]
      constructor <;> linarith
    have ht := ((hcont y).tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hκ1)
    rw [hlim0 y] at ht
    refine ht.congr fun t => ?_
    simp only [Function.comp_apply, hclosed t, hκ]
  · -- No convergence for `|κ| ≥ 1` unless `q₀ = p`.
    have hκ1 : 1 ≤ |κ| := by
      rcases lt_or_gt_of_ne hβ with hneg | hpos
      · have : 1 / β < 0 := by rw [one_div]; exact inv_lt_zero.2 hneg
        rw [abs_of_pos (by linarith)]
        linarith
      · have : 2 ≤ 1 / β := by
          rw [le_div_iff₀ hpos]
          linarith
        rw [abs_of_neg (by linarith)]
        linarith
    -- Some log-ratio difference is not zero.
    obtain ⟨y, y', hD⟩ : ∃ y y', Real.log (q₀ y / p y) - Real.log (q₀ y' / p y') ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨y₀, -⟩ := hne
      have hr : ∀ y, q₀ y = q₀ y₀ / p y₀ * p y := fun y => by
        have h := hcon y y₀
        have hpos : 0 < q₀ y / p y := div_pos (hq y) (hp y)
        have hpos0 : 0 < q₀ y₀ / p y₀ := div_pos (hq y₀) (hp y₀)
        have : q₀ y / p y = q₀ y₀ / p y₀ :=
          Real.log_injOn_pos (Set.mem_Ioi.2 hpos) (Set.mem_Ioi.2 hpos0) (by linarith)
        rw [div_eq_iff (hp y).ne'] at this
        exact this
      have hc1 : q₀ y₀ / p y₀ = 1 := by
        have := congrArg (fun f : Y → ℝ => ∑ y, f y) (funext hr)
        simp only [← mul_sum, hp1, hq1, mul_one] at this
        exact this.symm
      exact hq₀ (funext fun y => by rw [hr y, hc1, one_mul])
    by_contra hall
    push Not at hall
    have hlim : Tendsto (fun t : ℕ => κ ^ t * (Real.log (q₀ y / p y) -
        Real.log (q₀ y' / p y'))) atTop (𝓝 0) := by
      have h1 := ((hall y).div_const (p y)).log (div_ne_zero (hp y).ne' (hp y).ne')
      have h2 := ((hall y').div_const (p y')).log (div_ne_zero (hp y').ne' (hp y').ne')
      have h3 := h1.sub h2
      rw [div_self (hp y).ne', div_self (hp y').ne', Real.log_one, sub_self] at h3
      exact h3.congr fun t => hlog t y y'
    have hpow : Tendsto (fun t : ℕ => κ ^ t) atTop (𝓝 0) := by
      have := hlim.mul_const (Real.log (q₀ y / p y) - Real.log (q₀ y' / p y'))⁻¹
      rw [zero_mul] at this
      exact this.congr fun t => by field_simp
    obtain ⟨t, ht⟩ := (hpow.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))).exists
    rw [abs_pow] at ht
    exact absurd (one_le_pow₀ hκ1) (not_le.2 ht)
  · -- `β = 1`: one step reaches the data.
    funext y
    subst hβ1
    simp [step, hp1]
  · -- `β = 1/2`: two steps return to the start.
    funext y
    have h2 := congrFun (hclosed 2) y
    rw [h2]
    have hk : (1 - 1 / β) ^ 2 = 1 := by
      rw [hβ2]
      norm_num
    simp only [hk]
    norm_num [geom, hq1]

end Cslib.MachineLearning.SelfPlayFineTuning
