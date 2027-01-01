/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Unlearning one answer: every gradient flow reweighted by a factor $c \ge 0$ follows one path

A softmax policy $\pi_z(y) = e^{z_y} / \sum_{y'} e^{z_{y'}}$ on finitely many answers, at least
two, is to forget an answer $f$. Its logits $z(t)$ follow a differentiable curve with
$$
z'(t) = -c(t) \, (e_f - \pi_{z(t)}), \qquad c(t) \ge 0,
$$
where $e_f$ is the indicator of $f$: with $c = 1$ this is the gradient flow, gradient ascent in
continuous time, on the negative log-probability of $f$, and the unlearning losses that reweight
this gradient by a nonnegative factor, such as negative preference optimization, give other factors
$c(t)$. Where does the policy go, and does the factor change it?

* `unlearningWeight`, `unlearningPath`: for a start law $\pi_0$ (any real weights in the
  definitions), the forgotten answer $f$ and a position $u$, the law $\pi_u$ proportional to
  $\pi_0(f) \prod_{y \ne f} (1 - u \pi_0(y))$ at $f$ and to $\pi_0(y) / (1 - u \pi_0(y))$ at
  $y \ne f$.
* `unlearning_path`: for every such curve, at least two answers and every $c \ge 0$, there is a
  nondecreasing position $u(t)$ with $u(0) = 0$ and $1 - u(t) \pi_0(y) > 0$ for $y \ne f$ such that
  $\pi_{z(t)} = \pi_{u(t)}$ for every $t$, with $\pi_0 = \pi_{z(0)}$: the path does not depend on
  the factor $c$, which only sets the speed along it.
* `unlearning_ratio_monotone`: for every such curve and answers $y, y' \ne f$ with
  $\pi_0(y') < \pi_0(y)$, the ratio $\pi_{z(t)}(y) / \pi_{z(t)}(y')$ does not decrease with $t$.
* `tendsto_unlearning_forgotten`: for every such curve, at least two answers, and a primitive $C$
  of $c$ with $C(t) \to +\infty$ as $t \to +\infty$, $\pi_{z(t)}(f) \to 0$.

**Reading.** For a softmax policy on finitely many answers, at least two, the gradient flow of the
negative log-probability of one answer and every flow that multiplies its gradient by a factor
$c(t) \ge 0$ move the policy along the same path of laws, in the same order; the factor changes only
the speed. Along the path the ratio of another answer more likely at the start to a less likely one
does not decrease, and when $c$ has a primitive that tends to $+\infty$ the forgotten answer loses
all its probability. From $\pi_0 = (1/2, 3/10, 1/5)$ for $f$ and two other answers, the position
$u = 2$ gives the law $(36/361, 225/361, 100/361)$, whatever $c$.

## References

* J. Jang, D. Yoon, S. Yang, S. Cha, M. Lee, L. Logeswaran and M. Seo, *Knowledge Unlearning for
  Mitigating Privacy Risks in Language Models*, Annual Meeting of the Association for
  Computational Linguistics (ACL), 2023.
* R. Zhang, L. Lin, Y. Bai and S. Mei, *Negative Preference Optimization: From Catastrophic
  Collapse to Effective Unlearning*, preprint, 2024.
-/

@[expose] public section

open Finset Filter Topology Real

namespace Cslib.MachineLearning.VerifiableRewards

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **Weights of the unlearning path.** For real weights $\pi_0$ on finitely many answers (a start
law in the theorems), an answer $f$ and a real position $u$, the weight is
$\pi_0(f) \prod_{y \ne f} (1 - u \pi_0(y))$ at $f$ and $\pi_0(y) / (1 - u \pi_0(y))$ at $y \ne f$;
the latter is $0$ when $1 - u \pi_0(y) = 0$, by the convention $x / 0 = 0$.

Source: introduced here, as notation. -/
noncomputable def unlearningWeight (π₀ : Y → ℝ) (f : Y) (u : ℝ) (y : Y) : ℝ :=
  if y = f then π₀ f * ∏ y' ∈ univ.erase f, (1 - u * π₀ y') else π₀ y / (1 - u * π₀ y)

/-- **The normalized weights of the unlearning path.** For real weights $\pi_0$ on finitely many
answers (a start law in the theorems), an answer $f$ and a real position $u$, $\pi_u$ is the weight
of the unlearning path at $u$ divided by the total weight; it is a probability law when all the
weights are positive, and it is $0$ when the total weight is $0$, by the convention $x / 0 = 0$.

Source: introduced here, as notation. -/
noncomputable def unlearningPath (π₀ : Y → ℝ) (f : Y) (u : ℝ) (y : Y) : ℝ :=
  unlearningWeight π₀ f u y / ∑ y', unlearningWeight π₀ f u y'

-- The derivative of a logit other than `f` along the flow.
private lemma hasDerivAt_logit {f : Y} {c : ℝ → ℝ} {z : ℝ → Y → ℝ}
    (hz : ∀ t y, HasDerivAt (fun τ => z τ y)
      (-(c t) * ((if y = f then 1 else 0) - softmax (z t) y)) t) {y : Y} (hy : y ≠ f) (t : ℝ) :
    HasDerivAt (fun τ => z τ y) (c t * softmax (z t) y) t := by
  convert hz t y using 1
  rw [ite_eq_right hy]
  ring

-- The derivative of `exp (-z y)` for a logit other than `f`: `-c / ∑ exp z`.
private lemma hasDerivAt_exp_neg_logit {f : Y} {c : ℝ → ℝ} {z : ℝ → Y → ℝ}
    (hz : ∀ t y, HasDerivAt (fun τ => z τ y)
      (-(c t) * ((if y = f then 1 else 0) - softmax (z t) y)) t) {y : Y} (hy : y ≠ f) (t : ℝ) :
    HasDerivAt (fun τ => exp (-z τ y)) (-(c t) / ∑ y', exp (z t y')) t := by
  have : Nonempty Y := ⟨f⟩
  convert ((hasDerivAt_logit hz hy t).neg).exp using 1
  simp only [Pi.neg_apply, softmax, exp_neg]
  have h1 := exp_pos (z t y)
  have h2 := sum_exp_pos (z t)
  field_simp

-- The sum of the logits is constant along the flow.
private lemma sum_logit_eq {f : Y} {c : ℝ → ℝ} {z : ℝ → Y → ℝ}
    (hz : ∀ t y, HasDerivAt (fun τ => z τ y)
      (-(c t) * ((if y = f then 1 else 0) - softmax (z t) y)) t) (t : ℝ) :
    ∑ y, z t y = ∑ y, z 0 y := by
  have : Nonempty Y := ⟨f⟩
  suffices h : ∀ τ, HasDerivAt (fun τ => ∑ y, z τ y) 0 τ from
    is_const_of_deriv_eq_zero (fun τ => (h τ).differentiableAt) (fun τ => (h τ).deriv) t 0
  intro τ
  convert HasDerivAt.fun_sum (u := univ) fun y _ => hz τ y using 1
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_softmax, Finset.sum_ite_eq' univ f,
    ite_eq_left (mem_univ f)]
  ring

-- Along the flow, the logits are those of the path law, up to the factor `∑ exp (z 0)`.
private lemma exp_logit_eq {f : Y} {y₀ : Y} (hy₀ : y₀ ≠ f) {c : ℝ → ℝ} {z : ℝ → Y → ℝ}
    (hz : ∀ t y, HasDerivAt (fun τ => z τ y)
      (-(c t) * ((if y = f then 1 else 0) - softmax (z t) y)) t) (t : ℝ) :
    (∀ y, y ≠ f → 1 - (∑ y', exp (z 0 y')) * (exp (-z 0 y₀) - exp (-z t y₀)) *
        softmax (z 0) y = exp (z 0 y) * exp (-z t y)) ∧
      ∀ y, exp (z t y) = (∑ y', exp (z 0 y')) * unlearningWeight (softmax (z 0)) f
        ((∑ y', exp (z 0 y')) * (exp (-z 0 y₀) - exp (-z t y₀))) y := by
  have : Nonempty Y := ⟨f⟩
  have hZ₀ := sum_exp_pos (z 0)
  set Z₀ := ∑ y', exp (z 0 y') with hZ₀def
  have hdiff : ∀ y, y ≠ f → exp (-z t y) - exp (-z t y₀) = exp (-z 0 y) - exp (-z 0 y₀) := by
    intro y hy
    suffices h : ∀ τ, HasDerivAt (fun τ => exp (-z τ y) - exp (-z τ y₀)) 0 τ from
      is_const_of_deriv_eq_zero (fun τ => (h τ).differentiableAt) (fun τ => (h τ).deriv) t 0
    intro τ
    convert (hasDerivAt_exp_neg_logit hz hy τ).sub (hasDerivAt_exp_neg_logit hz hy₀ τ) using 1
    ring
  have hone : ∀ y, y ≠ f → 1 - Z₀ * (exp (-z 0 y₀) - exp (-z t y₀)) * softmax (z 0) y =
      exp (z 0 y) * exp (-z t y) := by
    intro y hy
    have h := hdiff y hy
    have e : exp (z 0 y) * exp (-z 0 y) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have h' : exp (-z t y) = exp (-z 0 y) - exp (-z 0 y₀) + exp (-z t y₀) := by linarith
    rw [softmax, ← hZ₀def, h']
    field_simp
    linear_combination -e
  refine ⟨hone, fun y => ?_⟩
  by_cases hy : y = f
  · subst hy
    rw [unlearningWeight, ite_eq_left rfl]
    have hsum := sum_logit_eq hz t
    rw [← Finset.add_sum_erase univ _ (mem_univ y), ← Finset.add_sum_erase univ _ (mem_univ y)]
      at hsum
    have hzf : z t y = z 0 y + ∑ y' ∈ univ.erase y, (z 0 y' + -z t y') := by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
      linarith
    rw [hzf, exp_add, exp_sum, softmax, ← hZ₀def]
    rw [Finset.prod_congr rfl fun y' hy' => by
      rw [exp_add, ← hone y' (Finset.ne_of_mem_erase hy')]]
    field_simp
  · rw [unlearningWeight, ite_eq_right hy, hone y hy, softmax, ← hZ₀def]
    have h1 := exp_pos (z 0 y)
    have h2 := exp_pos (-z t y)
    have e : exp (z t y) * exp (-z t y) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    field_simp
    linarith [e]

-- The position on the path moves forward.
private lemma position_monotone {f : Y} {y₀ : Y} (hy₀ : y₀ ≠ f) {c : ℝ → ℝ} {z : ℝ → Y → ℝ}
    (hc : ∀ t, 0 ≤ c t)
    (hz : ∀ t y, HasDerivAt (fun τ => z τ y)
      (-(c t) * ((if y = f then 1 else 0) - softmax (z t) y)) t) :
    Monotone fun t => (∑ y', exp (z 0 y')) * (exp (-z 0 y₀) - exp (-z t y₀)) := by
  have : Nonempty Y := ⟨f⟩
  have hZ₀ := sum_exp_pos (z 0)
  refine monotone_of_hasDerivAt_nonneg
    (fun t => ((hasDerivAt_exp_neg_logit hz hy₀ t).const_sub (exp (-z 0 y₀))).const_mul
      (∑ y', exp (z 0 y'))) fun t => ?_
  have := sum_exp_pos (z t)
  have := hc t
  rw [Pi.zero_apply, neg_div, neg_neg]
  positivity

/-- **For at least two answers and every factor $c(t) \ge 0$, logits with
$z'(t) = -c(t)(e_f - \pi_{z(t)})$ keep the softmax policy on the path $\pi_u$, proportional to
$\pi_0(f) \prod_{y \ne f} (1 - u \pi_0(y))$ at $f$ and to $\pi_0(y) / (1 - u \pi_0(y))$ at
$y \ne f$, at a position $u(t)$ that starts at $0$ and does not decrease; the path does not depend
on $c$.** Let finitely many answers, at least two, have logits $z(t)$ along a curve with
$z'(t) = -c(t)(e_f - \pi_{z(t)})$ at every $t$, where $c(t) \ge 0$, $e_f$ is the indicator of $f$
and $\pi_z$ the softmax. Then there is a position $u(t)$ with $u(0) = 0$, nondecreasing in $t$, and
$1 - u(t) \pi_0(y) > 0$ for every $t$ and every $y \ne f$, such that $\pi_{z(t)} = \pi_{u(t)}$ for
every $t$, where $\pi_0 = \pi_{z(0)}$.

Source: derived here. With $c = 1$ the curve is the gradient flow, in continuous time, of the
negative log-probability of $f$, whose discrete steps are the unlearning rule of J. Jang, D. Yoon,
S. Yang, S. Cha, M. Lee, L. Logeswaran and M. Seo,
*Knowledge Unlearning for Mitigating Privacy Risks in Language Models*, Annual Meeting of the
Association for Computational Linguistics (ACL), 2023, whose gradient in the logits is
$\pi_z - e_f$, the gradient of the cross-entropy of the softmax at $f$; in substance, the gradient
of negative preference optimization is that of gradient ascent multiplied by an adaptive factor, in
R. Zhang, L. Lin, Y. Bai and S. Mei, *Negative Preference Optimization: From Catastrophic Collapse
to Effective Unlearning*, preprint, 2024. -/
theorem unlearning_path {f : Y} (hY : ∃ y, y ≠ f) {c : ℝ → ℝ} {z : ℝ → Y → ℝ}
    (hc : ∀ t, 0 ≤ c t)
    (hz : ∀ t y, HasDerivAt (fun τ => z τ y)
      (-(c t) * ((if y = f then 1 else 0) - softmax (z t) y)) t) :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ Monotone u ∧
      (∀ t y, y ≠ f → 0 < 1 - u t * softmax (z 0) y) ∧
      ∀ t, softmax (z t) = unlearningPath (softmax (z 0)) f (u t) := by
  obtain ⟨y₀, hy₀⟩ := hY
  have : Nonempty Y := ⟨f⟩
  have hZ₀ := sum_exp_pos (z 0)
  refine ⟨fun t => (∑ y', exp (z 0 y')) * (exp (-z 0 y₀) - exp (-z t y₀)), by simp, ?_,
    fun t y hy => ?_, fun t => ?_⟩
  · exact position_monotone hy₀ hc hz
  · rw [(exp_logit_eq hy₀ hz t).1 y hy]
    positivity
  · funext y
    have h := (exp_logit_eq hy₀ hz t).2
    rw [unlearningPath, softmax, h y]
    simp only [h]
    rw [← Finset.mul_sum, mul_div_mul_left _ _ hZ₀.ne']

/-- **Along the flow that forgets $f$ with a factor $c \ge 0$, the ratio of another answer more
likely at the start to a less likely one does not decrease.** For logits along a curve with
$z'(t) = -c(t)(e_f - \pi_{z(t)})$, $c(t) \ge 0$, and answers $y, y' \ne f$ with
$\pi_{z(0)}(y') < \pi_{z(0)}(y)$, the ratio $\pi_{z(t)}(y) / \pi_{z(t)}(y')$ is nondecreasing in
$t$.

Source: derived here. -/
theorem unlearning_ratio_monotone {f : Y} {c : ℝ → ℝ} {z : ℝ → Y → ℝ} (hc : ∀ t, 0 ≤ c t)
    (hz : ∀ t y, HasDerivAt (fun τ => z τ y)
      (-(c t) * ((if y = f then 1 else 0) - softmax (z t) y)) t)
    {y y' : Y} (hy : y ≠ f) (hy' : y' ≠ f) (hlt : softmax (z 0) y' < softmax (z 0) y) :
    Monotone fun t => softmax (z t) y / softmax (z t) y' := by
  have : Nonempty Y := ⟨f⟩
  have hZ₀ := sum_exp_pos (z 0)
  have hmono := position_monotone hy hc hz
  -- the ratio along the path
  have hratio : ∀ t, softmax (z t) y / softmax (z t) y' =
      (softmax (z 0) y * (1 - (∑ x, exp (z 0 x)) * (exp (-z 0 y) - exp (-z t y)) *
        softmax (z 0) y')) /
      (softmax (z 0) y' * (1 - (∑ x, exp (z 0 x)) * (exp (-z 0 y) - exp (-z t y)) *
        softmax (z 0) y)) := fun t => by
    obtain ⟨hone, hexp⟩ := exp_logit_eq hy hz t
    have hpy := hone y hy
    have hpy' := hone y' hy'
    have h1 : 0 < exp (z 0 y) * exp (-z t y) := by positivity
    have h2 : 0 < exp (z 0 y') * exp (-z t y') := by positivity
    rw [softmax, softmax, div_div_div_cancel_right₀ (sum_exp_pos (z t)).ne', hexp y, hexp y',
      unlearningWeight, unlearningWeight, ite_eq_right hy, ite_eq_right hy',
      mul_div_mul_left _ _ hZ₀.ne']
    rw [hpy, hpy'] at *
    have h3 := softmax_pos (z 0) y
    have h4 := softmax_pos (z 0) y'
    field_simp
  intro t t' htt'
  obtain ⟨hone, -⟩ := exp_logit_eq hy hz t
  obtain ⟨hone', -⟩ := exp_logit_eq hy hz t'
  have hp := hone y hy
  have hq := hone y' hy'
  have hp' := hone' y hy
  have hq' := hone' y' hy'
  have hpos1 : 0 < exp (z 0 y) * exp (-z t y) := by positivity
  have hpos2 : 0 < exp (z 0 y') * exp (-z t y') := by positivity
  have hpos3 : 0 < exp (z 0 y) * exp (-z t' y) := by positivity
  have hpos4 : 0 < exp (z 0 y') * exp (-z t' y') := by positivity
  have hu := hmono htt'
  simp only at hu
  simp only [hratio]
  set u := (∑ x, exp (z 0 x)) * (exp (-z 0 y) - exp (-z t y))
  set u' := (∑ x, exp (z 0 x)) * (exp (-z 0 y) - exp (-z t' y))
  have ha := softmax_pos (z 0) y
  have hb := softmax_pos (z 0) y'
  rw [div_le_div_iff₀ (by rw [hp]; positivity) (by rw [hp']; positivity)]
  have : (1 - u * softmax (z 0) y') * (1 - u' * softmax (z 0) y) ≤
      (1 - u' * softmax (z 0) y') * (1 - u * softmax (z 0) y) := by nlinarith
  have hab := mul_pos ha hb
  nlinarith

/-- **For at least two answers and a factor $c \ge 0$ with a primitive that tends to $+\infty$, the
forgotten answer loses all its probability.** For finitely many answers, at least two, logits along
a curve with $z'(t) = -c(t)(e_f - \pi_{z(t)})$, $c(t) \ge 0$, and a primitive $C$ of $c$ with
$C(t) \to +\infty$ as $t \to +\infty$, the probability $\pi_{z(t)}(f)$ tends to $0$.

Source: derived here. -/
theorem tendsto_unlearning_forgotten {f : Y} (hY : ∃ y, y ≠ f) {c C : ℝ → ℝ} {z : ℝ → Y → ℝ}
    (hc : ∀ t, 0 ≤ c t)
    (hz : ∀ t y, HasDerivAt (fun τ => z τ y)
      (-(c t) * ((if y = f then 1 else 0) - softmax (z t) y)) t)
    (hC : ∀ t, HasDerivAt C (c t) t) (hCtop : Tendsto C atTop atTop) :
    Tendsto (fun t => softmax (z t) f) atTop (𝓝 0) := by
  obtain ⟨y₀, hy₀⟩ := hY
  have : Nonempty Y := ⟨f⟩
  -- the logit of `f` decreases, the others increase
  have hzf : Antitone fun t => z t f := antitone_of_hasDerivAt_nonpos (fun t => hz t f) fun t => by
    have h1 : softmax (z t) f ≤ 1 := by
      rw [← sum_softmax (z t)]
      exact Finset.single_le_sum (f := fun y => softmax (z t) y)
        (fun y _ => (softmax_pos (z t) y).le) (mem_univ f)
    have := hc t
    rw [Pi.zero_apply, ite_eq_left rfl]
    nlinarith
  set W : ℝ → ℝ := fun t => ∑ y ∈ univ.erase f, exp (z t y) with hW
  have hWmono : Monotone W := fun a b hab => Finset.sum_le_sum fun y hy => by
    have hyf := Finset.ne_of_mem_erase hy
    exact exp_le_exp.2 (monotone_of_hasDerivAt_nonneg (hasDerivAt_logit hz hyf) (fun t => by
      have := softmax_pos (z t) y; have := hc t; positivity) hab)
  have hZ : ∀ t, ∑ y, exp (z t y) = exp (z t f) + W t := fun t =>
    (Finset.add_sum_erase univ _ (mem_univ f)).symm
  have hW0 : ∀ t, 0 < W t := fun t =>
    Finset.sum_pos (fun y _ => exp_pos _) ⟨y₀, Finset.mem_erase.2 ⟨hy₀, mem_univ _⟩⟩
  -- `W` is unbounded, since `exp (-z y₀)` decreases at the rate `c / ∑ exp z` and stays positive
  have hWtop : Tendsto W atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hWmono fun b => ?_
    by_contra hcon
    push Not at hcon
    set K := exp (z 0 f) + b with hK
    have hKpos : 0 < K := by
      have := hcon 0; have := hW0 0; have := exp_pos (z 0 f); linarith
    have hZK : ∀ t, 0 ≤ t → ∑ y, exp (z t y) ≤ K := fun t ht => by
      rw [hZ t]
      have := exp_le_exp.2 (hzf ht)
      have := hcon t
      linarith
    -- `exp (-z t y₀) + C t / K` decreases on `[0, ∞)`
    have hanti : AntitoneOn (fun t => exp (-z t y₀) + C t / K) (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun t _ => ((hasDerivAt_exp_neg_logit hz hy₀ t).add
          ((hC t).div_const K)).continuousAt.continuousWithinAt)
        (fun t _ => ((hasDerivAt_exp_neg_logit hz hy₀ t).add
          ((hC t).div_const K)).hasDerivWithinAt) fun t ht => ?_
      rw [interior_Ici, Set.mem_Ioi] at ht
      have hZt := sum_exp_pos (z t)
      have := hZK t ht.le
      have := hc t
      rw [neg_div, ← sub_eq_neg_add, sub_nonpos]
      exact div_le_div_of_nonneg_left this hZt (hZK t ht.le)
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hCtop.eventually_ge_atTop (C 0 + K * (exp (-z 0 y₀) + 1)))
    have h := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_max_right T 0))
      (le_max_right T 0)
    have hCT := hT (max T 0) (le_max_left T 0)
    have hpos := exp_pos (-z (max T 0) y₀)
    simp only at h
    have : C (max T 0) / K ≥ C 0 / K + (exp (-z 0 y₀) + 1) := by
      rw [ge_iff_le, div_add' _ _ _ hKpos.ne', div_le_div_iff_of_pos_right hKpos]
      linarith
    linarith
  -- squeeze
  have hlim : Tendsto (fun t => exp (z 0 f) / W t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hWtop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t => (softmax_pos (z t) f).le) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [softmax, hZ t]
  have h1 := exp_le_exp.2 (hzf ht)
  have h2 := hW0 t
  have h3 := exp_pos (z t f)
  rw [div_le_div_iff₀ (by positivity) h2]
  nlinarith

end Cslib.MachineLearning.VerifiableRewards
