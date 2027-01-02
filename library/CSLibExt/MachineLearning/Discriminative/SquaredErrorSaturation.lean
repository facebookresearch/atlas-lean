/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Discriminative.LogisticRegression
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Logic.Function.Iterate
import MathlibExt.Probability.Statistics.ErrorsInVariables.LogisticCalibration
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Squared error saturates for a logistic output, cross-entropy does not

A model gives the score $z \in \mathbb{R}$ and the probability $\sigma(z) = 1/(1 + e^{-z})$ to the
label $1$, the label of the example. Two losses are compared: the squared error $(1 - \sigma(z))^2$
and the cross-entropy $\log(1 + e^{z}) - z$, the log-loss of logistic regression for the label $1$.
Gradient descent with a step $\eta > 0$ moves the score from $z_k$ to
$z_{k+1} = z_k - \eta \ell'(z_k)$ for the loss $\ell$.

* `hasDerivAt_squaredError`: for every score $z$, the slope of the cross-entropy is $\sigma(z) - 1$,
  the slope of the squared error is $2\sigma(z)(1 - \sigma(z))$ times it, and the factor is at most
  $1/2$ and tends to $0$ as $z \to -\infty$.
* `squaredError_steps`: for $\eta > 0$, $a$, $b$ and a start $z_0 \le a$, gradient descent on the
  squared error reaches a score at least $b$ only after at least $(b - a)e^{-b}/(2\eta)$ steps.
* `crossEntropy_steps`: for $\eta > 0$, $b$ and every start $z_0$, gradient descent on the
  cross-entropy reaches a score at least $b$ within $\lceil (b - z_0)(1 + e^{b})/\eta \rceil$ steps,
  where $\lceil x \rceil$ is the least natural number at least $x$, $0$ for $x \le 0$.

**Reading.** A confident wrong answer barely moves under the squared error: at $\sigma(z) = 1/100$
its slope is less than $1/50$ of that of the cross-entropy. With $\eta = 1/10$, going from the score
$-10$ to $-9$ takes at least $40000$ steps of gradient descent on the squared error and at most $11$
on the cross-entropy (tests).

## References

* P. Golik, P. Doetsch and H. Ney, *Cross-Entropy vs. Squared Error Training: a Theoretical and
  Experimental Comparison*, Interspeech, 2013.
-/

@[expose] public section

namespace Cslib.MachineLearning.SquaredErrorSaturation

open Filter Topology Real Cslib.MachineLearning.LogisticRegression
open MathlibExt.Probability.Statistics.ErrorsInVariables.LogisticCalibration (sigmoid_le_exp)

-- One minus the logistic function is `1/(1 + e^z)`.
private lemma one_sub_sigmoid (z : ℝ) : 1 - sigmoid z = 1 / (1 + exp z) := by
  rw [← sigmoid_neg, sigmoid_def, neg_neg, inv_eq_one_div]

/-- **For a logistic output and the label $1$, the slope of the cross-entropy is $\sigma(z) - 1$,
the slope of the squared error $(1 - \sigma(z))^2$ is $2\sigma(z)(1 - \sigma(z))$ times it, and the
factor is at most $1/2$ and tends to $0$ as $z \to -\infty$.** For every real score $z$:

1. the cross-entropy $z \mapsto \log(1 + e^{z}) - z$ has the derivative $\sigma(z) - 1$ at $z$;
2. $z \mapsto (1 - \sigma(z))^2$ has the derivative
   $2\sigma(z)(1 - \sigma(z)) \cdot (\sigma(z) - 1)$ at $z$;
3. $2\sigma(z)(1 - \sigma(z)) \le 1/2$;
4. $2\sigma(z)(1 - \sigma(z)) \to 0$ as $z \to -\infty$.

Item 1 is the derivative of the log-loss of logistic regression, recalled for the label $1$.

Source: in substance, P. Golik, P. Doetsch and H. Ney, *Cross-Entropy vs. Squared Error Training: a
Theoretical and Experimental Comparison*, Interspeech, 2013. Derived here: items 2 to 4. -/
theorem hasDerivAt_squaredError (z : ℝ) :
    HasDerivAt (logLoss true) (sigmoid z - ind true) z ∧
      HasDerivAt (fun z => (1 - sigmoid z) ^ 2)
        (2 * sigmoid z * (1 - sigmoid z) * (sigmoid z - ind true)) z ∧
      2 * sigmoid z * (1 - sigmoid z) ≤ 1 / 2 ∧
      Tendsto (fun z => 2 * sigmoid z * (1 - sigmoid z)) atBot (𝓝 0) := by
  refine ⟨hasDerivAt_logLoss true z, ?_, ?_, ?_⟩
  · have h := ((hasDerivAt_sigmoid z).const_sub 1).pow 2
    convert h using 1
    simp only [ind, ↓reduceIte, Nat.cast_ofNat]
    ring
  · nlinarith [sq_nonneg (2 * sigmoid z - 1)]
  · have h := (tendsto_sigmoid_atBot.const_mul 2).mul (tendsto_sigmoid_atBot.const_sub 1)
    simpa using h

/-- **For $\eta > 0$ and a start $z_0 \le a$, gradient descent on the squared error of a logistic
output with the label $1$ reaches a score at least $b$ only after at least $(b - a)e^{-b}/(2\eta)$
steps.** Let $\eta > 0$, $a$ and $b$ be reals, $z_0 \le a$, and $z_k$ the scores of gradient descent
on $z \mapsto (1 - \sigma(z))^2$ with the step $\eta$ and the derivative of the first theorem:
$z_{k+1} = z_k - 2\eta\sigma(z_k)(1 - \sigma(z_k))(\sigma(z_k) - 1)$. If $z_k \ge b$, then
$k \ge (b - a)e^{-b}/(2\eta)$. For $b \le a$ the bound is at most $0$.

Source: derived here. -/
theorem squaredError_steps {η a b z₀ : ℝ} (hη : 0 < η) (hz₀ : z₀ ≤ a) (k : ℕ)
    (hk : b ≤ (fun z => z - η * (2 * sigmoid z * (1 - sigmoid z) * (sigmoid z - 1)))^[k] z₀) :
    (b - a) * exp (-b) / (2 * η) ≤ k := by
  set T := fun z => z - η * (2 * sigmoid z * (1 - sigmoid z) * (sigmoid z - 1)) with hT
  -- while the scores stay below `b`, each step adds at most `2η e^b`
  have hstep : ∀ z, z < b → T z ≤ z + 2 * η * exp b := by
    intro z hz
    have h0 := sigmoid_pos z
    have h1 := sigmoid_lt_one z
    have he : sigmoid z ≤ exp b := (sigmoid_le_exp z).trans (exp_le_exp.2 hz.le)
    have : 2 * sigmoid z * (1 - sigmoid z) * (1 - sigmoid z) ≤ 2 * sigmoid z := by
      have : (1 - sigmoid z) * (1 - sigmoid z) ≤ 1 := by nlinarith
      nlinarith
    simp only [hT]
    nlinarith
  have hrun : ∀ m, (∀ j < m, T^[j] z₀ < b) → T^[m] z₀ ≤ a + 2 * η * exp b * m := by
    intro m
    induction m with
    | zero => intro _; simpa using hz₀
    | succ m ih =>
      intro h
      rw [Function.iterate_succ_apply']
      have := hstep _ (h m (Nat.lt_succ_self m))
      have := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
      push_cast
      linarith
  -- the first step at which the score reaches `b`
  have hex : ∃ m, b ≤ T^[m] z₀ := ⟨k, hk⟩
  classical
  set m := Nat.find hex
  have hm : b ≤ T^[m] z₀ := Nat.find_spec hex
  have hmk : m ≤ k := Nat.find_min' hex hk
  have hbefore : ∀ j < m, T^[j] z₀ < b := fun j hj => by
    have := Nat.find_min hex hj
    push Not at this
    exact this
  have hle := hrun m hbefore
  have hpos : 0 < 2 * η * exp b := by positivity
  have hmb : (b - a) / (2 * η * exp b) ≤ m := by
    rw [div_le_iff₀ hpos]
    linarith
  have heq : (b - a) * exp (-b) / (2 * η) = (b - a) / (2 * η * exp b) := by
    rw [exp_neg]
    field_simp
  rw [heq]
  exact hmb.trans (by exact_mod_cast hmk)

/-- **For $\eta > 0$ and every start $z_0$, gradient descent on the cross-entropy of a logistic
output with the label $1$ reaches a score at least $b$ within
$\lceil (b - z_0)(1 + e^{b})/\eta \rceil$ steps.** Let $\eta > 0$, $b$ and $z_0$ be reals, and $z_k$
the scores of gradient descent on the log-loss of the label $1$ with the step $\eta$:
$z_{k+1} = z_k - \eta(\sigma(z_k) - 1)$. Then some $k \le \lceil (b - z_0)(1 + e^{b})/\eta \rceil$
has $z_k \ge b$, where $\lceil x \rceil$ is the least natural number at least $x$, $0$ for
$x \le 0$.

Source: derived here. -/
theorem crossEntropy_steps {η b : ℝ} (hη : 0 < η) (z₀ : ℝ) :
    ∃ k ≤ ⌈(b - z₀) * (1 + exp b) / η⌉₊,
      b ≤ (fun z => z - η * (sigmoid z - ind true))^[k] z₀ := by
  set T := fun z => z - η * (sigmoid z - ind true) with hT
  -- while the scores stay below `b`, each step adds at least `η/(1 + e^b)`
  have hstep : ∀ z, z < b → z + η / (1 + exp b) ≤ T z := by
    intro z hz
    have h1 : 1 / (1 + exp b) ≤ 1 - sigmoid z := by
      rw [one_sub_sigmoid]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [exp_le_exp.2 hz.le])
    simp only [hT, ind, ↓reduceIte]
    have : η / (1 + exp b) = η * (1 / (1 + exp b)) := by ring
    nlinarith
  have hrun : ∀ m, (∀ j < m, T^[j] z₀ < b) → z₀ + η / (1 + exp b) * m ≤ T^[m] z₀ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro h
      rw [Function.iterate_succ_apply']
      have := hstep _ (h m (Nat.lt_succ_self m))
      have := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
      push_cast
      linarith
  set K := ⌈(b - z₀) * (1 + exp b) / η⌉₊
  by_contra hno
  push Not at hno
  have hK := hrun K fun j hj => hno j hj.le
  have hKK := hno K le_rfl
  have hc : (b - z₀) * (1 + exp b) / η ≤ K := Nat.le_ceil _
  have hpos : 0 < η / (1 + exp b) := by positivity
  have : b - z₀ ≤ η / (1 + exp b) * K := by
    rw [div_le_iff₀ hη] at hc
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  linarith

end Cslib.MachineLearning.SquaredErrorSaturation
