/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Training on truncated samples

Answers are often sampled with a cutoff: at each step only an allowed set of tokens, for instance
the $k$ most likely ones or the smallest set of a given mass, can be drawn, with renormalized
probabilities. Yet the policy gradient is often computed with the log-probabilities of the full
policy. Of what is this the gradient?

The policies depend on a real parameter $t$, so every directional derivative of a policy with
several parameters is covered. The weights $p_t$ of the tokens are positive on the allowed tokens
and need not be normalized: for a policy they are its probabilities, and the truncated policy is the
policy conditioned on the allowed set. The allowed sets do not depend on the parameter; at the
parameters where the set of the $k$ most likely tokens changes, nothing is claimed.

* With one choice and a baseline $b$, the expectation $\mathbb{E}[(r - b)\, \partial \log p]$ on
  truncated samples, with the score $\partial \log p$ of the full policy, is the derivative of the
  truncated value $V$ plus $(V - b)$ times the derivative of $\log Z$, the logarithm of the kept
  mass. With $b = V$ it is exactly the derivative of the truncated value.
* For answers of $n$ tokens after a prompt, with nonempty allowed sets, the same holds with the
  error $\sum_k (V(y_k) - b(y_k)) \partial \log Z(y_k)$ in expectation, where $V(y)$ is the value of
  the prefix $y$; with the values of the prefixes as baseline the error vanishes exactly.
* A constant baseline, even the mean reward, can leave an error: in an example with two tokens the
  error is $1/4$.

So with one choice and a baseline smaller than the value, for instance $0$ with positive rewards,
the expected update contains, besides the derivative of the truncated value, a positive multiple of
the derivative of $\log Z$: a push towards the allowed set that does not come from the worth of the
answers. The whole update need not increase the kept mass. The other remedy is to differentiate the
logarithm of the truncated probability itself (not formalized).

## Main results

* `truncated_score`: one choice.
* `truncated_answers`: answers of several tokens.
* `truncated_constant_baseline`: the example with a constant baseline.

## Implementation notes

For one choice the value is `truncValue`. For answers, prefixes are lists of tokens; the kept mass
is `normalizer`, the truncated policy `truncPolicy`, and `expect n x F` is the expectation of a
function `F` of the `n` tokens drawn after the prefix `x`, defined by drawing one token and going
on. The value of a prefix is `prefixValue`, and `scoreSum r b s x w` is the sum over the steps of
`(r - b) s` along the tokens `w` drawn after `x`, with the reward `r` of the complete answer. The
error of the second result is written as such a sum with the reward `0`, the baseline `b - V` and
the score `∂ log Z`.

* For one choice, the derivative of a quotient: $E_b = (N' - b Z')/Z$ with
  $N = \sum_{y \in S} p_t(y) r(y)$.
* For answers, an induction on the number of tokens left: the derivative of the truncated
  probability is $q(s - z)$, with the score $s$ of the full policy and $z = \partial \log Z$, the
  truncated probabilities sum to one, and $\sum_v q(v) s(v) = z$; the expectation of the reward
  given the next prefix is its value.

## References

* A. Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi, *The Curious Case of Neural Text
  Degeneration*, International Conference on Learning Representations (ICLR) 2020 (not read;
  unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.TruncatedSampling

open Finset

/-! ### One choice -/

section One

variable {Y : Type*}

-- The value of the truncated policy: the mean reward of `p t / Z` on the allowed set `S`.
@[nolint docBlame]
noncomputable def truncValue (p : ℝ → Y → ℝ) (S : Finset Y) (r : Y → ℝ) (t : ℝ) : ℝ :=
  (∑ y ∈ S, p t y * r y) / ∑ y ∈ S, p t y

/-- **With one choice, the score of the full policy on truncated samples gives the gradient of the
truncated value plus (value − baseline) times the gradient of the logarithm of the kept mass.** Let
$S$ be a finite set of allowed answers and, for every real $t$, let $p_t(y)$ be real numbers, for
instance the probabilities $\pi_t(y)$ of a policy; they need not sum to one. Let them have the
derivatives $p'(y)$ at $t_0$ and be positive at $t_0$ on $S$; the set $S$ does not depend on $t$.
The truncated policy draws $y \in S$ with probability $p_t(y)/Z_t$, where
$Z_t = \sum_{y \in S} p_t(y)$ is the kept mass, and its value for rewards $r(y)$ is
$V(t) = \sum_{y \in S} p_t(y) r(y)/Z_t$ (if $S$ is empty there is no truncated policy, and all the
quantities here are $0$). The parameter is real, so the statement holds for every directional
derivative of a policy with several parameters. Let
$$E_b = \sum_{y \in S} \frac{p_{t_0}(y)}{Z_{t_0}} \bigl(r(y) - b\bigr) \frac{p'(y)}{p_{t_0}(y)}$$
be the expectation, under the truncated policy, of the reward minus a baseline $b$ times the score
of the full policy. Then:

1. for every real $b$, the derivative of $V$ at $t_0$ is $E_b - (V(t_0) - b) Z'/Z_{t_0}$, where
   $Z' = \sum_{y \in S} p'(y)$, so that $Z'/Z_{t_0}$ is the derivative of $\log Z$;
2. with the baseline $b = V(t_0)$, the derivative of $V$ at $t_0$ is $E_b$.

Source: derived here. Background: A. Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi, *The Curious
Case of Neural Text Degeneration*, International Conference on Learning Representations (ICLR) 2020
(not read; unverified). -/
theorem truncated_score (p : ℝ → Y → ℝ) (p' : Y → ℝ) (S : Finset Y) (r : Y → ℝ) {t₀ : ℝ}
    (hp : ∀ y ∈ S, HasDerivAt (fun t => p t y) (p' y) t₀) (hpos : ∀ y ∈ S, 0 < p t₀ y)
    (b : ℝ) :
    HasDerivAt (truncValue p S r)
        (∑ y ∈ S, p t₀ y / (∑ z ∈ S, p t₀ z) * (r y - b) * (p' y / p t₀ y) -
          (truncValue p S r t₀ - b) * ((∑ y ∈ S, p' y) / ∑ y ∈ S, p t₀ y)) t₀ ∧
      HasDerivAt (truncValue p S r)
        (∑ y ∈ S, p t₀ y / (∑ z ∈ S, p t₀ z) * (r y - truncValue p S r t₀) *
          (p' y / p t₀ y)) t₀ := by
  suffices h : ∀ b, HasDerivAt (truncValue p S r)
      (∑ y ∈ S, p t₀ y / (∑ z ∈ S, p t₀ z) * (r y - b) * (p' y / p t₀ y) -
        (truncValue p S r t₀ - b) * ((∑ y ∈ S, p' y) / ∑ y ∈ S, p t₀ y)) t₀ by
    refine ⟨h b, ?_⟩
    simpa using h (truncValue p S r t₀)
  intro b
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have : truncValue p ∅ r = fun _ => 0 := by
      funext t
      simp [truncValue]
    rw [this]
    simpa using hasDerivAt_const t₀ (0 : ℝ)
  have hZ : 0 < ∑ y ∈ S, p t₀ y := sum_pos hpos hS
  have hN : HasDerivAt (fun t => ∑ y ∈ S, p t y * r y) (∑ y ∈ S, p' y * r y) t₀ :=
    HasDerivAt.fun_sum fun y hy => (hp y hy).mul_const (r y)
  have hD : HasDerivAt (fun t => ∑ y ∈ S, p t y) (∑ y ∈ S, p' y) t₀ :=
    HasDerivAt.fun_sum fun y hy => hp y hy
  have hV := hN.fun_div hD hZ.ne'
  change HasDerivAt (fun t => (∑ y ∈ S, p t y * r y) / ∑ y ∈ S, p t y) _ t₀
  convert hV using 1
  -- the score expectation is `(N' - b Z') / Z`
  have hsum : ∑ y ∈ S, p t₀ y / (∑ z ∈ S, p t₀ z) * (r y - b) * (p' y / p t₀ y) =
      (∑ y ∈ S, p' y * r y - b * ∑ y ∈ S, p' y) / ∑ y ∈ S, p t₀ y := by
    rw [mul_sum, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun y hy => ?_
    have := (hpos y hy).ne'
    field_simp
  rw [hsum, truncValue]
  field_simp
  ring

end One

/-! ### Answers of several tokens -/

section Answers

variable {V : Type*}

-- The kept mass `Z_t(x)` of the allowed tokens `S x` after the prefix `x`.
@[nolint docBlame]
noncomputable def normalizer (p : ℝ → List V → V → ℝ) (S : List V → Finset V) (t : ℝ)
    (x : List V) : ℝ :=
  ∑ v ∈ S x, p t x v

-- The truncated policy: the token `v` after the prefix `x` with probability `p t x v / Z_t(x)`.
@[nolint docBlame]
noncomputable def truncPolicy (p : ℝ → List V → V → ℝ) (S : List V → Finset V) (t : ℝ)
    (x : List V) (v : V) : ℝ :=
  p t x v / normalizer p S t x

-- The expectation, under the truncated policy, of a function `F` of the `n` tokens drawn after
-- the prefix `x`: draw a token of `S x`, append it to the prefix, and go on.
@[nolint docBlame]
noncomputable def expect (p : ℝ → List V → V → ℝ) (S : List V → Finset V) (t : ℝ) :
    ℕ → List V → (List V → ℝ) → ℝ
  | 0, _, F => F []
  | n + 1, x, F => ∑ v ∈ S x, truncPolicy p S t x v * expect p S t n (x ++ [v]) fun w => F (v :: w)

-- The value of the prefix `x` with `n` tokens left: the mean reward of the complete answer.
@[nolint docBlame]
noncomputable def prefixValue (p : ℝ → List V → V → ℝ) (S : List V → Finset V) (r : List V → ℝ)
    (t : ℝ) (n : ℕ) (x : List V) : ℝ :=
  expect p S t n x fun w => r (x ++ w)

-- Along the tokens `w` drawn after the prefix `x`, the sum over the steps of the reward of the
-- complete answer minus the baseline of the prefix, times the score `s` of the drawn token.
@[nolint docBlame]
def scoreSum (r b : List V → ℝ) (s : List V → V → ℝ) : List V → List V → ℝ
  | _, [] => 0
  | x, v :: w => (r (x ++ v :: w) - b x) * s x v + scoreSum r b s (x ++ [v]) w

variable {p : ℝ → List V → V → ℝ} {S : List V → Finset V}

private theorem expect_add (t : ℝ) (n : ℕ) (x : List V) (F G : List V → ℝ) :
    expect p S t n x (fun w => F w + G w) = expect p S t n x F + expect p S t n x G := by
  induction n generalizing x F G with
  | zero => rfl
  | succ n ih =>
    simp only [expect]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [ih, mul_add]

private theorem expect_mul (t : ℝ) (n : ℕ) (x : List V) (c : ℝ) (F : List V → ℝ) :
    expect p S t n x (fun w => c * F w) = c * expect p S t n x F := by
  induction n generalizing x F with
  | zero => rfl
  | succ n ih =>
    simp only [expect]
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [ih]
    ring

private theorem expect_zero (t : ℝ) (n : ℕ) (x : List V) :
    expect p S t n x (fun _ => 0) = 0 := by
  simpa using expect_mul (p := p) (S := S) t n x 0 (fun _ => 0)

private theorem sum_truncPolicy {t₀ : ℝ} (hpos : ∀ x, ∀ v ∈ S x, 0 < p t₀ x v)
    (hS : ∀ x, (S x).Nonempty) (x : List V) : ∑ v ∈ S x, truncPolicy p S t₀ x v = 1 := by
  have hZ : 0 < normalizer p S t₀ x := sum_pos (hpos x) (hS x)
  simp only [truncPolicy]
  rw [← sum_div, div_eq_one_iff_eq hZ.ne']
  rfl

private theorem expect_const {t₀ : ℝ} (hpos : ∀ x, ∀ v ∈ S x, 0 < p t₀ x v)
    (hS : ∀ x, (S x).Nonempty) (n : ℕ) (x : List V) (c : ℝ) :
    expect p S t₀ n x (fun _ => c) = c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [expect]
    simp_rw [ih]
    rw [← sum_mul, sum_truncPolicy hpos hS, one_mul]

private theorem prefixValue_succ (r : List V → ℝ) (t : ℝ) (n : ℕ) (x : List V) :
    prefixValue p S r t (n + 1) x =
      ∑ v ∈ S x, truncPolicy p S t x v * prefixValue p S r t n (x ++ [v]) := by
  simp only [prefixValue, expect, List.append_assoc, List.singleton_append]

private theorem scoreSum_zero (s : List V → V → ℝ) (x w : List V) :
    scoreSum (fun _ => 0) (fun _ => 0) s x w = 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons v w ih => simp only [scoreSum, ih]; ring

end Answers

section Main

variable {V : Type*}

-- The derivative of the truncated policy: `q (s - z)`, with the score `s` of the full policy and
-- the derivative `z` of the logarithm of the kept mass.
private theorem hasDerivAt_truncPolicy {p : ℝ → List V → V → ℝ} {p' : List V → V → ℝ}
    {S : List V → Finset V} {t₀ : ℝ}
    (hp : ∀ x, ∀ v ∈ S x, HasDerivAt (fun t => p t x v) (p' x v) t₀)
    (hpos : ∀ x, ∀ v ∈ S x, 0 < p t₀ x v) (hS : ∀ x, (S x).Nonempty) (y : List V) {v : V}
    (hv : v ∈ S y) :
    HasDerivAt (fun t => truncPolicy p S t y v)
      (truncPolicy p S t₀ y v * (p' y v / p t₀ y v -
        (∑ u ∈ S y, p' y u) / normalizer p S t₀ y)) t₀ := by
  have hZ : 0 < normalizer p S t₀ y := sum_pos (hpos y) (hS y)
  have hD : HasDerivAt (fun t => normalizer p S t y) (∑ u ∈ S y, p' y u) t₀ :=
    HasDerivAt.fun_sum fun u hu => hp y u hu
  have h := (hp y v hv).fun_div hD hZ.ne'
  convert h using 1
  · exact funext fun t => rfl
  · have := (hpos y v hv).ne'
    rw [show truncPolicy p S t₀ y v = p t₀ y v / normalizer p S t₀ y from rfl]
    field_simp

-- The induction on the number of tokens left, for prefixes `y` with `y.length + m = N`.
private theorem truncated_answers_aux (p : ℝ → List V → V → ℝ) (p' : List V → V → ℝ)
    (S : List V → Finset V) (r : List V → ℝ) {t₀ : ℝ}
    (hp : ∀ x, ∀ v ∈ S x, HasDerivAt (fun t => p t x v) (p' x v) t₀)
    (hpos : ∀ x, ∀ v ∈ S x, 0 < p t₀ x v) (hS : ∀ x, (S x).Nonempty) (b : List V → ℝ) (N : ℕ) :
    ∀ m (y : List V), y.length + m = N →
      HasDerivAt (fun t => prefixValue p S r t m y)
        (expect p S t₀ m y (scoreSum r b (fun y v => p' y v / p t₀ y v) y) -
          expect p S t₀ m y (scoreSum (fun _ => 0)
            (fun y => b y - prefixValue p S r t₀ (N - y.length) y)
            (fun y _ => (∑ v ∈ S y, p' y v) / normalizer p S t₀ y) y)) t₀ := by
  set s : List V → V → ℝ := fun y v => p' y v / p t₀ y v with hs
  set z : List V → ℝ := fun y => (∑ v ∈ S y, p' y v) / normalizer p S t₀ y with hz
  set Vb : List V → ℝ := fun y => prefixValue p S r t₀ (N - y.length) y with hVb
  intro m
  induction m with
  | zero =>
    intro y _
    simp only [prefixValue, expect, scoreSum, List.append_nil, sub_self]
    exact hasDerivAt_const t₀ _
  | succ m ih =>
    intro y hy
    set A : V → ℝ := fun v => truncPolicy p S t₀ y v with hA
    set val : V → ℝ := fun v => prefixValue p S r t₀ m (y ++ [v]) with hval
    set L : V → ℝ := fun v => expect p S t₀ m (y ++ [v]) (scoreSum r b s (y ++ [v])) with hL
    set E : V → ℝ := fun v => expect p S t₀ m (y ++ [v])
      (scoreSum (fun _ => 0) (fun y => b y - Vb y) (fun y _ => z y) (y ++ [v])) with hE
    have hlen : ∀ v : V, (y ++ [v]).length + m = N := fun v => by simp; omega
    have hfun : (fun t => prefixValue p S r t (m + 1) y) =
        fun t => ∑ v ∈ S y, truncPolicy p S t y v * prefixValue p S r t m (y ++ [v]) :=
      funext fun t => prefixValue_succ r t m y
    have hder : HasDerivAt (fun t => prefixValue p S r t (m + 1) y)
        (∑ v ∈ S y, (A v * (s y v - z y) * val v + A v * (L v - E v))) t₀ := by
      rw [hfun]
      exact HasDerivAt.fun_sum fun v hv =>
        (hasDerivAt_truncPolicy hp hpos hS y hv).mul (ih (y ++ [v]) (hlen v))
    convert hder using 1
    -- the facts on the sums
    have hA1 : ∑ v ∈ S y, A v = 1 := sum_truncPolicy hpos hS y
    have hAs : ∑ v ∈ S y, A v * s y v = z y := by
      have hZ : 0 < normalizer p S t₀ y := sum_pos (hpos y) (hS y)
      simp only [hA, hs, hz, truncPolicy]
      rw [sum_div]
      refine sum_congr rfl fun v hv => ?_
      have := (hpos y v hv).ne'
      field_simp
    have hAval : ∑ v ∈ S y, A v * val v = Vb y := by
      simp only [hA, hval, hVb]
      rw [show N - y.length = m + 1 by omega, prefixValue_succ]
    have hLs : expect p S t₀ (m + 1) y (scoreSum r b s y) =
        ∑ v ∈ S y, A v * (s y v * val v - b y * s y v + L v) := by
      simp only [expect, scoreSum]
      refine sum_congr rfl fun v _ => ?_
      congr 1
      rw [expect_add]
      have h1 : (fun w => (r (y ++ v :: w) - b y) * s y v) =
          fun w => s y v * r (y ++ [v] ++ w) + (-(b y * s y v)) := by
        funext w
        simp only [List.append_assoc, List.singleton_append]
        ring
      rw [h1, expect_add, expect_mul, expect_const hpos hS]
      simp only [hval, prefixValue, hL]
      ring
    have hEs : expect p S t₀ (m + 1) y
        (scoreSum (fun _ => 0) (fun y => b y - Vb y) (fun y _ => z y) y) =
        ∑ v ∈ S y, A v * ((Vb y - b y) * z y + E v) := by
      simp only [expect, scoreSum]
      refine sum_congr rfl fun v _ => ?_
      congr 1
      rw [expect_add, expect_const hpos hS]
      simp only [hE]
      ring
    rw [hLs, hEs, ← sub_eq_zero, ← sum_sub_distrib, ← sum_sub_distrib]
    have hterm : ∀ v ∈ S y, A v * (s y v * val v - b y * s y v + L v) -
        A v * ((Vb y - b y) * z y + E v) - (A v * (s y v - z y) * val v + A v * (L v - E v)) =
        z y * (A v * val v) - b y * (A v * s y v) - (Vb y - b y) * z y * A v :=
      fun v _ => by ring
    rw [sum_congr rfl hterm, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      hAval, hAs, hA1]
    ring

/-- **For answers of several tokens, the value of each prefix as baseline makes the score of the
full policy exact on truncated samples.** Answers are lists of tokens. For every real $t$, every
prefix $y$ and every token $v$, let $p_t(y, v)$ be real numbers, for instance the next-token
probabilities of a policy; they need not sum to one. Let them have the derivatives $p'(y, v)$ at
$t_0$. After every prefix $y$ let $S(y)$ be a nonempty finite set of allowed tokens, which does not
depend on $t$, with $p_{t_0}(y, v) > 0$ for $v \in S(y)$. The truncated policy draws after the
prefix $y$ a token $v \in S(y)$ with probability $p_t(y, v)/Z_t(y)$, where
$Z_t(y) = \sum_{v \in S(y)} p_t(y, v)$ is the kept mass. Fix a prompt $x$ and a number $n$ of
tokens to draw after it; let $r$ be the reward of the complete answer, $V(y)$ the mean reward of
the complete answer under the truncated policy at $t_0$ after a prefix $y$ of it, when the
$n + |x| - |y|$ tokens left are drawn, and $J(t)$ the mean reward under the truncated policy at $t$
after $x$. For a baseline $b$ on the prefixes, let $G_b$ be the expectation, under the truncated
policy at $t_0$, of $\sum_k (r - b(y_k)) \, p'(y_k, v_k)/p_{t_0}(y_k, v_k)$, where $v_k$ is the
$k$-th token drawn and $y_k$ the prefix before it, and let $D_b$ be the expectation of
$\sum_k (V(y_k) - b(y_k)) \, Z'(y_k)/Z_{t_0}(y_k)$, with $Z'(y) = \sum_{v \in S(y)} p'(y, v)$.
Then:

1. for every baseline $b$, the derivative of $J$ at $t_0$ is $G_b - D_b$;
2. with the values of the prefixes as baseline, $b = V$, the derivative of $J$ at $t_0$ is $G_V$.

Source: derived here. Background: A. Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi, *The Curious
Case of Neural Text Degeneration*, International Conference on Learning Representations (ICLR) 2020
(not read; unverified). -/
theorem truncated_answers (p : ℝ → List V → V → ℝ) (p' : List V → V → ℝ)
    (S : List V → Finset V) (r : List V → ℝ) {t₀ : ℝ}
    (hp : ∀ x, ∀ v ∈ S x, HasDerivAt (fun t => p t x v) (p' x v) t₀)
    (hpos : ∀ x, ∀ v ∈ S x, 0 < p t₀ x v) (hS : ∀ x, (S x).Nonempty) (n : ℕ) (x : List V) :
    (∀ b : List V → ℝ, HasDerivAt (fun t => prefixValue p S r t n x)
      (expect p S t₀ n x (scoreSum r b (fun y v => p' y v / p t₀ y v) x) -
        expect p S t₀ n x (scoreSum (fun _ => 0)
          (fun y => b y - prefixValue p S r t₀ (n + x.length - y.length) y)
          (fun y _ => (∑ v ∈ S y, p' y v) / normalizer p S t₀ y) x)) t₀) ∧
    HasDerivAt (fun t => prefixValue p S r t n x)
      (expect p S t₀ n x (scoreSum r (fun y => prefixValue p S r t₀ (n + x.length - y.length) y)
        (fun y v => p' y v / p t₀ y v) x)) t₀ := by
  have h := fun b => truncated_answers_aux p p' S r hp hpos hS b (n + x.length) n x
    (Nat.add_comm _ _)
  refine ⟨h, ?_⟩
  have h2 := h fun y => prefixValue p S r t₀ (n + x.length - y.length) y
  beta_reduce at h2
  have h0 : expect p S t₀ n x (scoreSum (fun _ => 0)
      (fun y => prefixValue p S r t₀ (n + x.length - y.length) y -
        prefixValue p S r t₀ (n + x.length - y.length) y)
      (fun y _ => (∑ v ∈ S y, p' y v) / normalizer p S t₀ y) x) = 0 := by
    simp only [sub_self]
    rw [funext (scoreSum_zero _ x)]
    exact expect_zero t₀ n x
  rw [h0, sub_zero] at h2
  exact h2

end Main

/-! ### A constant baseline -/

-- The policy of the example: after the prefix `[false]`, the token `false` has the weight `e^t / 2`
-- and the token `true` the weight `1 - e^t / 2`, which are probabilities for `t ≤ log 2`; after any
-- other prefix, each token has probability `1/2`.
@[nolint docBlame]
noncomputable def exampleP (t : ℝ) (x : List Bool) (v : Bool) : ℝ :=
  if x = [false] then (if v then 1 - Real.exp t / 2 else Real.exp t / 2) else 1 / 2

-- The derivatives at `t = 0` of the probabilities of the example.
@[nolint docBlame]
noncomputable def exampleP' (x : List Bool) (v : Bool) : ℝ :=
  if x = [false] then (if v then -1 / 2 else 1 / 2) else 0

-- The allowed tokens of the example: only `false` after the prefix `[false]`, both otherwise.
@[nolint docBlame]
def exampleS (x : List Bool) : Finset Bool :=
  if x = [false] then {false} else univ

-- The reward of the example: `1` for an answer that starts with `false`, `0` otherwise.
@[nolint docBlame]
noncomputable def exampleR (w : List Bool) : ℝ :=
  if w.head? = some false then 1 else 0

/-- **A constant baseline can leave an error: an example with two tokens.** Answers have two
tokens, each false or true. The first token is false or true with probability $1/2$ each, and both
are allowed. After false, the token false has the weight $e^t/2$ and true the weight $1 - e^t/2$,
which are probabilities for $t \le \log 2$, and only false is allowed. After true, each token has
probability $1/2$ and both are allowed. The reward is $1$ for an answer that starts with false and
$0$ otherwise. Then:

1. the weights of the allowed tokens have, at $t = 0$, the derivatives $1/2$ for false after
   false and $0$ otherwise;
2. the mean reward of the truncated policy is $1/2$ for every $t$;
3. with the constant baseline $1/2$, the mean reward, the expectation at $t = 0$ of the sum over the
   two tokens of the reward minus the baseline times the score of the full policy is $1/4$;
4. with the values of the prefixes as baseline, this expectation is $0$.

Source: derived here. Background: A. Holtzman, J. Buys, L. Du, M. Forbes and Y. Choi, *The Curious
Case of Neural Text Degeneration*, International Conference on Learning Representations (ICLR) 2020
(not read; unverified). -/
theorem truncated_constant_baseline :
    (∀ x, ∀ v ∈ exampleS x, HasDerivAt (fun t => exampleP t x v) (exampleP' x v) 0) ∧
    (∀ t, prefixValue exampleP exampleS exampleR t 2 [] = 1 / 2) ∧
    expect exampleP exampleS 0 2 [] (scoreSum exampleR (fun _ => 1 / 2)
      (fun y v => exampleP' y v / exampleP 0 y v) []) = 1 / 4 ∧
    expect exampleP exampleS 0 2 [] (scoreSum exampleR
      (fun y => prefixValue exampleP exampleS exampleR 0 (2 - y.length) y)
      (fun y v => exampleP' y v / exampleP 0 y v) []) = 0 := by
  refine ⟨fun x v hv => ?_, fun t => ?_, ?_, ?_⟩
  · by_cases hx : x = [false]
    · subst hx
      simp only [exampleS, ite_true, mem_singleton] at hv
      subst hv
      simp only [exampleP, exampleP', ite_true, Bool.false_eq_true, ite_false]
      have := (Real.hasDerivAt_exp 0).div_const 2
      simpa using this
    · simp only [exampleP, exampleP', hx, ite_false]
      exact hasDerivAt_const 0 _
  · simp [prefixValue, expect, truncPolicy, normalizer, exampleP, exampleS, exampleR]
  · simp [expect, scoreSum, truncPolicy, normalizer, exampleP, exampleP', exampleS, exampleR]
    norm_num
  · simp [expect, scoreSum, prefixValue, truncPolicy, normalizer, exampleP, exampleP', exampleS,
      exampleR]

end Cslib.MachineLearning.VerifiableRewards.TruncatedSampling
