/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import CSLibExt.MachineLearning.Regression.Expectile

/-!
# The values learned by implicit Q-learning: expectiles of the action values of the data

Implicit Q-learning replaces the maximum over actions in the Bellman backup by an upper expectile
of the action values under the actions of the data. For a given stochastic model with finitely many
states and actions, a law $\mu(\cdot \mid s)$ of the actions of the data at each state, a level
$0 < \tau < 1$ and a discount $0 \le \gamma < 1$: how far below the best action seen in the data is
the fixed point of this backup, and how does the shortfall add up along a chain of decisions?

For a law $\mu$ on finitely many actions and action values $q$, write $e_\tau$ for the
$\tau$-expectile of the law of $q(a)$ with $a$ drawn from $\mu$, the root $e$ of
$\tau \sum_a \mu(a) (q(a) - e)^+ = (1 - \tau) \sum_a \mu(a) (e - q(a))^+$.

* `dataExpectile`, `supportMax`: for a law $\mu$ on finitely many actions and action values $q$, the
  $\tau$-expectile $e_\tau$, and the largest value on the support of the data,
  $\max_{\mu(a) > 0} q(a)$.
* `expectileBellman`, `supportBellman`: for a Markov decision process with finitely many states and
  actions, a discount $\gamma$, laws $\mu(\cdot \mid s)$ of the actions of the data and a level
  $\tau$, the in-sample expectile Bellman operator
  $(T_\tau Q)(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, e_\tau(Q(s', \cdot))$, the
  expectile taken under $\mu(\cdot \mid s')$, and the in-sample optimality operator $T_*$, with
  the largest value on the support of the data in place of the expectile.
* `dataExpectile_spec`: for a law $\mu$ on finitely many actions, action values $q$ and
  $0 < \tau < 1$: $e_\tau$ is the unique root of the balance equation; it lies between any lower
  and upper bounds of $q$ on the support of $\mu$; it does not decrease when $q$ increases on the
  support; it moves by $c$ when every value moves by $c$; $e_{1/2}$ is the mean
  $\sum_a \mu(a) q(a)$; and $e_\tau$ does not decrease with $\tau < 1$.
* `dataExpectile_gap`: for a law $\mu$ on finitely many actions, $0 < \tau < 1$ and bounds
  $m \le q(a) \le M$ for every action $a$ of the support, with $p$ the mass under $\mu$ of the
  actions with $q(a) = M$ and $D = \tau p + (1 - \tau)(1 - p)$: $D > 0$,
  $M - e_\tau \le (1 - \tau)(1 - p)(M - m)/D$, and if every value on the support is $m$ or $M$,
  then $e_\tau = m + (M - m)\tau p / D$ and the bound is an equality.
* `tendsto_dataExpectile`: for a law $\mu$ on finitely many actions and action values $q$,
  $e_\tau \to M$ as $\tau \to 1^-$ when $M$ bounds $q$ on the support of $\mu$ and is attained
  there, and $e_\tau \to m$ as $\tau \to 0^+$ when $m$ is a lower bound attained there.
* `expectileBellman_spec`: for a stochastic Markov decision process with finitely many states and
  actions, $0 \le \gamma < 1$ and laws $\mu(\cdot \mid s)$ of the actions of the data: for
  $0 < \tau < 1$, $T_\tau$ is a $\gamma$-contraction in the largest absolute difference and has
  exactly one fixed point $Q_\tau$; so is $T_*$, whose fixed point $Q_*$ is the in-data optimum;
  $Q_\tau \le Q_{\tau'}$ for $0 < \tau \le \tau' < 1$; $Q_\tau \le Q_*$; if the gap
  $\max_{\mu(a \mid s) > 0} Q_*(s, a) - e_\tau(Q_*(s, \cdot))$ is at most $g$ at every state, then
  $Q_* - Q_\tau \le \gamma g / (1 - \gamma)$; and $Q_\tau \to Q_*$ as $\tau \to 1^-$.
* `goalChain`, `goalChain_values`: for a chain of $H$ decisions in which the good
  action moves on and the other one ends the episode with reward $0$, with reward $1$ after the
  last decision, data that take the good action with probability $0 < p \le 1$, $0 < \tau < 1$
  and $0 \le \gamma < 1$: the expectile value at the start is $(\gamma f)^H$ with
  $f = \tau p / (\tau p + (1 - \tau)(1 - p))$, and the in-data optimum at the start is
  $\gamma^H$.

**Reading.** For a law of the actions of the data on finitely many actions and
$0 < \tau < 1$, the expectile of the action values falls short of the largest value on the
support of the data by at most
$(1 - \tau)(1 - p)(M - m)/(\tau p + (1 - \tau)(1 - p))$, with equality when every supported
value is either $m$ or $M$. For a stochastic model with finitely many states and actions, a law of
the actions of the data at each state and $0 \le \gamma < 1$, the fixed point of the in-sample
expectile Bellman operator does not decrease with $\tau$ and tends to the in-data optimum as
$\tau \to 1$; if every state gap at the in-data optimum is at most $g$, then
$Q_* - Q_\tau \le \gamma g/(1 - \gamma)$. With two actions, if the better action has probability
$1/10$, the $0.9$-expectile is the midpoint of their values; along a chain of ten such decisions
with $0 < \gamma < 1$, the value at the start is $1/1024$ of the in-data optimum.

## References

* I. Kostrikov, A. Nair and S. Levine, *Offline reinforcement learning with implicit Q-learning*,
  International Conference on Learning Representations (ICLR), 2022.
* W. K. Newey and J. L. Powell, *Asymmetric least squares estimation and testing*, Econometrica,
  1987.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open Cslib.MachineLearning.Expectile

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A]

/-- **Expectile of the action value under the data.** Let $\mu$ give the probabilities $\mu(a)$ of
finitely many actions, let $q$ give their values, and let $\tau$ be a level. It is the
$\tau$-expectile of the law $\sum_a \mu(a) \delta_{q(a)}$ of $q(a)$ for an action $a$ drawn from
$\mu$, which is a probability measure on $\mathbb{R}$ when $\mu \ge 0$ and $\sum_a \mu(a) = 1$; a
negative weight counts as $0$.

Source: the value of a state in I. Kostrikov, A. Nair and S. Levine, *Offline reinforcement learning
with implicit Q-learning*, International Conference on Learning Representations (ICLR), 2022, an
expectile of the action values under the actions of the data. -/
noncomputable def dataExpectile (μ q : A → ℝ) (τ : ℝ) : ℝ :=
  expectile (∑ a, ENNReal.ofReal (μ a) • Measure.dirac (q a)) τ

/-- **Supremum of the values on the support of the data.** Let $\mu$ give the probabilities of
finitely many actions and let $q$ give their values. The value is the supremum
$\sup_{\mu(a) > 0} q(a)$; when some action has $\mu(a) > 0$ it is the largest value of
an action of positive probability, and otherwise it is $0$.

Source: the maximum over the actions of the data in the in-sample backup of I. Kostrikov, A. Nair
and S. Levine, *Offline reinforcement learning with implicit Q-learning*, International Conference
on Learning Representations (ICLR), 2022. -/
noncomputable def supportMax (μ q : A → ℝ) : ℝ :=
  ⨆ a : {a // 0 < μ a}, q a


-- The law of the action value for an action drawn from the data.
private noncomputable def valueLaw (μ q : A → ℝ) : Measure ℝ :=
  ∑ a, ENNReal.ofReal (μ a) • Measure.dirac (q a)

-- The value law of a law on the actions is a probability measure.
private lemma isProbabilityMeasure_valueLaw {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a)
    (hμ1 : ∑ a, μ a = 1) (q : A → ℝ) : IsProbabilityMeasure (valueLaw μ q) := by
  constructor
  simp only [valueLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hμ0 a, hμ1, ENNReal.ofReal_one]

-- Integrals against the value law are finite sums.
private lemma integral_valueLaw {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (q : A → ℝ) (f : ℝ → ℝ) :
    ∫ θ, f θ ∂(valueLaw μ q) = ∑ a, μ a * f (q a) := by
  rw [valueLaw, integral_finsetSum_measure fun a _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hμ0 a), smul_eq_mul]

-- The identity is integrable against the value law.
private lemma integrable_valueLaw {μ : A → ℝ} (q : A → ℝ) : Integrable id (valueLaw μ q) :=
  integrable_finsetSum_measure.2 fun a _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

-- The balance of the expectile equation for a finite law.
private noncomputable def balance (μ q : A → ℝ) (τ e : ℝ) : ℝ :=
  τ * ∑ a, μ a * max (q a - e) 0 - (1 - τ) * ∑ a, μ a * max (e - q a) 0

-- One term of the balance decreases at least at the rate `min τ (1 - τ)`.
private lemma term_sub_ge {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) {e e' : ℝ} (h : e ≤ e') (x : ℝ) :
    min τ (1 - τ) * (e' - e) ≤
      τ * (max (x - e) 0 - max (x - e') 0) + (1 - τ) * (max (e' - x) 0 - max (e - x) 0) := by
  have hm1 : min τ (1 - τ) ≤ τ := min_le_left _ _
  have hm2 : min τ (1 - τ) ≤ 1 - τ := min_le_right _ _
  rcases le_total x e with hx | hx
  · rw [max_eq_right (by linarith : x - e ≤ 0), max_eq_right (by linarith : x - e' ≤ 0),
      max_eq_left (by linarith : 0 ≤ e' - x), max_eq_left (by linarith : 0 ≤ e - x)]
    nlinarith
  · rcases le_total x e' with hx' | hx'
    · rw [max_eq_left (by linarith : 0 ≤ x - e), max_eq_right (by linarith : x - e' ≤ 0),
        max_eq_left (by linarith : 0 ≤ e' - x), max_eq_right (by linarith : e - x ≤ 0)]
      nlinarith
    · rw [max_eq_left (by linarith : 0 ≤ x - e), max_eq_left (by linarith : 0 ≤ x - e'),
        max_eq_right (by linarith : e' - x ≤ 0), max_eq_right (by linarith : e - x ≤ 0)]
      nlinarith

-- The balance decreases at least at the rate `min τ (1 - τ)`.
private lemma balance_sub_ge {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1)
    (q : A → ℝ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) {e e' : ℝ} (h : e ≤ e') :
    min τ (1 - τ) * (e' - e) ≤ balance μ q τ e - balance μ q τ e' := by
  have hsum : balance μ q τ e - balance μ q τ e' = ∑ a, μ a *
      (τ * (max (q a - e) 0 - max (q a - e') 0) +
        (1 - τ) * (max (e' - q a) 0 - max (e - q a) 0)) := by
    simp only [balance, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hsum]
  calc min τ (1 - τ) * (e' - e) = ∑ a, μ a * (min τ (1 - τ) * (e' - e)) := by
        rw [← Finset.sum_mul, hμ1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (term_sub_ge h0 h1 h (q a)) (hμ0 a)

-- The expectile of the value law is the unique root of the balance.
private lemma balance_expectile {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1)
    (q : A → ℝ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    balance μ q τ (dataExpectile μ q τ) = 0 ∧
      ∀ e, balance μ q τ e = 0 → e = dataExpectile μ q τ := by
  change balance μ q τ (expectile (valueLaw μ q) τ) = 0 ∧
    ∀ e, balance μ q τ e = 0 → e = expectile (valueLaw μ q) τ
  have := isProbabilityMeasure_valueLaw hμ0 hμ1 q
  obtain ⟨⟨hb, hu⟩, -⟩ := expectile_spec (valueLaw μ q) (integrable_valueLaw q) h0 h1
  simp only [integral_valueLaw hμ0] at hb hu
  exact ⟨by rw [balance, hb, sub_self], fun e he => hu e (by rw [balance] at he; linarith)⟩

-- A root of a balance lies above every point where the balance is nonnegative.
private lemma le_of_balance_nonneg {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1)
    (q : A → ℝ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) {e x : ℝ} (he : balance μ q τ e = 0)
    (hx : 0 ≤ balance μ q τ x) : x ≤ e := by
  by_contra hlt
  push Not at hlt
  have := balance_sub_ge hμ0 hμ1 q h0 h1 hlt.le
  have hc : 0 < min τ (1 - τ) := lt_min h0 (by linarith)
  nlinarith

-- A root of a balance lies below every point where the balance is nonpositive.
private lemma ge_of_balance_nonpos {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1)
    (q : A → ℝ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) {e x : ℝ} (he : balance μ q τ e = 0)
    (hx : balance μ q τ x ≤ 0) : e ≤ x := by
  by_contra hlt
  push Not at hlt
  have := balance_sub_ge hμ0 hμ1 q h0 h1 hlt.le
  have hc : 0 < min τ (1 - τ) := lt_min h0 (by linarith)
  nlinarith

/-- **In-sample expectile Bellman operator.** Let $M$ be a Markov decision process with finitely
many states and actions, rewards $r(s, a)$ and transition probabilities $P(s' \mid s, a)$, let
$\gamma$ be a discount, $\mu(\cdot \mid s)$ the laws of the actions of the data and $\tau$ a level.
The operator sends action values $Q$ to
$(T_\tau Q)(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, e_\tau(s')$, where $e_\tau(s')$
is the $\tau$-expectile of the law of $Q(s', a')$ with $a'$ drawn from $\mu(\cdot \mid s')$.

Source: in substance the operator of I. Kostrikov, A. Nair and S. Levine, *Offline reinforcement
learning with implicit Q-learning*, International Conference on Learning Representations (ICLR),
2022, written here for a given model with the expectile of the law of the action value. -/
noncomputable def expectileBellman (M : MDP S A ℝ) (γ : ℝ) (μ : S → A → ℝ) (τ : ℝ)
    (Q : S → A → ℝ) : S → A → ℝ :=
  fun s a => qValue M γ (fun s' => dataExpectile (μ s') (Q s') τ) s a

/-- **In-sample optimality operator.** Let $M$ be a Markov decision process with finitely many
states and actions, rewards $r(s, a)$ and transition probabilities $P(s' \mid s, a)$, let $\gamma$
be a discount and $\mu(\cdot \mid s)$ the laws of the actions of the data. The operator sends
action values $Q$ to $(T_* Q)(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) \max Q(s', \cdot)$,
where the maximum runs over the actions $a'$ with $\mu(a' \mid s') > 0$.

Source: the in-sample maximum of I. Kostrikov, A. Nair and S. Levine, *Offline reinforcement
learning with implicit Q-learning*, International Conference on Learning Representations (ICLR),
2022, written here for a given model. -/
noncomputable def supportBellman (M : MDP S A ℝ) (γ : ℝ) (μ : S → A → ℝ)
    (Q : S → A → ℝ) : S → A → ℝ :=
  fun s a => qValue M γ (fun s' => supportMax (μ s') (Q s')) s a

/-- **Properties of the expectile of the action value.** Let $\mu \ge 0$ with
$\sum_a \mu(a) = 1$ be a law on finitely many actions, $q$ the action values, $0 < \tau < 1$, and
$e_\tau$ the $\tau$-expectile of the law of $q(a)$ with $a$ drawn from $\mu$. Then:
1. $e_\tau$ is a root of $\tau \sum_a \mu(a) (q(a) - e)^+ = (1 - \tau) \sum_a \mu(a) (e - q(a))^+$,
   and the only one;
2. for all reals $m, M$ with $m \le q(a) \le M$ whenever $\mu(a) > 0$, $m \le e_\tau \le M$;
3. if $q(a) \le q'(a)$ whenever $\mu(a) > 0$, the expectile of $q$ is at most that of $q'$;
4. adding a real $c$ to every value adds $c$ to the expectile;
5. $e_{1/2} = \sum_a \mu(a) q(a)$;
6. $e_\tau \le e_{\tau'}$ for $\tau \le \tau' < 1$.

Source: items 5 and 6 are properties of the expectiles of every probability measure on the reals
with a finite mean, for which W. K. Newey and J. L. Powell, *Asymmetric least squares estimation and
testing*, Econometrica, 1987, is the reference. Derived here: items 1 to 4 for a law on finitely
many actions, with their proofs. -/
theorem dataExpectile_spec {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1) (q : A → ℝ)
    {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    (τ * ∑ a, μ a * max (q a - dataExpectile μ q τ) 0 =
        (1 - τ) * ∑ a, μ a * max (dataExpectile μ q τ - q a) 0 ∧
      ∀ e, τ * ∑ a, μ a * max (q a - e) 0 = (1 - τ) * ∑ a, μ a * max (e - q a) 0 →
        e = dataExpectile μ q τ) ∧
    (∀ m M, (∀ a, 0 < μ a → m ≤ q a ∧ q a ≤ M) →
      m ≤ dataExpectile μ q τ ∧ dataExpectile μ q τ ≤ M) ∧
    (∀ q' : A → ℝ, (∀ a, 0 < μ a → q a ≤ q' a) →
      dataExpectile μ q τ ≤ dataExpectile μ q' τ) ∧
    (∀ c, dataExpectile μ (fun a => q a + c) τ = dataExpectile μ q τ + c) ∧
    dataExpectile μ q (1 / 2) = ∑ a, μ a * q a ∧
    (∀ τ', τ ≤ τ' → τ' < 1 → dataExpectile μ q τ ≤ dataExpectile μ q τ') := by
  have hb := balance_expectile hμ0 hμ1 q h0 h1
  set e := dataExpectile μ q τ with he
  refine ⟨⟨by have := hb.1; rw [balance] at this; linarith,
    fun e' h' => hb.2 e' (by rw [balance]; linarith)⟩, fun m M hq => ⟨?_, ?_⟩, fun q' hq' => ?_,
    fun c => ?_, ?_, fun τ' hτ' hτ'1 => ?_⟩
  · refine le_of_balance_nonneg hμ0 hμ1 q h0 h1 hb.1 ?_
    have hz : ∑ a, μ a * max (m - q a) 0 = 0 := Finset.sum_eq_zero fun a _ => by
      rcases (hμ0 a).lt_or_eq with ha | ha
      · rw [max_eq_right (by linarith [(hq a ha).1]), mul_zero]
      · rw [← ha, zero_mul]
    rw [balance, hz, mul_zero, sub_zero]
    exact mul_nonneg h0.le (Finset.sum_nonneg fun a _ => mul_nonneg (hμ0 a) (le_max_right _ _))
  · refine ge_of_balance_nonpos hμ0 hμ1 q h0 h1 hb.1 ?_
    have hz : ∑ a, μ a * max (q a - M) 0 = 0 := Finset.sum_eq_zero fun a _ => by
      rcases (hμ0 a).lt_or_eq with ha | ha
      · rw [max_eq_right (by linarith [(hq a ha).2]), mul_zero]
      · rw [← ha, zero_mul]
    rw [balance, hz, mul_zero, zero_sub, neg_nonpos]
    exact mul_nonneg (by linarith) (Finset.sum_nonneg fun a _ => mul_nonneg (hμ0 a)
      (le_max_right _ _))
  · have hb' := balance_expectile hμ0 hμ1 q' h0 h1
    refine le_of_balance_nonneg hμ0 hμ1 q' h0 h1 hb'.1 ?_
    have hle : balance μ q τ e ≤ balance μ q' τ e := by
      unfold balance
      have h1' : ∑ a, μ a * max (q a - e) 0 ≤ ∑ a, μ a * max (q' a - e) 0 :=
        Finset.sum_le_sum fun a _ => by
          rcases (hμ0 a).lt_or_eq with ha | ha
          · exact mul_le_mul_of_nonneg_left (max_le_max (by linarith [hq' a ha]) le_rfl)
              (hμ0 a)
          · rw [← ha, zero_mul, zero_mul]
      have h2' : ∑ a, μ a * max (e - q' a) 0 ≤ ∑ a, μ a * max (e - q a) 0 :=
        Finset.sum_le_sum fun a _ => by
          rcases (hμ0 a).lt_or_eq with ha | ha
          · exact mul_le_mul_of_nonneg_left (max_le_max (by linarith [hq' a ha]) le_rfl)
              (hμ0 a)
          · rw [← ha, zero_mul, zero_mul]
      nlinarith
    linarith [hb.1]
  · refine ((balance_expectile hμ0 hμ1 _ h0 h1).2 (e + c) ?_).symm
    have := hb.1
    simp only [balance] at this ⊢
    simp only [show ∀ a, q a + c - (e + c) = q a - e from fun a => by ring,
      show ∀ a, e + c - (q a + c) = e - q a from fun a => by ring]
    exact this
  · have := isProbabilityMeasure_valueLaw hμ0 hμ1 q
    have h := (expectile_spec (valueLaw μ q) (integrable_valueLaw q) h0 h1).2.2.2.1
    rw [show dataExpectile μ q (1 / 2) = expectile (valueLaw μ q) (1 / 2) from rfl, h]
    exact integral_valueLaw hμ0 q fun θ => θ
  · have := isProbabilityMeasure_valueLaw hμ0 hμ1 q
    exact (expectile_spec (valueLaw μ q) (integrable_valueLaw q) h0 h1).2.2.2.2.1 τ' hτ' hτ'1

/-- **Gap between the expectile and the largest value.** Let $\mu \ge 0$ with
$\sum_a \mu(a) = 1$ be a law on finitely many actions, $q$ the action values, $0 < \tau < 1$, and
$m, M$ reals with $m \le q(a) \le M$ whenever $\mu(a) > 0$. Let $p = \sum_{q(a) = M} \mu(a)$ and
$D = \tau p + (1 - \tau)(1 - p)$. Then:
1. $D > 0$;
2. $M - e_\tau \le (1 - \tau)(1 - p)(M - m) / D$;
3. if $q(a) = m$ or $q(a) = M$ whenever $\mu(a) > 0$, then $e_\tau = m + (M - m) \tau p / D$ and
   $M - e_\tau = (1 - \tau)(1 - p)(M - m) / D$.

Source: derived here. -/
theorem dataExpectile_gap {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1)
    {q : A → ℝ} {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) {m M : ℝ}
    (hq : ∀ a, 0 < μ a → m ≤ q a ∧ q a ≤ M) :
    0 < τ * (∑ a, if q a = M then μ a else 0) +
      (1 - τ) * (1 - ∑ a, if q a = M then μ a else 0) ∧
    M - dataExpectile μ q τ ≤ (1 - τ) * (1 - ∑ a, if q a = M then μ a else 0) * (M - m) /
      (τ * (∑ a, if q a = M then μ a else 0) + (1 - τ) * (1 - ∑ a, if q a = M then μ a else 0)) ∧
    ((∀ a, 0 < μ a → q a = m ∨ q a = M) →
      dataExpectile μ q τ = m + (M - m) * (τ * ∑ a, if q a = M then μ a else 0) /
        (τ * (∑ a, if q a = M then μ a else 0) +
          (1 - τ) * (1 - ∑ a, if q a = M then μ a else 0)) ∧
      M - dataExpectile μ q τ = (1 - τ) * (1 - ∑ a, if q a = M then μ a else 0) *
        (M - m) / (τ * (∑ a, if q a = M then μ a else 0) +
          (1 - τ) * (1 - ∑ a, if q a = M then μ a else 0))) := by
  set p := ∑ a, if q a = M then μ a else 0 with hp
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hμ0 a]
  have hcompl : ∑ a, (if q a = M then 0 else μ a) = 1 - p := by
    rw [← hμ1, hp, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  have hp1 : p ≤ 1 := by
    have : 0 ≤ ∑ a, (if q a = M then 0 else μ a) :=
      Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hμ0 a]
    linarith
  have hD : 0 < τ * p + (1 - τ) * (1 - p) := by
    rcases le_total (1 / 2) τ with ht | ht
    · nlinarith
    · nlinarith
  obtain ⟨⟨hbal, -⟩, hbd, -⟩ := dataExpectile_spec hμ0 hμ1 q h0 h1
  set e := dataExpectile μ q τ with he
  obtain ⟨hme, heM⟩ := hbd m M hq
  -- the two sides of the balance compared with the two values
  have hL : p * (M - e) ≤ ∑ a, μ a * max (q a - e) 0 := by
    rw [hp, Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => by
      split_ifs with h
      · rw [h, max_eq_left (by linarith)]
      · rw [zero_mul]; exact mul_nonneg (hμ0 a) (le_max_right _ _)
  have hR : ∑ a, μ a * max (e - q a) 0 ≤ (1 - p) * (e - m) := by
    rw [← hcompl, Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => by
      rcases (hμ0 a).lt_or_eq with ha | ha
      · split_ifs with h
        · rw [h, max_eq_right (by linarith), mul_zero, zero_mul]
        · exact mul_le_mul_of_nonneg_left (max_le (by linarith [(hq a ha).1]) (by linarith))
            (hμ0 a)
      · rw [← ha]; split_ifs <;> simp
  refine ⟨hD, ?_, fun h2 => ?_⟩
  · rw [le_div_iff₀ hD]
    nlinarith
  · have hL' : ∑ a, μ a * max (q a - e) 0 = p * (M - e) := by
      rw [hp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases (hμ0 a).lt_or_eq with ha | ha
      · split_ifs with h
        · rw [h, max_eq_left (by linarith)]
        · rw [(h2 a ha).resolve_right h, max_eq_right (by linarith), mul_zero, zero_mul]
      · rw [← ha]; split_ifs <;> simp
    have hR' : ∑ a, μ a * max (e - q a) 0 = (1 - p) * (e - m) := by
      rw [← hcompl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases (hμ0 a).lt_or_eq with ha | ha
      · split_ifs with h
        · rw [h, max_eq_right (by linarith), mul_zero, zero_mul]
        · rw [(h2 a ha).resolve_right h, max_eq_left (by linarith)]
      · rw [← ha]; split_ifs <;> simp
    rw [hL', hR'] at hbal
    have key : e * (τ * p + (1 - τ) * (1 - p)) =
        m * (τ * p + (1 - τ) * (1 - p)) + (M - m) * (τ * p) := by
      linarith
    constructor
    · rw [← sub_eq_iff_eq_add', eq_div_iff hD.ne']
      linarith
    · rw [eq_div_iff hD.ne']
      linarith

-- Reversing the values and the level negates the expectile.
private lemma dataExpectile_neg {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1)
    (q : A → ℝ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    dataExpectile μ (fun a => -q a) (1 - τ) = -dataExpectile μ q τ := by
  refine ((balance_expectile hμ0 hμ1 _ (by linarith) (by linarith)).2 _ ?_).symm
  have := (balance_expectile hμ0 hμ1 q h0 h1).1
  simp only [balance] at this ⊢
  simp only [show ∀ a, -q a - -dataExpectile μ q τ = dataExpectile μ q τ - q a
      from fun a => by ring,
    show ∀ a, -dataExpectile μ q τ - -q a = q a - dataExpectile μ q τ
      from fun a => by ring, sub_sub_cancel]
  linarith

/-- **Expectiles at the ends.** Let $\mu \ge 0$ with $\sum_a \mu(a) = 1$ be a law on finitely
many actions and $q$ the action values. Then:
1. if $q(a) \le M$ whenever $\mu(a) > 0$, with equality for some action $a$ with $\mu(a) > 0$,
   the $\tau$-expectile tends to $M$ as $\tau \to 1$ from below;
2. if $m \le q(a)$ whenever $\mu(a) > 0$, with equality for some action $a$ with $\mu(a) > 0$,
   the $\tau$-expectile tends to $m$ as $\tau \to 0$ from above.

Source: in substance, item 1 is the limit $\tau \to 1$ of I. Kostrikov, A. Nair and S. Levine,
*Offline reinforcement learning with implicit Q-learning*, International Conference on Learning
Representations (ICLR), 2022. Derived here: this form for a law on finitely many actions, item 2,
and the proofs. -/
theorem tendsto_dataExpectile {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1)
    (q : A → ℝ) :
    (∀ M, (∀ a, 0 < μ a → q a ≤ M) → (∃ a, 0 < μ a ∧ q a = M) →
      Tendsto (fun τ => dataExpectile μ q τ) (𝓝[<] 1) (𝓝 M)) ∧
    (∀ m, (∀ a, 0 < μ a → m ≤ q a) → (∃ a, 0 < μ a ∧ q a = m) →
      Tendsto (fun τ => dataExpectile μ q τ) (𝓝[>] 0) (𝓝 m)) := by
  -- the limit at 1, from the bound on the gap
  have hup : ∀ q : A → ℝ, ∀ M, (∀ a, 0 < μ a → q a ≤ M) → (∃ a, 0 < μ a ∧ q a = M) →
      Tendsto (fun τ => dataExpectile μ q τ) (𝓝[<] 1) (𝓝 M) := by
    intro q M hM ⟨a₀, ha₀, hqa₀⟩
    have : Nonempty A := ⟨a₀⟩
    set m := univ.inf' univ_nonempty q
    have hq : ∀ a, 0 < μ a → m ≤ q a ∧ q a ≤ M :=
      fun a ha => ⟨Finset.inf'_le _ (mem_univ a), hM a ha⟩
    set p := ∑ a, if q a = M then μ a else 0
    have hp : 0 < p := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun a => if q a = M then μ a else 0)
        (fun a _ => by split_ifs <;> simp [hμ0 a]) (mem_univ a₀))
      simp only [hqa₀, ite_true]
      exact ha₀
    set g : ℝ → ℝ := fun τ => (1 - τ) * (1 - p) * (M - m) / (τ * p + (1 - τ) * (1 - p))
    have hg : Tendsto g (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt g 1 := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        simp only [sub_self, zero_mul, add_zero, one_mul]
        exact hp.ne'
      have h1 : g 1 = 0 := by simp [g]
      rw [← h1]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ τ in 𝓝[<] (1 : ℝ), τ ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT one_pos
    have hupper : Tendsto (fun τ => M - g τ) (𝓝[<] 1) (𝓝 M) := by
      simpa using tendsto_const_nhds.sub hg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hupper tendsto_const_nhds ?_ ?_
    · filter_upwards [hev] with τ hτ
      have := (dataExpectile_gap hμ0 hμ1 hτ.1 hτ.2 hq).2.1
      dsimp only [g]
      linarith
    · filter_upwards [hev] with τ hτ
      exact ((dataExpectile_spec hμ0 hμ1 q hτ.1 hτ.2).2.1 m M hq).2
  refine ⟨hup q, fun m hm hatt => ?_⟩
  have h := (hup (fun a => -q a) (-m) (fun a ha => by linarith [hm a ha])
    (let ⟨a, ha, hqa⟩ := hatt; ⟨a, ha, by rw [hqa]⟩)).comp
    (show Tendsto (fun τ : ℝ => 1 - τ) (𝓝[>] 0) (𝓝[<] 1) from by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun τ : ℝ => 1 - τ) (𝓝 0) (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        simp only [Set.mem_Iio]
        linarith [Set.mem_Ioi.1 hτ])
  have h' := h.neg
  rw [neg_neg] at h'
  refine h'.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with τ hτ
  simp only [Function.comp]
  rw [dataExpectile_neg hμ0 hμ1 q hτ.1 hτ.2, neg_neg]

-- A law on the actions charges some action.
private lemma exists_pos {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1) :
    ∃ a, 0 < μ a := by
  by_contra h
  push Not at h
  have : ∑ a, μ a = 0 := Finset.sum_eq_zero fun a _ => le_antisymm (h a) (hμ0 a)
  linarith

-- The largest value on the support is attained there and bounds the values there.
private lemma supportMax_spec {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1)
    (q : A → ℝ) :
    (∀ a, 0 < μ a → q a ≤ supportMax μ q) ∧
    (∀ M, (∀ a, 0 < μ a → q a ≤ M) → supportMax μ q ≤ M) ∧
    ∃ a, 0 < μ a ∧ q a = supportMax μ q := by
  obtain ⟨a₀, ha₀⟩ := exists_pos hμ0 hμ1
  have : Nonempty {a // 0 < μ a} := ⟨⟨a₀, ha₀⟩⟩
  refine ⟨fun a ha => le_ciSup (f := fun b : {a // 0 < μ a} => q b) (Set.finite_range _).bddAbove
    ⟨a, ha⟩, fun M hM => ciSup_le fun b => hM b b.2, ?_⟩
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := fun b : {a // 0 < μ a} => q b)
  exact ⟨b, b.2, hb⟩

-- Shifting the values by `c` shifts the expectile by at most `c`.
private lemma expectile_le_add {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1)
    {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) {q q' : A → ℝ} {c : ℝ} (h : ∀ a, q a ≤ q' a + c) :
    dataExpectile μ q τ ≤ dataExpectile μ q' τ + c := by
  obtain ⟨-, -, hmono, htrans, -⟩ := dataExpectile_spec hμ0 hμ1 q h0 h1
  rw [← (dataExpectile_spec hμ0 hμ1 q' h0 h1).2.2.2.1 c]
  exact hmono _ fun a _ => h a

-- Shifting the values by `c` shifts the largest value on the support by at most `c`.
private lemma supportMax_le_add {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1)
    {q q' : A → ℝ} {c : ℝ} (h : ∀ a, q a ≤ q' a + c) :
    supportMax μ q ≤ supportMax μ q' + c :=
  (supportMax_spec hμ0 hμ1 q).2.1 _ fun a ha =>
    (h a).trans (add_le_add_left ((supportMax_spec hμ0 hμ1 q').1 a ha) c)

-- The expectile lies below the largest value on the support.
private lemma expectile_le_supportMax {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1)
    {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (q : A → ℝ) :
    dataExpectile μ q τ ≤ supportMax μ q := by
  have : Nonempty A := ⟨(exists_pos hμ0 hμ1).choose⟩
  exact ((dataExpectile_spec hμ0 hμ1 q h0 h1).2.1 (univ.inf' univ_nonempty q) _
    fun a ha => ⟨Finset.inf'_le _ (mem_univ a), (supportMax_spec hμ0 hμ1 q).1 a ha⟩).2

-- Action values of a shifted value function.
omit [Fintype A] in
private lemma qValue_add_const {M : MDP S A ℝ} (hM : M.Stochastic) (γ : ℝ)
    (V : S → ℝ) (c : ℝ) (s : S) (a : A) :
    qValue M γ (fun s' => V s' + c) s a = qValue M γ V s a + γ * c := by
  simp only [qValue, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hM.2 s a, one_mul]
  ring

-- Values below a function plus `c` move to action values below its action values plus `γ c`.
omit [Fintype A] in
private lemma qValue_le_add {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) {V V' : S → ℝ} {c : ℝ} (h : ∀ s, V s ≤ V' s + c) (s : S) (a : A) :
    qValue M γ V s a ≤ qValue M γ V' s a + γ * c := by
  rw [← qValue_add_const hM γ V' c s a]
  exact qValue_mono hM hγ0 h s a

-- For `0 ≤ γ < 1` and `0 ≤ g`, if `X ≤ Y + c` gives `X ≤ Y + γ (g + c)`
-- for every `c ≥ 0`, then `X ≤ Y + γ g / (1 - γ)`.
omit [Fintype S] [Fintype A] in
private lemma le_add_of_step [Finite S] [Finite A] {X Y : S → A → ℝ} {γ g : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hg : 0 ≤ g)
    (h : ∀ c, 0 ≤ c → (∀ s a, X s a ≤ Y s a + c) → ∀ s a, X s a ≤ Y s a + γ * (g + c)) :
    ∀ s a, X s a ≤ Y s a + γ * g / (1 - γ) := by
  cases nonempty_fintype S
  cases nonempty_fintype A
  set c₀ := dist X Y
  set cs := γ * g / (1 - γ) with hcs
  have hcs0 : 0 ≤ cs := div_nonneg (mul_nonneg hγ0 hg) (by linarith)
  have hfix : γ * (g + cs) = cs := by rw [hcs]; field_simp; ring
  have hn : ∀ n : ℕ, ∀ s a, X s a ≤ Y s a + (cs + γ ^ n * c₀) := by
    intro n
    induction n with
    | zero =>
      intro s a
      have : |X s a - Y s a| ≤ c₀ := by
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist (X s) (Y s) a).trans (dist_le_pi_dist X Y s)
      rw [pow_zero, one_mul]
      linarith [abs_le.1 this]
    | succ n ih =>
      intro s a
      have := h _ (add_nonneg hcs0 (mul_nonneg (pow_nonneg hγ0 n) dist_nonneg)) ih s a
      calc X s a ≤ Y s a + γ * (g + (cs + γ ^ n * c₀)) := this
        _ = Y s a + (cs + γ ^ (n + 1) * c₀) := by rw [pow_succ]; linear_combination hfix
  intro s a
  have hlim : Tendsto (fun n : ℕ => Y s a + (cs + γ ^ n * c₀)) atTop (𝓝 (Y s a + (cs + 0 * c₀))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const c₀))
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => hn n s a

/-- **Fixed points of the in-sample expectile Bellman operator.** Let $M$ be a stochastic Markov
decision process with finitely many states and actions, let $0 \le \gamma < 1$, and let
$\mu(\cdot \mid s) \ge 0$ with $\sum_a \mu(a \mid s) = 1$ be the laws of the actions of the data.
Write $T_\tau$ for the in-sample expectile Bellman operator and $T_*$ for the in-sample optimality
operator. Then:
1. for $0 < \tau < 1$, $T_\tau$ moves the largest absolute difference of two action-value
   functions by at most the factor $\gamma$;
2. for $0 < \tau < 1$, $T_\tau$ has exactly one fixed point;
3. $T_*$ moves the largest absolute difference by at most the factor $\gamma$;
4. $T_*$ has exactly one fixed point, the in-data optimum $Q_*$;
5. for $0 < \tau \le \tau' < 1$, the fixed point of $T_\tau$ is at most that of $T_{\tau'}$;
6. for $0 < \tau < 1$, the fixed point $Q_\tau$ of $T_\tau$ is at most $Q_*$, and if at every
   state $s$ the largest value of $Q_*(s, \cdot)$ on the support of the data exceeds its
   $\tau$-expectile by at most $g$, then $Q_*(s, a) - Q_\tau(s, a) \le \gamma g / (1 - \gamma)$
   for all $s, a$;
7. for fixed points $Q_\tau$ of $T_\tau$, $0 < \tau < 1$, $Q_\tau(s, a) \to Q_*(s, a)$ as
   $\tau \to 1$ from below, for all $s, a$.

Source: in substance the operator, that it is monotone in $\tau$, and the limit $\tau \to 1$, in
I. Kostrikov, A. Nair and S. Levine, *Offline reinforcement learning with implicit Q-learning*,
International Conference on Learning Representations (ICLR), 2022. When every action has positive
probability under the data at every state, items 3 and 4 also follow (not formalized) from the
contraction of the Q-form Bellman optimality operator: J. N. Tsitsiklis, *Asynchronous stochastic
approximation and Q-learning*, Machine Learning, 1994, Section 7; M. L. Puterman, *Markov Decision
Processes*, Wiley, 1994, Theorem 6.2.3. Derived here: this form for a given model, the bound of
item 6, and the proofs. -/
theorem expectileBellman_spec {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {μ : S → A → ℝ} (hμ0 : ∀ s a, 0 ≤ μ s a) (hμ1 : ∀ s, ∑ a, μ s a = 1) :
    (∀ τ, 0 < τ → τ < 1 → ∀ Q Q' : S → A → ℝ,
      dist (expectileBellman M γ μ τ Q) (expectileBellman M γ μ τ Q') ≤ γ * dist Q Q') ∧
    (∀ τ, 0 < τ → τ < 1 → ∃! Q, expectileBellman M γ μ τ Q = Q) ∧
    (∀ Q Q' : S → A → ℝ,
      dist (supportBellman M γ μ Q) (supportBellman M γ μ Q') ≤ γ * dist Q Q') ∧
    (∃! Q, supportBellman M γ μ Q = Q) ∧
    (∀ τ τ', 0 < τ → τ ≤ τ' → τ' < 1 → ∀ Q Q' : S → A → ℝ,
      expectileBellman M γ μ τ Q = Q → expectileBellman M γ μ τ' Q' = Q' → Q ≤ Q') ∧
    (∀ τ, 0 < τ → τ < 1 → ∀ Q Qs : S → A → ℝ,
      expectileBellman M γ μ τ Q = Q → supportBellman M γ μ Qs = Qs →
        Q ≤ Qs ∧ ∀ g, (∀ s, supportMax (μ s) (Qs s) - dataExpectile (μ s) (Qs s) τ ≤ g) →
          ∀ s a, Qs s a - Q s a ≤ γ * g / (1 - γ)) ∧
    (∀ (Qτ : ℝ → S → A → ℝ) (Qs : S → A → ℝ),
      (∀ τ, 0 < τ → τ < 1 → expectileBellman M γ μ τ (Qτ τ) = Qτ τ) →
      supportBellman M γ μ Qs = Qs →
        ∀ s a, Tendsto (fun τ => Qτ τ s a) (𝓝[<] 1) (𝓝 (Qs s a))) := by
  -- one step of each operator moves a bound `Q ≤ Q' + c` to `γ c`
  have stepE : ∀ τ, 0 < τ → τ < 1 → ∀ (Q Q' : S → A → ℝ) (c : ℝ), (∀ s a, Q s a ≤ Q' s a + c) →
      ∀ s a, expectileBellman M γ μ τ Q s a ≤ expectileBellman M γ μ τ Q' s a + γ * c :=
    fun τ h0 h1 Q Q' c h s a =>
      qValue_le_add hM hγ0 (fun s' => expectile_le_add (hμ0 s') (hμ1 s') h0 h1 (h s')) s a
  have stepS : ∀ (Q Q' : S → A → ℝ) (c : ℝ), (∀ s a, Q s a ≤ Q' s a + c) →
      ∀ s a, supportBellman M γ μ Q s a ≤ supportBellman M γ μ Q' s a + γ * c :=
    fun Q Q' c h s a =>
      qValue_le_add hM hγ0 (fun s' => supportMax_le_add (hμ0 s') (hμ1 s') (h s')) s a
  -- both bounds of a distance
  have hd : ∀ (Q Q' : S → A → ℝ) s a, Q s a ≤ Q' s a + dist Q Q' := fun Q Q' s a => by
    have : |Q s a - Q' s a| ≤ dist Q Q' := by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist (Q s) (Q' s) a).trans (dist_le_pi_dist Q Q' s)
    linarith [abs_le.1 this]
  have contr : ∀ T : (S → A → ℝ) → S → A → ℝ, (∀ (Q Q' : S → A → ℝ) (c : ℝ),
      (∀ s a, Q s a ≤ Q' s a + c) → ∀ s a, T Q s a ≤ T Q' s a + γ * c) →
      ∀ Q Q', dist (T Q) (T Q') ≤ γ * dist Q Q' := fun T hT Q Q' => by
    refine dist_pi_le_iff (mul_nonneg hγ0 dist_nonneg) |>.2 fun s =>
      dist_pi_le_iff (mul_nonneg hγ0 dist_nonneg) |>.2 fun a => ?_
    rw [Real.dist_eq, abs_le]
    have h1 := hT Q Q' _ (hd Q Q') s a
    have h2 := hT Q' Q (dist Q Q') (fun s a => by rw [dist_comm]; exact hd Q' Q s a) s a
    constructor <;> linarith
  have uniq : ∀ T : (S → A → ℝ) → S → A → ℝ, (∀ Q Q', dist (T Q) (T Q') ≤ γ * dist Q Q') →
      ∃! Q, T Q = Q := fun T hT => by
    have hc : ContractingWith ⟨γ, hγ0⟩ T :=
      ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun Q Q' => hT Q Q'⟩
    exact ⟨ContractingWith.fixedPoint T hc, hc.fixedPoint_isFixedPt,
      fun Q hQ => hc.fixedPoint_unique hQ⟩
  have hcE : ∀ τ, 0 < τ → τ < 1 → ∀ Q Q' : S → A → ℝ,
      dist (expectileBellman M γ μ τ Q) (expectileBellman M γ μ τ Q') ≤ γ * dist Q Q' :=
    fun τ h0 h1 => contr _ (stepE τ h0 h1)
  have hcS := contr _ stepS
  -- the expectile operator lies below the support operator
  have hES : ∀ τ, 0 < τ → τ < 1 → ∀ (Q : S → A → ℝ) s a,
      expectileBellman M γ μ τ Q s a ≤ supportBellman M γ μ Q s a :=
    fun τ h0 h1 Q s a =>
      qValue_mono hM hγ0 (fun s' => expectile_le_supportMax (hμ0 s') (hμ1 s') h0 h1 (Q s')) s a
  -- the bound on the gap of the fixed point of the support operator
  have hgap : ∀ τ, 0 < τ → τ < 1 → ∀ Q Qs : S → A → ℝ,
      expectileBellman M γ μ τ Q = Q → supportBellman M γ μ Qs = Qs → ∀ g,
      (∀ s, supportMax (μ s) (Qs s) - dataExpectile (μ s) (Qs s) τ ≤ g) →
        ∀ s a, Qs s a - Q s a ≤ γ * g / (1 - γ) := by
    intro τ h0 h1 Q Qs hQ hQs g hg s a
    have hg0 : 0 ≤ g := (sub_nonneg.2 (expectile_le_supportMax (hμ0 s) (hμ1 s) h0 h1 (Qs s))).trans
      (hg s)
    have := le_add_of_step hγ0 hγ1 hg0 (X := Qs) (Y := Q) (fun c _ hc s a => by
      have hS : supportBellman M γ μ Qs s a ≤ expectileBellman M γ μ τ Qs s a + γ * g :=
        qValue_le_add hM hγ0 (fun s' => by linarith [hg s']) s a
      have h2 := stepE τ h0 h1 Qs Q c hc s a
      rw [hQs] at hS
      rw [hQ] at h2
      linarith) s a
    linarith
  refine ⟨hcE, fun τ h0 h1 => uniq _ (hcE τ h0 h1), hcS, uniq _ hcS, ?_, ?_, ?_⟩
  · intro τ τ' h0 hττ' h1 Q Q' hQ hQ'
    have h0' : 0 < τ' := lt_of_lt_of_le h0 hττ'
    have := le_add_of_step hγ0 hγ1 le_rfl (X := Q) (Y := Q') (fun c _ hc s a => by
      have hmono : expectileBellman M γ μ τ Q s a ≤ expectileBellman M γ μ τ' Q s a :=
        qValue_mono hM hγ0 (fun s' =>
          (dataExpectile_spec (hμ0 s') (hμ1 s') (Q s') h0 (by linarith)).2.2.2.2.2 τ' hττ' h1) s a
      have h2 := stepE τ' h0' h1 Q Q' c hc s a
      rw [hQ] at hmono
      rw [hQ'] at h2
      linarith)
    intro s a
    have := this s a
    simp only [mul_zero, zero_div, add_zero] at this
    exact this
  · intro τ h0 h1 Q Qs hQ hQs
    refine ⟨fun s a => ?_, hgap τ h0 h1 Q Qs hQ hQs⟩
    have := le_add_of_step hγ0 hγ1 le_rfl (X := Q) (Y := Qs) (fun c _ hc s a => by
      have h2 := hES τ h0 h1 Q s a
      have h3 := stepS Q Qs c hc s a
      rw [hQ] at h2
      rw [hQs] at h3
      linarith) s a
    simpa using this
  · intro Qτ Qs hQτ hQs s a
    have hev : ∀ᶠ τ in 𝓝[<] (1 : ℝ), τ ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT one_pos
    -- the sum of the gaps of the states tends to `0`
    set G : ℝ → ℝ := fun τ =>
      ∑ s', (supportMax (μ s') (Qs s') - dataExpectile (μ s') (Qs s') τ)
    have hG : Tendsto G (𝓝[<] 1) (𝓝 0) := by
      have : Tendsto G (𝓝[<] 1) (𝓝 (∑ _s' : S, (0 : ℝ))) := by
        refine tendsto_finsetSum _ fun s' _ => ?_
        obtain ⟨-, -, a₀, ha₀, hqa₀⟩ := supportMax_spec (hμ0 s') (hμ1 s') (Qs s')
        have := (tendsto_dataExpectile (hμ0 s') (hμ1 s') (Qs s')).1 _
          (supportMax_spec (hμ0 s') (hμ1 s') (Qs s')).1 ⟨a₀, ha₀, hqa₀⟩
        have h2 := (tendsto_const_nhds (x := supportMax (μ s') (Qs s'))).sub this
        rw [sub_self] at h2
        exact h2
      simpa using this
    have hupper : Tendsto (fun τ => Qs s a - γ * G τ / (1 - γ)) (𝓝[<] 1) (𝓝 (Qs s a)) := by
      have := tendsto_const_nhds (x := Qs s a) |>.sub ((hG.const_mul γ).div_const (1 - γ))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hupper tendsto_const_nhds ?_ ?_
    · filter_upwards [hev] with τ hτ
      have := hgap τ hτ.1 hτ.2 (Qτ τ) Qs (hQτ τ hτ.1 hτ.2) hQs (G τ) (fun s' => by
        refine Finset.single_le_sum (f := fun s' =>
          supportMax (μ s') (Qs s') - dataExpectile (μ s') (Qs s') τ) (fun s'' _ => ?_)
          (mem_univ s')
        exact sub_nonneg.2 (expectile_le_supportMax (hμ0 s'') (hμ1 s'') hτ.1 hτ.2 (Qs s''))) s a
      linarith
    · filter_upwards [hev] with τ hτ
      have := le_add_of_step hγ0 hγ1 le_rfl (X := Qτ τ) (Y := Qs) (fun c _ hc s a => by
        have h2 := hES τ hτ.1 hτ.2 (Qτ τ) s a
        have h3 := stepS (Qτ τ) Qs c hc s a
        rw [hQτ τ hτ.1 hτ.2] at h2
        rw [hQs] at h3
        linarith) s a
      simpa using this

/-- **A chain of decisions toward a goal.** For a length $H$, the states are $0, \dots, H + 1$
and the actions are true (the good action) and false. At a state $k < H$ the good action moves
to $k + 1$ and the other one to the end state $H + 1$; state $H$ moves to the end state; the end
state stays. The reward is $1$ at state $H$ and $0$ elsewhere.

Source: introduced here, as an example. -/
def goalChain (H : ℕ) : MDP (Fin (H + 2)) Bool ℝ where
  reward k _ := if (k : ℕ) = H then 1 else 0
  prob k a k' := if (k' : ℕ) = (if (k : ℕ) < H ∧ a = true then (k : ℕ) + 1 else H + 1) then 1 else 0

-- A sum against an indicator of a next state picks the value there.
private lemma sum_indicator_mul {n : ℕ} (V : Fin n → ℝ) (t : ℕ) (ht : t < n) :
    ∑ k : Fin n, (if (k : ℕ) = t then (1 : ℝ) else 0) * V k = V ⟨t, ht⟩ := by
  rw [Finset.sum_eq_single ⟨t, ht⟩ (fun b _ hb => by
    rw [ite_eq_right (fun h => hb (Fin.ext h)), zero_mul]) (by simp)]
  simp

/-- **Values along a chain of decisions toward a goal.** On the chain of $H$ decisions toward a
goal, with data that take the good action with probability $0 < p \le 1$, a level $0 < \tau < 1$,
a discount $0 \le \gamma < 1$, the fixed point $Q$ of the in-sample expectile Bellman operator and
the fixed point $Q_*$ of the in-sample optimality operator, with
$f = \tau p / (\tau p + (1 - \tau)(1 - p))$:
1. the $\tau$-expectile of the action values $Q(0, \cdot)$ under the data is $(\gamma f)^H$;
2. the largest value of $Q_*(0, \cdot)$ on the support of the data is $\gamma^H$.

Source: derived here. -/
theorem goalChain_values (H : ℕ) {p τ γ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (h0 : 0 < τ)
    (h1 : τ < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Q Qs : Fin (H + 2) → Bool → ℝ}
    (hQ : expectileBellman (goalChain H) γ (fun _ a => if a then p else 1 - p) τ Q = Q)
    (hQs : supportBellman (goalChain H) γ (fun _ a => if a then p else 1 - p) Qs = Qs) :
    dataExpectile (fun a => if a then p else 1 - p) (Q 0) τ =
      (γ * (τ * p / (τ * p + (1 - τ) * (1 - p)))) ^ H ∧
    supportMax (fun a => if a then p else 1 - p) (Qs 0) = γ ^ H := by
  set f := τ * p / (τ * p + (1 - τ) * (1 - p)) with hf
  set d : Bool → ℝ := fun a => if a then p else 1 - p with hd
  have hd0 : ∀ a, 0 ≤ d a := fun a => by cases a <;> simp [d] <;> linarith
  have hd1 : ∑ a, d a = 1 := by simp [d]
  have hdt : 0 < d true := by simpa [d] using hp0
  have hD : 0 < τ * p + (1 - τ) * (1 - p) := by nlinarith
  have hf0 : 0 ≤ f := div_nonneg (by positivity) hD.le
  -- the values of the two operators at each state, and the fixed-point equations
  set V : Fin (H + 2) → ℝ := fun k => dataExpectile d (Q k) τ with hV
  set W : Fin (H + 2) → ℝ := fun k => supportMax d (Qs k) with hW
  have hQe : ∀ k a, Q k a = (if (k : ℕ) = H then 1 else 0) +
      γ * V ⟨if (k : ℕ) < H ∧ a = true then (k : ℕ) + 1 else H + 1, by split_ifs <;> omega⟩ :=
    fun k a => by
      rw [← sum_indicator_mul V _ (by split_ifs <;> omega), ← hQ]
      rfl
  have hQse : ∀ k a, Qs k a = (if (k : ℕ) = H then 1 else 0) +
      γ * W ⟨if (k : ℕ) < H ∧ a = true then (k : ℕ) + 1 else H + 1, by split_ifs <;> omega⟩ :=
    fun k a => by
      rw [← sum_indicator_mul W _ (by split_ifs <;> omega), ← hQs]
      rfl
  -- constant values
  have hconst : ∀ (q : Bool → ℝ) c, (∀ a, q a = c) → dataExpectile d q τ = c ∧
      supportMax d q = c := fun q c hq => by
    refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
    · exact ((dataExpectile_spec hd0 hd1 q h0 h1).2.1 c c fun a _ => ⟨(hq a).ge, (hq a).le⟩).2
    · exact ((dataExpectile_spec hd0 hd1 q h0 h1).2.1 c c fun a _ => ⟨(hq a).ge, (hq a).le⟩).1
    · exact (supportMax_spec hd0 hd1 q).2.1 c fun a _ => (hq a).le
    · exact (hq true).symm.le.trans ((supportMax_spec hd0 hd1 q).1 true hdt)
  -- the end state
  set last : Fin (H + 2) := ⟨H + 1, by omega⟩
  have hlast : ∀ a, (⟨if ((last : Fin (H + 2)) : ℕ) < H ∧ a = true then (last : ℕ) + 1 else H + 1,
      by split_ifs <;> omega⟩ : Fin (H + 2)) = last := fun a => by
    ext; simp [last]
  have hVe : V last = 0 := by
    have hq : ∀ a, Q last a = γ * V last := fun a => by
      rw [hQe, hlast]; simp [last]
    have := (hconst (Q last) _ hq).1
    have h2 : V last = γ * V last := this
    nlinarith
  have hWe : W last = 0 := by
    have hq : ∀ a, Qs last a = γ * W last := fun a => by
      rw [hQse, hlast]; simp [last]
    have h2 : W last = γ * W last := (hconst (Qs last) _ hq).2
    nlinarith
  -- the goal state
  have hVH : V ⟨H, by omega⟩ = 1 := by
    have hq : ∀ a, Q ⟨H, by omega⟩ a = 1 := fun a => by
      rw [hQe]
      have : (⟨if ((⟨H, by omega⟩ : Fin (H + 2)) : ℕ) < H ∧ a = true then H + 1 else H + 1,
          by split_ifs <;> omega⟩ : Fin (H + 2)) = last := by ext; simp [last]
      simp only [lt_irrefl, false_and, ite_false, ite_true] at *
      rw [show (⟨H + 1, by omega⟩ : Fin (H + 2)) = last from rfl, hVe]
      ring
    exact (hconst _ 1 hq).1
  have hWH : W ⟨H, by omega⟩ = 1 := by
    have hq : ∀ a, Qs ⟨H, by omega⟩ a = 1 := fun a => by
      rw [hQse]
      simp only [lt_irrefl, false_and, ite_false, ite_true]
      rw [show (⟨H + 1, by omega⟩ : Fin (H + 2)) = last from rfl, hWe]
      ring
    exact (hconst _ 1 hq).2
  -- one step back along the chain
  have hstep : ∀ k (hk : k < H), 0 ≤ V ⟨k + 1, by omega⟩ → 0 ≤ W ⟨k + 1, by omega⟩ →
      V ⟨k, by omega⟩ = γ * f * V ⟨k + 1, by omega⟩ ∧
      W ⟨k, by omega⟩ = γ * W ⟨k + 1, by omega⟩ := by
    intro k hk hv hw
    have hqt : Q ⟨k, by omega⟩ true = γ * V ⟨k + 1, by omega⟩ := by
      rw [hQe]; simp [hk, Nat.ne_of_lt hk]
    have hqf : Q ⟨k, by omega⟩ false = 0 := by
      rw [hQe]
      simp only [Bool.false_eq_true, and_false, ↓reduceIte, Nat.ne_of_lt hk]
      rw [show (⟨H + 1, by omega⟩ : Fin (H + 2)) = last from rfl, hVe]
      ring
    have hst : Qs ⟨k, by omega⟩ true = γ * W ⟨k + 1, by omega⟩ := by
      rw [hQse]; simp [hk, Nat.ne_of_lt hk]
    have hsf : Qs ⟨k, by omega⟩ false = 0 := by
      rw [hQse]
      simp only [Bool.false_eq_true, and_false, ↓reduceIte, Nat.ne_of_lt hk]
      rw [show (⟨H + 1, by omega⟩ : Fin (H + 2)) = last from rfl, hWe]
      ring
    have hMv : 0 ≤ γ * V ⟨k + 1, by omega⟩ := mul_nonneg hγ0 hv
    have hMw : 0 ≤ γ * W ⟨k + 1, by omega⟩ := mul_nonneg hγ0 hw
    constructor
    · have hq : ∀ a, 0 < d a → 0 ≤ Q ⟨k, by omega⟩ a ∧
          Q ⟨k, by omega⟩ a ≤ γ * V ⟨k + 1, by omega⟩ := fun a _ => by
        cases a <;> simp only [hqt, hqf] <;> constructor <;> linarith
      have h2 := (dataExpectile_gap hd0 hd1 h0 h1 hq).2.2 (fun a _ => by
        cases a <;> simp [hqt, hqf])
      have h3 : V ⟨k, by omega⟩ = _ := h2.1
      rw [h3]
      by_cases hM : γ * V ⟨k + 1, by omega⟩ = 0
      · rw [hM, show γ * f * V ⟨k + 1, by omega⟩ = f * (γ * V ⟨k + 1, by omega⟩) by ring, hM]
        simp
      · have hp' : (∑ a, if Q ⟨k, by omega⟩ a = γ * V ⟨k + 1, by omega⟩ then d a else 0) = p := by
          rw [Fintype.sum_bool, hqt, hqf, ite_eq_left rfl, ite_eq_right (Ne.symm hM)]
          simp [d]
        rw [hp', hf]
        ring
    · refine le_antisymm ((supportMax_spec hd0 hd1 _).2.1 _ fun a _ => ?_) ?_
      · cases a <;> simp only [hst, hsf] <;> linarith
      · rw [← hst]
        exact (supportMax_spec hd0 hd1 _).1 true hdt
  -- the values along the chain, from the goal back to the start
  have hind : ∀ j (hj : j ≤ H), V ⟨H - j, by omega⟩ = (γ * f) ^ j ∧
      W ⟨H - j, by omega⟩ = γ ^ j := by
    intro j
    induction j with
    | zero => intro _; simpa using ⟨hVH, hWH⟩
    | succ j ih =>
      intro hj
      obtain ⟨ihv, ihw⟩ := ih (by omega)
      have he : (⟨H - (j + 1) + 1, by omega⟩ : Fin (H + 2)) = ⟨H - j, by omega⟩ :=
        Fin.ext (by simp only; omega)
      have hv : 0 ≤ V ⟨H - (j + 1) + 1, by omega⟩ := by
        rw [he, ihv]; exact pow_nonneg (mul_nonneg hγ0 hf0) j
      have hw : 0 ≤ W ⟨H - (j + 1) + 1, by omega⟩ := by
        rw [he, ihw]; exact pow_nonneg hγ0 j
      obtain ⟨h1', h2'⟩ := hstep (H - (j + 1)) (by omega) hv hw
      rw [he, ihv] at h1'
      rw [he, ihw] at h2'
      exact ⟨by rw [h1', pow_succ]; ring, by rw [h2', pow_succ]; ring⟩
  obtain ⟨hv0, hw0⟩ := hind H le_rfl
  simp only [Nat.sub_self] at hv0 hw0
  exact ⟨hv0, hw0⟩

end Cslib.Algorithms.Lean.MarkovDecision
