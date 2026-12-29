/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Probability.ProbabilityMassFunction.MapBind
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Mixing policies per episode or per step

Two policies are good, and one wants to combine them. One can draw one of them at the start of an
episode and follow it to the end, or average their action probabilities at every step, as when two
language models are averaged token by token. This module compares the two. The process is a
finite Markov decision process from an initial state, a policy chooses the law of each action from
the earlier states and actions and the current state, an episode has `H` steps, and its reward
`R` is any function of the history (`episodeValue`).

* `law_perEpisode`: drawing one of finitely many policies `π i` with probabilities `w i` at the
  start gives the mean `∑ i, w i V_i` of their values. It is itself a policy (`perEpisode`): after
  a history it takes an action with the mean of their probabilities for the weights updated by
  Bayes' rule, `w i` times the product of the probabilities that `π i` gives to the actions of the
  history, normalized (`posterior`). When all these products are `0`, the weights are left at `w`.
* `episodeValue_sameReward`: averaging at every step (`perStep`) can lose or gain almost
  everything. With two actions and equal weights, the policies that always take the first and
  always the second action are at total variation `1`. With the reward `1` when the `H ≥ 1`
  actions are all equal, both have the value `1` and so has their mixture per episode, while their
  average per step has `2^{1 - H}`; with the reward `1` when they are not all equal, the values
  are `0`, `0` and `1 - 2^{1 - H}`.
* `episodeValue_perStep_close`: for two policies whose action laws are within `δ` in total
  variation (half the sum of the absolute differences) at every history and a reward in `[0, 1]`,
  the average per step with weights `p` and `1 - p` is within `p (1 - p) H (H - 1) δ^2` of the mean
  `p V_0 + (1 - p) V_1`: the cost of averaging step by step is at most of second order in the
  disagreement. For `H = 2`, `p = 1/2` and the policies of the example above, `δ = 1` and the bound
  `1/2` is attained.

The reading: a mixture per episode keeps, through its weights, what the history tells about the
policy that was drawn; an average per step forgets it at every step. Not claimed: averaging of
logits or of parameters.

## Proof outline

* The law of a history is the product of the probabilities of its actions under the policy and
  of its transitions, and the second factor is common to all policies. So the mean of the laws
  of the `π i` extends by one step exactly as the law of the policy that uses the updated weights,
  by induction on the number of steps.
* For the example, under a policy that draws every action from the same law `q`, all the actions
  are `c` with probability `q(c)^H`.
* For the bound, the distance between the laws of two policies after `H` steps is at most the sum
  over the steps of the mean distance between their action laws. Apply it to the mixture per
  episode and the average per step, whose action laws after `h` differ by `(q(h) - p)` times the
  difference of the two action laws, with `q(h)` the updated weight of the first policy, and then
  once more to the two policies themselves, since the mean of `|q(h) - p|` after `t` steps is
  `p (1 - p)` times the `L¹` distance between their laws, at most `2 δ t`.

## References

* S. Kakade and J. Langford, *Approximately Optimal Approximate Reinforcement Learning*,
  International Conference on Machine Learning, 2002, equation (4.1) and Theorem 4.1 (not read;
  unverified)
* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, §11.4 (not read;
  unverified), for Kuhn's theorem
* H. W. Kuhn, "Extensive games and the problem of information", in *Contributions to the Theory of
  Games II*, Annals of Mathematics Studies 28, Princeton University Press, 1953, 193–216 (not read;
  unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.MixtureOfPolicies

open HistoryPolicy MathlibExt.Probability.MarkovMixing MathlibExt.Probability.FiniteProbability

universe u v

variable {S A : Type u} {available : S → Set A} {ι : Type v}

/-- **Probability of the actions of a history under a policy.** For a policy $\pi$ that chooses the
law of each action from the history, and a history $h$ of $t$ steps, it is the product over the
steps $s < t$ of the probability that $\pi$ gives, after the first $s$ steps of $h$, to the action
of step $s$; it is $1$ for $t = 0$.

Source: introduced here. -/
noncomputable def actionMass (π : HistoryPolicy available) : (t : ℕ) → History S A t → ℝ
  | 0, _ => 1
  | t + 1, h => actionMass π t h.1 * (π.actionLaw t h.1 h.2.1).toReal

/-- **The probability of the actions of a history is nonnegative.** For every policy that chooses
the law of each action from the history and every history, the product of the probabilities that the
policy gives to the actions of the history is nonnegative.

Source: derived here. -/
theorem actionMass_nonneg (π : HistoryPolicy available) :
    ∀ (t : ℕ) (h : History S A t), 0 ≤ actionMass π t h
  | 0, _ => zero_le_one
  | t + 1, h => mul_nonneg (actionMass_nonneg π t h.1) ENNReal.toReal_nonneg

variable [Fintype ι]

/-- **Weights of finitely many policies updated by Bayes' rule.** Let $w$ be a probability law on a
finite set of indices, $\pi_i$ policies that choose the law of each action from the history, $h$ a
history of $t$ steps, and $L_i(h)$ the product of the probabilities that $\pi_i$ gives to the
actions of $h$. The updated weights are $w_i L_i(h) / \sum_j w_j L_j(h)$, and $w$ when the
denominator is $0$.

Source: introduced here. -/
noncomputable def posterior (w : PMF ι) (π : ι → HistoryPolicy available) (t : ℕ)
    (h : History S A t) : PMF ι :=
  if hZ : ∑ i, (w i).toReal * actionMass (π i) t h = 0 then w else
    PMF.ofFintype (fun i => ENNReal.ofReal ((w i).toReal * actionMass (π i) t h /
      ∑ j, (w j).toReal * actionMass (π j) t h)) (by
        have hnn : ∀ i, 0 ≤ (w i).toReal * actionMass (π i) t h := fun i =>
          mul_nonneg ENNReal.toReal_nonneg (actionMass_nonneg (π i) t h)
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (hnn i)
          (Finset.sum_nonneg fun j _ => hnn j), ← Finset.sum_div, div_self hZ,
          ENNReal.ofReal_one])

/-- **Mixture of policies per episode, written as one policy.** Let $w$ be a probability law on a
finite set of indices and $\pi_i$ policies with the same available actions, which choose the law of
each action from the history. After a history $h$, the policy takes the action $a$ with probability
$\sum_i \bar w_i(h)\, \pi_i(a \mid h)$, where $\bar w_i(h) = w_i L_i(h) / \sum_j w_j L_j(h)$,
$L_i(h)$ is the product of the probabilities that $\pi_i$ gives to the actions of $h$, and $\bar
w(h) = w$ when the denominator is $0$.

Source: introduced here. -/
noncomputable def perEpisode (w : PMF ι) (π : ι → HistoryPolicy available) :
    HistoryPolicy available where
  actionLaw t h := (posterior w π t h).bind fun i => (π i).actionLaw t h
  available_mass t h a ha := by
    rw [PMF.bind_apply]
    simp [(π _).available_mass t h a ha]

/-- **Average of policies per step.** Let $w$ be a probability law on a finite set of indices and
$\pi_i$ policies with the same available actions, which choose the law of each action from the
history. After every history $h$, the average takes the action $a$ with probability $\sum_i w_i\,
\pi_i(a \mid h)$.

Source: introduced here. -/
noncomputable def perStep (w : PMF ι) (π : ι → HistoryPolicy available) :
    HistoryPolicy available where
  actionLaw t h := w.bind fun i => (π i).actionLaw t h
  available_mass t h a ha := by
    rw [PMF.bind_apply]
    simp [(π _).available_mass t h a ha]

variable [Fintype S] [Fintype A] [DecidableEq S] (M : MDP S A ℝ) (hM : M.Stochastic) (s₀ : S)

/-- **Value of a policy for an episode.** Consider a finite Markov decision process with transition
probabilities, an initial state $s_0$ and policies that choose the law of each action from the
earlier states and actions and the current state. For a policy $\pi$, a number of steps $H$ and a
real reward $R$ of the histories of $H$ steps, the value is $\sum_h P_\pi^H(h)\, R(h)$, where
$P_\pi^H$ is the law of the histories of $H$ steps from $s_0$ under $\pi$.

Source: introduced here. -/
noncomputable def episodeValue (π : HistoryPolicy available) (H : ℕ) (R : History S A H → ℝ) :
    ℝ :=
  ∑ h : History S A H, (law M hM π s₀ H h).toReal * R h

-- At time `0` the law is the point mass at the initial state.
private theorem law_zero_toReal (π : HistoryPolicy available) (h : History S A 0) :
    (law M hM π s₀ 0 h).toReal = if h = s₀ then 1 else 0 := by
  rw [law_toReal_apply]
  simp only [weight, factors, History.origin, List.prod_nil, mul_one]
  split_ifs <;> simp_all

-- The probability of the transitions of a history from `s₀`.
private noncomputable def transMass : (t : ℕ) → History S A t → ℝ
  | 0, h => if h = s₀ then 1 else 0
  | t + 1, h => transMass t h.1 * M.prob (History.last t h.1) h.2.1 h.2.2

-- The law of a history is the probability of its actions times that of its transitions.
private theorem law_eq_actionMass_mul (π : HistoryPolicy available) :
    ∀ (t : ℕ) (h : History S A t),
      (law M hM π s₀ t h).toReal = actionMass π t h * transMass M s₀ t h
  | 0, h => by rw [law_zero_toReal, actionMass, transMass, one_mul]
  | t + 1, ⟨x, a, s⟩ => by
    rw [law_toReal_apply_succ, law_eq_actionMass_mul π t x]
    simp only [actionMass, transMass]
    ring

/-- **Drawing one of finitely many policies with probabilities $w_i$ at the start of an episode and
following it gives the mean $\sum_i w_i V_i$ of their values, and is the policy that takes an action
with the mean of their probabilities for the weights updated by Bayes' rule.** Let a finite Markov
decision process have transition probabilities $P(s, a, s')$, nonnegative and summing to $1$ over
$s'$, and an initial state $s_0$. A policy chooses the law of each action from the earlier states
and actions and the current state; the law of the histories of $t$ steps under a policy $\pi$ is
$P_\pi^t$, and for a reward $R$ of the histories of $H$ steps its value is
$V_\pi = \sum_h P_\pi^H(h)\, R(h)$. For finitely many policies $\pi_i$, with the same available
actions in each state, and a probability law $w$ on their indices, let $L_i(h)$ be the product of
the probabilities that $\pi_i$ gives to the actions of the history $h$. After $h$, the updated
weights are $w_i L_i(h) / \sum_j w_j L_j(h)$, and $w_i$ when the denominator is $0$; the mixture per
episode is the policy that after $h$ takes the action $a$ with the probability
$\sum_i \bar w_i(h)\, \pi_i(a \mid h)$, with $\bar w_i(h)$ these weights. Let $P^t$ and $V$ be its
laws and its value, and $P_i^t$ and $V_i$ those of $\pi_i$. Then:

1. $P^t(h) = \sum_i w_i P_i^t(h)$ for every $t$ and every history $h$ of $t$ steps;
2. $V = \sum_i w_i V_i$ for every $H$ and every real reward $R$;
3. after a history $h$ of $t$ steps with $\sum_j w_j P_j^t(h) \ne 0$, the mixture takes the action
   $a$ with the probability $\sum_i \frac{w_i P_i^t(h)}{\sum_j w_j P_j^t(h)}\, \pi_i(a \mid h)$.

Source: items 1 and 3 are an instance of Kuhn's theorem and of its construction, by which a mixture
of the strategies of a player with perfect recall has the outcomes of one behavior strategy, whose
choices are conditional probabilities given the own past, and item 2 follows from item 1 by
linearity: M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, §11.4,
Proposition 214.1 and the converse argument on pp. 213–215 (not read; unverified); H. W. Kuhn,
"Extensive games and the problem of information", in *Contributions to the Theory of Games II*,
Annals of Mathematics Studies 28, Princeton University Press, 1953, 193–216 (not read; unverified).
Per-step mixtures of two policies are the conservative policy updates of S. Kakade and J. Langford,
*Approximately Optimal Approximate Reinforcement Learning*, International Conference on Machine
Learning, 2002, equation (4.1), whose improvement in a discounted process is bounded in their
Theorem 4.1 (not read; unverified). -/
theorem law_perEpisode (w : PMF ι) (π : ι → HistoryPolicy available) :
    (∀ t h, (law M hM (perEpisode w π) s₀ t h).toReal =
      ∑ i, (w i).toReal * (law M hM (π i) s₀ t h).toReal) ∧
    (∀ H R, episodeValue M hM s₀ (perEpisode w π) H R =
      ∑ i, (w i).toReal * episodeValue M hM s₀ (π i) H R) ∧
    ∀ t h, ∑ i, (w i).toReal * (law M hM (π i) s₀ t h).toReal ≠ 0 → ∀ a,
      ((perEpisode w π).actionLaw t h a).toReal = ∑ i, (w i).toReal *
        (law M hM (π i) s₀ t h).toReal / (∑ j, (w j).toReal * (law M hM (π j) s₀ t h).toReal) *
          ((π i).actionLaw t h a).toReal := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : (t : ℕ) → History S A t → ℝ,
      ∀ t h, Z t h = ∑ i, (w i).toReal * actionMass (π i) t h := ⟨_, fun _ _ => rfl⟩
  -- the action law of the mixture per episode, in terms of the action masses
  have hact : ∀ t h a, Z t h ≠ 0 → ((perEpisode w π).actionLaw t h a).toReal =
      ∑ i, (w i).toReal * actionMass (π i) t h / Z t h * ((π i).actionLaw t h a).toReal := by
    intro t h a hZ
    change (((posterior w π t h).bind fun i => (π i).actionLaw t h) a).toReal = _
    rw [hZdef] at hZ ⊢
    rw [PMF.toReal_bind_apply_of_fintype, posterior, dite_eq_right hZ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (actionMass_nonneg _ t h)) (Finset.sum_nonneg fun j _ => mul_nonneg ENNReal.toReal_nonneg
        (actionMass_nonneg _ t h)))]
  -- the weighted law of a history is the weighted action mass times the transition mass
  have hsumlaw : ∀ t h, ∑ i, (w i).toReal * (law M hM (π i) s₀ t h).toReal =
      Z t h * transMass M s₀ t h := fun t h => by
    simp only [law_eq_actionMass_mul, hZdef, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnn : ∀ t h i, 0 ≤ (w i).toReal * actionMass (π i) t h := fun t h i =>
    mul_nonneg ENNReal.toReal_nonneg (actionMass_nonneg _ t h)
  have hlaw : ∀ t h, (law M hM (perEpisode w π) s₀ t h).toReal =
      ∑ i, (w i).toReal * (law M hM (π i) s₀ t h).toReal := by
    intro t
    induction t with
    | zero =>
      intro h
      have h0 := law_zero_toReal M hM s₀ (available := available)
      simp only [h0, ← Finset.sum_mul, sum_toReal_eq_one, one_mul]
    | succ t ih =>
      rintro ⟨x, a, s⟩
      have h1 := fun p : HistoryPolicy available => law_toReal_apply_succ M hM p s₀ t x a s
      simp only [h1]
      rw [ih x, hsumlaw t x]
      by_cases hZ : Z t x = 0
      · have hi : ∀ i, (w i).toReal * actionMass (π i) t x = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn t x j).1 ((hZdef t x).symm.trans hZ) i
            (Finset.mem_univ i)
        rw [hZ, zero_mul, zero_mul, zero_mul]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        rw [law_eq_actionMass_mul]
        linear_combination (transMass M s₀ t x * ((π i).actionLaw t x a).toReal *
          M.prob (History.last t x) a s) * hi i
      · rw [hact t x a hZ, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [law_eq_actionMass_mul, show ∀ z T u v c : ℝ, z * T * (u / z * v) * c =
          u / z * z * T * v * c from fun _ _ _ _ _ => by ring, div_mul_cancel₀ _ hZ]
        ring
  refine ⟨hlaw, fun H R => ?_, fun t h hne a => ?_⟩
  · simp only [episodeValue, hlaw, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => by ring
  · rw [hsumlaw] at hne
    have hZ : Z t h ≠ 0 := left_ne_zero_of_mul hne
    have hT : transMass M s₀ t h ≠ 0 := right_ne_zero_of_mul hne
    rw [hact t h a hZ, hsumlaw]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [law_eq_actionMass_mul]
    field_simp

omit [Fintype ι] in
-- The distance between the laws of two policies after `t` steps is at most the sum over the
-- steps of the mean distance between their action laws, under the first policy.
private theorem sum_abs_law_sub_le (π π' : HistoryPolicy available) :
    ∀ t, ∑ h : History S A t, |(law M hM π s₀ t h).toReal - (law M hM π' s₀ t h).toReal| ≤
      ∑ u ∈ Finset.range t, ∑ x : History S A u, (law M hM π s₀ u x).toReal *
        ∑ a, |(π.actionLaw u x a).toReal - (π'.actionLaw u x a).toReal|
  | 0 => by
    have h0 := law_zero_toReal M hM s₀ π
    have h0' := law_zero_toReal M hM s₀ π'
    simp [h0, h0']
  | t + 1 => by
    have ih := sum_abs_law_sub_le π π' t
    rw [Finset.sum_range_succ]
    change ∑ p : History S A t × (A × S),
      |(law M hM π s₀ (t + 1) p).toReal - (law M hM π' s₀ (t + 1) p).toReal| ≤ _
    simp only [Fintype.sum_prod_type]
    calc ∑ x : History S A t, ∑ a, ∑ s,
          |(law M hM π s₀ (t + 1) (x, a, s)).toReal - (law M hM π' s₀ (t + 1) (x, a, s)).toReal|
        ≤ ∑ x : History S A t, ∑ a, ∑ s,
          (|(law M hM π s₀ t x).toReal - (law M hM π' s₀ t x).toReal| *
              (π'.actionLaw t x a).toReal + (law M hM π s₀ t x).toReal *
              |(π.actionLaw t x a).toReal - (π'.actionLaw t x a).toReal|) *
            M.prob (History.last t x) a s := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun s _ => ?_
          have hP := hM.1 (History.last t x) a s
          rw [law_toReal_apply_succ, law_toReal_apply_succ, ← sub_mul, abs_mul,
            abs_of_nonneg hP]
          refine mul_le_mul_of_nonneg_right ?_ hP
          have e : (law M hM π s₀ t x).toReal * (π.actionLaw t x a).toReal -
              (law M hM π' s₀ t x).toReal * (π'.actionLaw t x a).toReal =
              ((law M hM π s₀ t x).toReal - (law M hM π' s₀ t x).toReal) *
                (π'.actionLaw t x a).toReal + (law M hM π s₀ t x).toReal *
                ((π.actionLaw t x a).toReal - (π'.actionLaw t x a).toReal) := by ring
          rw [e]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (ENNReal.toReal_nonneg (a := π'.actionLaw t x a)),
            abs_of_nonneg (ENNReal.toReal_nonneg (a := law M hM π s₀ t x))]
      _ = ∑ x : History S A t,
          (|(law M hM π s₀ t x).toReal - (law M hM π' s₀ t x).toReal| +
            (law M hM π s₀ t x).toReal *
              ∑ a, |(π.actionLaw t x a).toReal - (π'.actionLaw t x a).toReal|) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [← Finset.mul_sum, hM.2, mul_one, Finset.sum_add_distrib, sum_toReal_eq_one]
      _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          linarith

omit [Fintype ι] [Fintype S] [Fintype A] [DecidableEq S] in
-- For two functions of the same total and a function with values in `[0, 1]`, the two means
-- differ by at most half the sum of the absolute differences.
private theorem abs_sum_mul_sub_le {α : Type*} [Fintype α] (P Q R : α → ℝ)
    (hPQ : ∑ a, P a = ∑ a, Q a) (hR : ∀ a, 0 ≤ R a ∧ R a ≤ 1) :
    |∑ a, P a * R a - ∑ a, Q a * R a| ≤ 1 / 2 * ∑ a, |P a - Q a| := by
  have e : ∑ a, P a * R a - ∑ a, Q a * R a = ∑ a, (P a - Q a) * (R a - 1 / 2) := by
    have h0 : ∑ a, P a * (1 / 2) - ∑ a, Q a * (1 / 2) = 0 := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, hPQ, sub_self]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    linarith
  rw [e, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [(hR a).1, (hR a).2]

omit [Fintype ι] [Fintype S] [Fintype A] [DecidableEq S] in
-- The algebra of the two weights updated by Bayes' rule.
private theorem two_weights {w₀ w₁ L₀ L₁ : ℝ} (hw : w₀ + w₁ = 1) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hM : w₀ * L₀ + w₁ * L₁ ≠ 0) :
    (∀ p₀ p₁ : ℝ, (w₀ * L₀ / (w₀ * L₀ + w₁ * L₁) * p₀ + w₁ * L₁ / (w₀ * L₀ + w₁ * L₁) * p₁) -
        (w₀ * p₀ + w₁ * p₁) = (w₀ * L₀ / (w₀ * L₀ + w₁ * L₁) - w₀) * (p₀ - p₁)) ∧
      (w₀ * L₀ + w₁ * L₁) * |w₀ * L₀ / (w₀ * L₀ + w₁ * L₁) - w₀| = w₀ * w₁ * |L₀ - L₁| := by
  obtain rfl : w₁ = 1 - w₀ := by linarith
  have hpos : 0 < w₀ * L₀ + (1 - w₀) * L₁ := lt_of_le_of_ne (by positivity) (Ne.symm hM)
  refine ⟨fun p₀ p₁ => by field_simp; ring, ?_⟩
  rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, mul_sub, mul_div_cancel₀ _ hM,
    show w₀ * L₀ - (w₀ * L₀ + (1 - w₀) * L₁) * w₀ = w₀ * (1 - w₀) * (L₀ - L₁) by ring, abs_mul,
    abs_of_nonneg (mul_nonneg hw₀ hw₁)]

-- The probability of a history under the mixture per episode, times the `L¹` distance between the
-- action laws of the mixture per episode and of the average per step after it, is at most `w₀ w₁`
-- times the difference of the probabilities of the history under the two policies, times the `L¹`
-- distance between their action laws after it.
private theorem law_mul_sum_abs_le (w : PMF (Fin 2)) (π : Fin 2 → HistoryPolicy available)
    (t : ℕ) (x : History S A t) :
    (law M hM (perEpisode w π) s₀ t x).toReal *
        ∑ a, |((perEpisode w π).actionLaw t x a).toReal - ((perStep w π).actionLaw t x a).toReal|
      ≤ (w 0).toReal * (w 1).toReal *
        |(law M hM (π 0) s₀ t x).toReal - (law M hM (π 1) s₀ t x).toReal| *
        ∑ a, |((π 0).actionLaw t x a).toReal - ((π 1).actionLaw t x a).toReal| := by
  obtain ⟨hlaw, -, hact⟩ := law_perEpisode M hM s₀ w π
  have hw : (w 0).toReal + (w 1).toReal = 1 := by
    rw [← Fin.sum_univ_two (fun i => (w i).toReal), sum_toReal_eq_one]
  have hlaw' : (law M hM (perEpisode w π) s₀ t x).toReal = (w 0).toReal *
      (law M hM (π 0) s₀ t x).toReal + (w 1).toReal * (law M hM (π 1) s₀ t x).toReal := by
    rw [hlaw, Fin.sum_univ_two]
  by_cases hM0 : (law M hM (perEpisode w π) s₀ t x).toReal = 0
  · rw [hM0, zero_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (abs_nonneg _)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · have hne : ∑ i, (w i).toReal * (law M hM (π i) s₀ t x).toReal ≠ 0 := by
      rwa [← hlaw]
    have hM' : (w 0).toReal * (law M hM (π 0) s₀ t x).toReal +
        (w 1).toReal * (law M hM (π 1) s₀ t x).toReal ≠ 0 := by rwa [← hlaw']
    obtain ⟨h1, h2⟩ := two_weights hw ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg hM'
    have hdiff : ∀ a, ((perEpisode w π).actionLaw t x a).toReal -
        ((perStep w π).actionLaw t x a).toReal =
        ((w 0).toReal * (law M hM (π 0) s₀ t x).toReal /
            ((w 0).toReal * (law M hM (π 0) s₀ t x).toReal +
              (w 1).toReal * (law M hM (π 1) s₀ t x).toReal) - (w 0).toReal) *
          (((π 0).actionLaw t x a).toReal - ((π 1).actionLaw t x a).toReal) := by
      intro a
      rw [hact t x hne a, Fin.sum_univ_two, Fin.sum_univ_two]
      change _ - ((w.bind fun i => (π i).actionLaw t x) a).toReal = _
      rw [PMF.toReal_bind_apply_of_fintype, Fin.sum_univ_two]
      exact h1 _ _
    simp only [hdiff, abs_mul, ← Finset.mul_sum]
    rw [← mul_assoc, hlaw', h2]

/-- **For two policies whose action laws are within $\delta$ in total variation at every history and
a reward of the episode in $[0, 1]$, averaging at every step with weights $p$ and $1 - p$ changes
the mean of the two values by at most $p(1 - p)H(H - 1)\delta^2$ over $H$ steps.** Let a finite
Markov decision process have transition probabilities $P(s, a, s')$, nonnegative and summing to $1$
over $s'$, and an initial state $s_0$. A policy chooses the law of each action from the earlier
states and actions and the current state; the law of the histories of $t$ steps under a policy $\pi$
is $P_\pi^t$, and for a reward $R$ of the histories of $H$ steps its value is
$V_\pi = \sum_h P_\pi^H(h)\, R(h)$. Let $\pi_0$ and $\pi_1$ be two policies, with the same available
actions in each state, such that after every history the total variation between their action laws,
half the sum of the absolute differences of the probabilities, is at most $\delta$. For a
probability law $(p, 1 - p)$, the average per step takes the action $a$ after $h$ with the
probability $p\, \pi_0(a \mid h) + (1 - p)\, \pi_1(a \mid h)$. If $0 \le R \le 1$, then its value
$\bar V$ satisfies

$$|\bar V - (p V_{\pi_0} + (1 - p) V_{\pi_1})| \le p (1 - p) H (H - 1) \delta^2.$$

Source: derived here. Per-step mixtures of two policies are the conservative policy updates of S.
Kakade and J. Langford, *Approximately Optimal Approximate Reinforcement Learning*, International
Conference on Machine Learning, 2002, equation (4.1), whose improvement in a discounted process is
bounded in their Theorem 4.1 (not read; unverified). -/
theorem episodeValue_perStep_close (w : PMF (Fin 2)) (π : Fin 2 → HistoryPolicy available)
    {δ : ℝ} (hδ : ∀ t h, tvDist (fun a => ((π 0).actionLaw t h a).toReal)
      (fun a => ((π 1).actionLaw t h a).toReal) ≤ δ)
    (H : ℕ) (R : History S A H → ℝ) (hR : ∀ h, 0 ≤ R h ∧ R h ≤ 1) :
    |episodeValue M hM s₀ (perStep w π) H R -
        ∑ i, (w i).toReal * episodeValue M hM s₀ (π i) H R| ≤
      (w 0).toReal * (w 1).toReal * H * (H - 1) * δ ^ 2 := by
  set B := perEpisode w π
  set Av := perStep w π
  set p := (w 0).toReal * (w 1).toReal
  have hp : 0 ≤ p := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  -- the distance between the two action laws, as a sum
  have hd : ∀ t h, ∑ a, |((π 0).actionLaw t h a).toReal - ((π 1).actionLaw t h a).toReal| ≤
      2 * δ := fun t h => by
    have := hδ t h
    rw [tvDist] at this
    linarith
  have hδ0 : 0 ≤ δ := by
    have := hd 0 s₀
    linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) =>
      abs_nonneg (((π 0).actionLaw 0 s₀ a).toReal - ((π 1).actionLaw 0 s₀ a).toReal)]
  -- the laws of the two policies after `u` steps are within `2 δ u`
  have hlaws : ∀ u, ∑ x : History S A u,
      |(law M hM (π 0) s₀ u x).toReal - (law M hM (π 1) s₀ u x).toReal| ≤ 2 * δ * u := by
    intro u
    refine (sum_abs_law_sub_le M hM s₀ (π 0) (π 1) u).trans ?_
    calc ∑ v ∈ Finset.range u, ∑ y : History S A v, (law M hM (π 0) s₀ v y).toReal *
          ∑ a, |((π 0).actionLaw v y a).toReal - ((π 1).actionLaw v y a).toReal|
        ≤ ∑ v ∈ Finset.range u, ∑ y : History S A v, (law M hM (π 0) s₀ v y).toReal * (2 * δ) :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hd v y) ENNReal.toReal_nonneg
      _ = 2 * δ * u := by
          simp only [← Finset.sum_mul, sum_toReal_eq_one, one_mul, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
          ring
  -- the sum of the first `H` integers
  have hsum : ∀ n : ℕ, ∑ u ∈ Finset.range n, (u : ℝ) * 2 = n * (n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [← (law_perEpisode M hM s₀ w π).2.1 H R, abs_sub_comm]
  calc |episodeValue M hM s₀ B H R - episodeValue M hM s₀ Av H R|
      ≤ 1 / 2 * ∑ h : History S A H,
          |(law M hM B s₀ H h).toReal - (law M hM Av s₀ H h).toReal| :=
        abs_sum_mul_sub_le _ _ R (by rw [sum_toReal_eq_one, sum_toReal_eq_one]) hR
    _ ≤ 1 / 2 * ∑ u ∈ Finset.range H, ∑ x : History S A u, (law M hM B s₀ u x).toReal *
          ∑ a, |(B.actionLaw u x a).toReal - (Av.actionLaw u x a).toReal| :=
        mul_le_mul_of_nonneg_left (sum_abs_law_sub_le M hM s₀ B Av H) (by norm_num)
    _ ≤ 1 / 2 * ∑ u ∈ Finset.range H, ∑ x : History S A u, p *
          |(law M hM (π 0) s₀ u x).toReal - (law M hM (π 1) s₀ u x).toReal| * (2 * δ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => Finset.sum_le_sum
          fun x _ => (law_mul_sum_abs_le M hM s₀ w π u x).trans ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left (hd u x) (mul_nonneg hp (abs_nonneg _))
    _ = p * δ * ∑ u ∈ Finset.range H, ∑ x : History S A u,
          |(law M hM (π 0) s₀ u x).toReal - (law M hM (π 1) s₀ u x).toReal| := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => by ring
    _ ≤ p * δ * ∑ u ∈ Finset.range H, 2 * δ * u :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hlaws u) (mul_nonneg hp hδ0)
    _ = p * H * (H - 1) * δ ^ 2 := by
        rw [show p * (H : ℝ) * (H - 1) * δ ^ 2 = p * δ ^ 2 * (H * (H - 1)) by ring, ← hsum H,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring

/-! ### Two constant policies -/

/-- **Process with one state and two actions.** The Markov decision process with a single state and
two actions, with reward $0$ and transition probability $1$ to the single state.

Source: introduced here. -/
def twoActions : MDP Unit (Fin 2) ℝ where
  reward _ _ := 0
  prob _ _ _ := 1

/-- **The transitions of the process with one state and two actions are probabilities.** In the
Markov decision process with a single state and two actions, the transition probabilities are
nonnegative and sum to $1$.

Source: derived here. -/
theorem twoActions_stochastic : twoActions.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [twoActions]⟩

/-- **All the actions of a history equal one action.** For the process with one state and two
actions, a history of $t$ steps and an action $b$, every action of the history is $b$; this holds
for $t = 0$.

Source: introduced here. -/
def AllAre (b : Fin 2) : (t : ℕ) → History Unit (Fin 2) t → Prop
  | 0, _ => True
  | t + 1, h => AllAre b t h.1 ∧ h.2.1 = b

open Classical in
/-- **Reward for equal actions.** For a history of $t$ steps of the process with one state and two
actions, the reward is $1$ when all its actions are equal and $0$ otherwise; it is $1$ for $t = 0$.

Source: introduced here. -/
noncomputable def sameReward (t : ℕ) (h : History Unit (Fin 2) t) : ℝ :=
  if AllAre 0 t h ∨ AllAre 1 t h then 1 else 0

/-- **Policy that always takes one action.** For the process with one state and two actions and an
action $b$, the policy that takes $b$ after every history.

Source: introduced here. -/
noncomputable def always (b : Fin 2) : HistoryPolicy (fun _ : Unit => (Set.univ : Set (Fin 2))) :=
  ofStationary fun _ => b

open Classical in
-- Under a policy that draws every action from the same law `q`, all the actions of a history of
-- `t` steps are `c` with probability `q(c)^t`.
private theorem sum_law_allAre (π : HistoryPolicy (fun _ : Unit => (Set.univ : Set (Fin 2))))
    (q : PMF (Fin 2)) (hπ : ∀ t h, π.actionLaw t h = q) (c : Fin 2) :
    ∀ t, ∑ h : History Unit (Fin 2) t, (law twoActions twoActions_stochastic π () t h).toReal *
      (if AllAre c t h then 1 else 0) = (q c).toReal ^ t
  | 0 => by
    have h0 := law_zero_toReal twoActions twoActions_stochastic () π
    simp [AllAre, h0]
  | t + 1 => by
    have e : ∀ p : History Unit (Fin 2) (t + 1), (if AllAre c (t + 1) p then (1 : ℝ) else 0) =
        (fun x a (_ : Unit) => if AllAre c t x ∧ a = c then (1 : ℝ) else 0) p.1 p.2.1 p.2.2 := by
      rintro ⟨x, a, s⟩
      by_cases h1 : AllAre c t x <;> by_cases h2 : a = c <;> simp [AllAre, h1, h2]
    rw [Finset.sum_congr rfl fun p _ => by rw [e p]]
    change ∑ p : History Unit (Fin 2) t × (Fin 2 × Unit),
      (law twoActions twoActions_stochastic π () (t + 1) p).toReal * _ = _
    rw [sum_law_succ_mul twoActions twoActions_stochastic π () t
      (fun x a _ => if AllAre c t x ∧ a = c then 1 else 0), pow_succ,
      ← sum_law_allAre π q hπ c t, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hπ]
    by_cases hx : AllAre c t x
    · simp [hx, twoActions]
    · simp [hx]

/-- **Averaging at every step, with equal weights, the policies that always take the first and
always the second of two actions gives $2^{1 - H}$ when the reward is $1$ for $H \ge 1$ equal
actions, where both have value $1$, and $1 - 2^{1 - H}$ when it is $1$ for actions that are not all
equal, where both have value $0$.** Consider the Markov decision process with one state and two
actions, and the two policies that always take the first action and always the second. Their average
per step with equal weights takes each action with probability $1/2$ after every history; their
mixture per episode draws one of them with probability $1/2$ at the start and follows it. Let
$H \ge 1$ be the number of steps. Then:

1. after every history, the action laws of the two policies are at total variation $1$, half the
   sum of the absolute differences of the probabilities;
2. with the reward $1$ when the $H$ actions are all equal and $0$ otherwise, both policies have
   the value $1$, their mixture per episode $1$ and their average per step $2/2^H$;
3. with the reward $1$ when the $H$ actions are not all equal and $0$ otherwise, both policies
   have the value $0$, their mixture per episode $0$ and their average per step $1 - 2/2^H$.

Source: derived here. -/
theorem episodeValue_sameReward {H : ℕ} (hH : 1 ≤ H) :
    (∀ t h, tvDist (fun a => ((always 0).actionLaw t h a).toReal)
      (fun a => ((always 1).actionLaw t h a).toReal) = 1) ∧
    (∀ b, episodeValue twoActions twoActions_stochastic () (always b) H (sameReward H) = 1) ∧
    episodeValue twoActions twoActions_stochastic ()
      (perEpisode (PMF.uniformFintype (Fin 2)) always) H (sameReward H) = 1 ∧
    episodeValue twoActions twoActions_stochastic ()
      (perStep (PMF.uniformFintype (Fin 2)) always) H (sameReward H) = 2 / 2 ^ H ∧
    (∀ b, episodeValue twoActions twoActions_stochastic () (always b) H
      (fun h => 1 - sameReward H h) = 0) ∧
    episodeValue twoActions twoActions_stochastic ()
      (perEpisode (PMF.uniformFintype (Fin 2)) always) H (fun h => 1 - sameReward H h) = 0 ∧
    episodeValue twoActions twoActions_stochastic ()
      (perStep (PMF.uniformFintype (Fin 2)) always) H (fun h => 1 - sameReward H h) =
        1 - 2 / 2 ^ H := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, H = k + 1 := ⟨H - 1, by omega⟩
  -- the reward is the sum of the indicators of the two events, which are disjoint
  have hsame : ∀ h : History Unit (Fin 2) (k + 1), sameReward (k + 1) h =
      (if AllAre 0 (k + 1) h then 1 else 0) + (if AllAre 1 (k + 1) h then 1 else 0) := by
    rintro ⟨x, a, s⟩
    simp only [sameReward, AllAre]
    fin_cases a <;> simp
  -- the value of a policy that draws every action from `q`
  have hval : ∀ (π : HistoryPolicy (fun _ : Unit => (Set.univ : Set (Fin 2)))) (q : PMF (Fin 2)),
      (∀ t h, π.actionLaw t h = q) →
      episodeValue twoActions twoActions_stochastic () π (k + 1) (sameReward (k + 1)) =
        (q 0).toReal ^ (k + 1) + (q 1).toReal ^ (k + 1) := by
    intro π q hπ
    simp only [episodeValue, hsame, mul_add, Finset.sum_add_distrib]
    rw [sum_law_allAre π q hπ 0, sum_law_allAre π q hπ 1]
  have hone : ∀ π : HistoryPolicy (fun _ : Unit => (Set.univ : Set (Fin 2))),
      episodeValue twoActions twoActions_stochastic () π (k + 1)
        (fun h => 1 - sameReward (k + 1) h) =
      1 - episodeValue twoActions twoActions_stochastic () π (k + 1) (sameReward (k + 1)) := by
    intro π
    simp only [episodeValue, mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal_eq_one]
  have halways : ∀ b, episodeValue twoActions twoActions_stochastic () (always b) (k + 1)
      (sameReward (k + 1)) = 1 := by
    intro b
    rw [hval (always b) (PMF.pure b) fun _ _ => rfl]
    fin_cases b <;> simp
  have hstep : ∀ t h, (perStep (PMF.uniformFintype (Fin 2)) always).actionLaw t h =
      PMF.uniformFintype (Fin 2) := fun t h => PMF.bind_pure _
  have hu : ∀ a, ((PMF.uniformFintype (Fin 2)) a).toReal = 1 / 2 := fun a => by
    simp [PMF.uniformFintype_apply]
  have hepi := (law_perEpisode twoActions twoActions_stochastic () (PMF.uniformFintype (Fin 2))
    always).2.1 (k + 1)
  refine ⟨fun t h => ?_, halways, ?_, ?_, fun b => ?_, ?_, ?_⟩
  · simp [tvDist, always, ofStationary, Fin.sum_univ_two]
    norm_num
  · rw [hepi, Fin.sum_univ_two, halways, halways]
    norm_num
  · rw [hval _ _ hstep, hu, hu, div_pow, one_pow]
    ring
  · rw [hone, halways, sub_self]
  · rw [hepi, Fin.sum_univ_two, hone, hone, halways, halways]
    norm_num
  · rw [hone, hval _ _ hstep, hu, hu, div_pow, one_pow]
    ring

end Cslib.Algorithms.Lean.MarkovDecision.MixtureOfPolicies
