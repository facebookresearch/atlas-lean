/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.PartiallyObservable
public import CSLibExt.Algorithms.Lean.MDP.FiniteHorizon
public import Mathlib.Algebra.Order.GroupWithZero.Finset
public import Mathlib.Data.Matrix.Mul

/-!
# Values of a partially observable process with noisier sensors

An agent sees the state of its environment only through a sensor. If the sensor is replaced by a
noisier one, whose reading is the old reading passed through some noise, can the agent do better?
And how do the two extremes compare, a perfect sensor and no sensor at all? This page answers these
questions for the values computed by backward induction on beliefs.

Let $S$, $A$ and $O$ be finite sets of states, actions and observations, with $A$ nonempty, with
rewards $r(s, a)$, transition weights $P(s, a, s')$, observation weights $Z(a, s', o)$ (the weight
of the observation $o$ after the action $a$ led to the state $s'$) and a discount factor $\gamma$.
For an unnormalized belief $b : S \to \mathbb{R}$ let $\rho(b, a) = \sum_s b(s) r(s, a)$,
$b_{a,o}(s') = \sum_s b(s) P(s, a, s') Z(a, s', o)$, $V_0 = 0$ and
$V_{n+1}(b) = \max_a [\rho(b, a) + \gamma \sum_o V_n(b_{a,o})]$. A noisier sensor has the
observation weights $Z'(a, s', w) = \sum_o Z(a, s', o) G(a, o, w)$ for weights $G \ge 0$ with
$\sum_w G(a, o, w) = 1$; its values are $V'_n$.

* `value_garble_le`: when $\gamma \ge 0$, $V'_n(b) \le V_n(b)$ for every $n$ and every $b$.
* `value_blind`, `value_blind_le`: with a single observation of weight one and $\gamma \ge 0$,
  $V_n(b)$ is the largest total reward of a fixed sequence of $n$ actions; it is at most the value
  with the sensor $Z$ when the observation weights sum to one.
* `value_perfect_single`, `value_perfect_succ`, `le_value_perfect`: with the perfect sensor, whose
  observation is the new state, and $P \ge 0$, the value at the point mass of $s$ is the value
  $V^*_n(s)$ of backward induction with observed states (the optimal $n$-step value of the Markov
  decision process when $\gamma \ge 0$ and the transition weights are probabilities), and for
  $b \ge 0$ $V_{n+1}(b) = \max_a \sum_s b(s) (r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*_n(s'))$:
  the first action is chosen from $b$ alone. When the observation weights $Z$ are nonnegative and
  sum to one and $\gamma \ge 0$, the value with $Z$ is at most the value with the perfect sensor.

The values here are defined by backward induction on beliefs. Their identification with the best
expected total reward over policies that see past actions and observations is not proved on this
page.

## Implementation notes

The belief after a noisier observation is the combination $b'_{a,w} = \sum_o G(a, o, w) b_{a,o}$ of
the beliefs after the observations of the sensor; the comparison then follows by induction from the
inequality $V_n(\sum_q c_q b_q) \le \sum_q c_q V_n(b_q)$ for $c_q \ge 0$ and $\gamma \ge 0$: the
values are convex and positively homogeneous functions of the belief, with no condition on the
signs of the beliefs, of the transition weights or of the observation weights. A sensor whose
weights are nonnegative and sum to one is the perfect sensor followed by the noise
$G(a, s', o) = Z(a, s', o)$, and the single observation of weight one is any sensor whose weights
sum to one, followed by the noise $1$.

## References

* D. Blackwell, *Equivalent comparisons of experiments*, Annals of Mathematical Statistics 24, 1953
  (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.NoisierObservations

open Finset

variable {S A O W : Type*} [Fintype S] [Fintype A] [Nonempty A] [Fintype O] [Fintype W]

-- The unnormalized belief after action `a` and observation `o`:
-- `s' ↦ ∑ s, b s * P(s' | s, a) * obs a s' o`.
@[nolint docBlame]
noncomputable def beliefStep (M : POMDP S A O ℝ) (b : S → ℝ) (a : A) (o : O) : S → ℝ :=
  fun s' => ∑ s, b s * M.prob s a s' * M.obs a s' o

omit [Nonempty A] in
-- The rewards of the action `a` weighted by the belief `b`: `∑ s, b s * r(s, a)`.
@[nolint docBlame]
noncomputable def beliefReward (M : MDP S A ℝ) (b : S → ℝ) (a : A) : ℝ :=
  b ⬝ᵥ fun s => M.reward s a

-- The value of the horizon `n` on beliefs, by backward induction.
@[nolint docBlame]
noncomputable def value (M : POMDP S A O ℝ) (γ : ℝ) : ℕ → (S → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, b => univ.sup' univ_nonempty fun a =>
      beliefReward M.toMDP b a + γ * ∑ o, value M γ n (beliefStep M b a o)

-- The sensor of `M` followed by the noise `G`: after the observation `o` of `M`, the
-- observation `w` is emitted with probability `G a o w`.
@[nolint docBlame]
def garble (M : POMDP S A O ℝ) (G : A → O → W → ℝ) : POMDP S A W ℝ :=
  { toMDP := M.toMDP, obs := fun a s' w => ∑ o, M.obs a s' o * G a o w }

-- No sensor: a single observation, emitted with probability one.
@[nolint docBlame]
def blind (M : MDP S A ℝ) : POMDP S A PUnit ℝ :=
  { toMDP := M, obs := fun _ _ _ => 1 }

-- A perfect sensor: the observation is the new state.
@[nolint docBlame]
def perfect [DecidableEq S] (M : MDP S A ℝ) : POMDP S A S ℝ :=
  { toMDP := M, obs := fun _ s' o => if o = s' then 1 else 0 }

omit [Nonempty A] in
-- The belief after action `a`, without observation.
@[nolint docBlame]
noncomputable def push (M : MDP S A ℝ) (b : S → ℝ) (a : A) : S → ℝ :=
  fun s' => ∑ s, b s * M.prob s a s'

omit [Nonempty A] in
-- The total reward of a fixed sequence of actions from the belief `b`.
@[nolint docBlame]
noncomputable def openLoopValue (M : MDP S A ℝ) (γ : ℝ) :
    (n : ℕ) → (Fin n → A) → (S → ℝ) → ℝ
  | 0, _, _ => 0
  | n + 1, as, b =>
    beliefReward M b (as 0) + γ * openLoopValue M γ n (Fin.tail as) (push M b (as 0))

/-! ### Homogeneity and convexity -/

omit [Fintype A] [Nonempty A] in
-- The weighted reward is linear in the belief: scaling.
private lemma beliefReward_smul (M : MDP S A ℝ) (c : ℝ) (b : S → ℝ) (a : A) :
    beliefReward M (c • b) a = c * beliefReward M b a :=
  smul_dotProduct c b _

omit [Fintype A] [Nonempty A] in
-- The weighted reward is linear in the belief: addition.
private lemma beliefReward_add (M : MDP S A ℝ) (b b' : S → ℝ) (a : A) :
    beliefReward M (b + b') a = beliefReward M b a + beliefReward M b' a :=
  add_dotProduct b b' _

omit [Fintype A] [Nonempty A] [Fintype O] in
-- The belief step is linear in the belief: scaling.
private lemma beliefStep_smul (M : POMDP S A O ℝ) (c : ℝ) (b : S → ℝ) (a : A) (o : O) :
    beliefStep M (c • b) a o = c • beliefStep M b a o := by
  funext s'
  simp only [beliefStep, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun s _ => by ring

omit [Fintype A] [Nonempty A] [Fintype O] in
-- The belief step is linear in the belief: addition.
private lemma beliefStep_add (M : POMDP S A O ℝ) (b b' : S → ℝ) (a : A) (o : O) :
    beliefStep M (b + b') a o = beliefStep M b a o + beliefStep M b' a o := by
  funext s'
  simp only [beliefStep, Pi.add_apply, add_mul, sum_add_distrib]

-- The values are positively homogeneous: `V_n(c b) = c V_n(b)` for `c ≥ 0`.
private lemma value_smul (M : POMDP S A O ℝ) (γ : ℝ) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (b : S → ℝ) :
    value M γ n (c • b) = c * value M γ n b := by
  induction n generalizing b with
  | zero => simp [value]
  | succ n ih =>
    simp only [value, beliefReward_smul, beliefStep_smul, ih]
    rw [mul₀_sup' hc]
    refine sup'_congr univ_nonempty rfl fun a _ => ?_
    rw [← mul_sum]
    ring

-- The values are subadditive when `γ ≥ 0`: `V_n(b + b') ≤ V_n(b) + V_n(b')`.
private lemma value_add_le (M : POMDP S A O ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (b b' : S → ℝ) :
    value M γ n (b + b') ≤ value M γ n b + value M γ n b' := by
  induction n generalizing b b' with
  | zero => simp [value]
  | succ n ih =>
    simp only [value]
    refine sup'_le _ _ fun a _ => ?_
    have h1 : beliefReward M.toMDP b a + γ * ∑ o, value M γ n (beliefStep M b a o) ≤
        univ.sup' univ_nonempty fun a =>
          beliefReward M.toMDP b a + γ * ∑ o, value M γ n (beliefStep M b a o) :=
      le_sup' (fun a => beliefReward M.toMDP b a + γ * ∑ o, value M γ n (beliefStep M b a o))
        (mem_univ a)
    have h2 : beliefReward M.toMDP b' a + γ * ∑ o, value M γ n (beliefStep M b' a o) ≤
        univ.sup' univ_nonempty fun a =>
          beliefReward M.toMDP b' a + γ * ∑ o, value M γ n (beliefStep M b' a o) :=
      le_sup' (fun a => beliefReward M.toMDP b' a + γ * ∑ o, value M γ n (beliefStep M b' a o))
        (mem_univ a)
    have h3 : ∑ o, value M γ n (beliefStep M (b + b') a o) ≤
        ∑ o, value M γ n (beliefStep M b a o) + ∑ o, value M γ n (beliefStep M b' a o) := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun o _ => by rw [beliefStep_add]; exact ih _ _
    rw [beliefReward_add]
    nlinarith

-- The two together: `V_n(∑_q c_q b_q) ≤ ∑_q c_q V_n(b_q)` for `c_q ≥ 0`, when `γ ≥ 0`.
private lemma value_sum_le (M : POMDP S A O ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) {ι : Type*}
    (t : Finset ι) {c : ι → ℝ} (hc : ∀ q ∈ t, 0 ≤ c q) (b : ι → S → ℝ) :
    value M γ n (∑ q ∈ t, c q • b q) ≤ ∑ q ∈ t, c q * value M γ n (b q) := by
  have h0 : value M γ n 0 ≤ 0 := by
    have h := value_smul M γ n (le_refl (0 : ℝ)) 0
    simp only [zero_smul, zero_mul] at h
    exact h.le
  refine (le_sum_of_subadditive (value M γ n) h0 (value_add_le M hγ n) t
    fun q => c q • b q).trans ?_
  exact (sum_congr rfl fun q hq => value_smul M γ n (hc q hq) (b q)).le

/-! ### A sensor followed by a noise -/

omit [Fintype A] [Nonempty A] [Fintype W] in
-- The belief step of the garbled sensor is a combination of the belief steps of the sensor.
private lemma beliefStep_garble (M : POMDP S A O ℝ) (G : A → O → W → ℝ) (b : S → ℝ) (a : A)
    (w : W) : beliefStep (garble M G) b a w = ∑ o, G a o w • beliefStep M b a o := by
  funext s'
  simp only [beliefStep, garble, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun o _ => ?_
  ring

/-- **$V'_n(b) \le V_n(b)$ for the sensor followed by a noise, when $\gamma \ge 0$.** Let $S$, $A$
and $O$ be finite sets of states, actions and observations, with $A$ nonempty, and let $r(s, a)$,
$P(s, a, s')$ and $Z(a, s', o)$ be real rewards, transition weights and observation weights, and
$\gamma$ a real number. For $b : S \to \mathbb{R}$, an unnormalized belief, let $\rho(b, a) = \sum_s
b(s) r(s, a)$, $b_{a,o}(s') = \sum_s b(s) P(s, a, s') Z(a, s', o)$, $V_0(b) = 0$ and $V_{n+1}(b) =
\max_a \bigl[\rho(b, a) + \gamma \sum_o V_n(b_{a,o})\bigr]$. Let $W$ be a finite set and $G(a, o, w)
\ge 0$ weights with $\sum_w G(a, o, w) = 1$ for all $a$ and $o$, and let $V'_n$ be defined in the
same way with the observations $W$ and the observation weights $Z'(a, s', w) = \sum_o Z(a, s', o)
G(a, o, w)$. If $\gamma \ge 0$, then $V'_n(b) \le V_n(b)$ for every natural number $n$ and every
$b$.

Source: derived here. Background: D. Blackwell, *Equivalent comparisons of experiments*, Annals of
Mathematical Statistics 24, 1953 (not read; unverified). -/
theorem value_garble_le (M : POMDP S A O ℝ) {G : A → O → W → ℝ} (hG0 : ∀ a o w, 0 ≤ G a o w)
    (hG1 : ∀ a o, ∑ w, G a o w = 1) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (b : S → ℝ) :
    value (garble M G) γ n b ≤ value M γ n b := by
  induction n generalizing b with
  | zero => simp [value]
  | succ n ih =>
    simp only [value]
    refine sup'_le _ _ fun a _ => le_trans ?_ (le_sup' _ (mem_univ a))
    have hsum : ∑ w, value (garble M G) γ n (beliefStep (garble M G) b a w) ≤
        ∑ o, value M γ n (beliefStep M b a o) := by
      calc ∑ w, value (garble M G) γ n (beliefStep (garble M G) b a w)
          ≤ ∑ w, ∑ o, G a o w * value M γ n (beliefStep M b a o) := by
            refine sum_le_sum fun w _ => ?_
            refine (ih _).trans ?_
            rw [beliefStep_garble]
            exact value_sum_le M hγ n univ (fun o _ => hG0 a o w) _
        _ = ∑ o, value M γ n (beliefStep M b a o) := by
            rw [sum_comm]
            refine sum_congr rfl fun o _ => ?_
            rw [← sum_mul, hG1 a o, one_mul]
    have hr : beliefReward (garble M G).toMDP b a = beliefReward M.toMDP b a := rfl
    rw [hr]
    nlinarith

/-! ### No sensor -/

omit [Fintype A] [Nonempty A] in
-- With no sensor, the belief step is the belief after the action.
private lemma beliefStep_blind (M : MDP S A ℝ) (b : S → ℝ) (a : A) (u : PUnit) :
    beliefStep (blind M) b a u = push M b a := by
  funext s'
  simp [beliefStep, blind, push]

/-- **With a single observation of weight one, $V_n(b)$ is the largest total reward of a fixed
sequence of $n$ actions, when $\gamma \ge 0$.** Let $S$ and $A$ be finite sets of states and
actions, with $A$ nonempty, let $r(s, a)$ and $P(s, a, s')$ be real rewards and transition weights,
and $\gamma$ a real number. For $b : S \to \mathbb{R}$ let $\rho(b, a) = \sum_s b(s) r(s, a)$. With
a single observation of weight one, $V_0 = 0$ and
$V_{n+1}(b) = \max_a [\rho(b, a) + \gamma V_n(b P_a)]$, where
$(b P_a)(s') = \sum_s b(s) P(s, a, s')$. For a sequence of actions $a_0, \dots, a_{n-1}$ let
$L(b; a_0, \dots, a_{n-1})$ be its total reward from $b$: $0$ for $n = 0$, and
$L(b; a_0, \dots, a_{n-1}) = \rho(b, a_0) + \gamma\, L(b P_{a_0}; a_1, \dots, a_{n-1})$ otherwise.
If $\gamma \ge 0$, then $V_n(b)$ is the largest $L(b; a_0, \dots, a_{n-1})$ over all sequences of
$n$ actions, for every natural number $n$ and every $b$.

Source: derived here. Background: D. Blackwell, *Equivalent comparisons of experiments*, Annals of
Mathematical Statistics 24, 1953 (not read; unverified). -/
theorem value_blind (M : MDP S A ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (b : S → ℝ) :
    value (blind M) γ n b =
      univ.sup' univ_nonempty fun as : Fin n → A => openLoopValue M γ n as b := by
  induction n generalizing b with
  | zero => simp [value, openLoopValue]
  | succ n ih =>
    simp only [value, beliefStep_blind, Fintype.sum_unique, ih]
    apply le_antisymm
    · refine sup'_le _ _ fun a _ => ?_
      obtain ⟨as, -, has⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin n → A))
        (fun as => openLoopValue M γ n as (push M b a))
      rw [has]
      refine le_trans (le_of_eq ?_) (le_sup' _ (mem_univ (Fin.cons a as : Fin (n + 1) → A)))
      simp [openLoopValue, blind]
    · refine sup'_le _ _ fun as _ => ?_
      refine le_trans ?_ (le_sup' _ (mem_univ (as 0)))
      simp only [openLoopValue, blind]
      have := le_sup' (fun as' : Fin n → A => openLoopValue M γ n as' (push M b (as 0)))
        (mem_univ (Fin.tail as))
      nlinarith

/-- **No sensor is at most as good as a sensor whose observation weights sum to one, when $\gamma
\ge 0$.** Let $S$, $A$ and $O$ be finite sets of states, actions and observations, with $A$
nonempty, and let $r(s, a)$, $P(s, a, s')$ and $Z(a, s', o)$ be real rewards, transition weights and
observation weights, and $\gamma$ a real number. For $b : S \to \mathbb{R}$, an unnormalized belief,
let $\rho(b, a) = \sum_s b(s) r(s, a)$, $b_{a,o}(s') = \sum_s b(s) P(s, a, s') Z(a, s', o)$,
$V_0(b) = 0$ and $V_{n+1}(b) = \max_a \bigl[\rho(b, a) + \gamma \sum_o V_n(b_{a,o})\bigr]$. Let
$V^0_n$ be defined in the same way with a single observation of weight one. If $\sum_o Z(a, s', o) =
1$ for all $a$ and $s'$ and $\gamma \ge 0$, then $V^0_n(b) \le V_n(b)$ for every natural number $n$
and every $b$.

Source: derived here. Background: D. Blackwell, *Equivalent comparisons of experiments*, Annals of
Mathematical Statistics 24, 1953 (not read; unverified). -/
theorem value_blind_le (M : POMDP S A O ℝ) (hobs : ∀ a s', ∑ o, M.obs a s' o = 1) {γ : ℝ}
    (hγ : 0 ≤ γ) (n : ℕ) (b : S → ℝ) : value (blind M.toMDP) γ n b ≤ value M γ n b := by
  have h : garble M (fun _ _ _ => (1 : ℝ)) = blind M.toMDP := by
    simp only [garble, blind, mul_one, hobs]
  rw [← h]
  exact value_garble_le M (fun _ _ _ => zero_le_one) (fun _ _ => by simp) hγ n b

/-! ### A perfect sensor -/

omit [Fintype A] [Nonempty A] in
-- With a perfect sensor, the belief step at the observation `o` is the mass that the belief after
-- the action gives `o`, placed on `o`.
private lemma beliefStep_perfect [DecidableEq S] (M : MDP S A ℝ) (b : S → ℝ) (a : A) (o : S) :
    beliefStep (perfect M) b a o = push M b a o • Pi.single o 1 := by
  funext s'
  simp only [beliefStep, perfect, push, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h : s' = o
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- **With the perfect sensor, the value at the point mass of $s$ is the value $V^*_n(s)$ of
backward induction with observed states, when $P \ge 0$.** Let $S$ and $A$ be finite sets of states
and actions, with $A$ nonempty, let $r(s, a)$ and $P(s, a, s')$ be real rewards and transition
weights, and $\gamma$ a real number. For $b : S \to \mathbb{R}$ let
$\rho(b, a) = \sum_s b(s) r(s, a)$. The perfect sensor has the observations $S$ and the observation
weights $Z(a, s', o) = 1$ if $o = s'$ and $0$ otherwise; $V_n$ denotes its values:
$b_{a,o}(s') = \sum_s b(s) P(s, a, s') Z(a, s', o)$, $V_0 = 0$ and
$V_{n+1}(b) = \max_a [\rho(b, a) + \gamma \sum_o V_n(b_{a,o})]$. Let $V^*_0 = 0$ and
$V^*_{n+1}(s) = \max_a [r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*_n(s')]$ be the values of
backward induction when the states are observed. If $P(s, a, s') \ge 0$ for all $s$, $a$, $s'$,
then for every natural number $n$ and every state $s$, $V_n(\delta_s) = V^*_n(s)$, where $\delta_s$
is $1$ at $s$ and $0$ elsewhere.

Source: derived here. Background: D. Blackwell, *Equivalent comparisons of experiments*, Annals of
Mathematical Statistics 24, 1953 (not read; unverified). -/
theorem value_perfect_single [DecidableEq S] (M : MDP S A ℝ) (hP : ∀ s a s', 0 ≤ M.prob s a s')
    (γ : ℝ) (n : ℕ) (s : S) :
    value (perfect M) γ n (Pi.single s 1) = FiniteHorizon.finiteHorizonValue M γ n s := by
  induction n generalizing s with
  | zero => simp [value, FiniteHorizon.finiteHorizonValue_zero]
  | succ n ih =>
    rw [FiniteHorizon.finiteHorizonValue_succ]
    simp only [value, beliefStep_perfect]
    refine sup'_congr univ_nonempty rfl fun a _ => ?_
    have hpush : ∀ o, push M (Pi.single s 1) a o = M.prob s a o := by
      intro o
      simp [push, Pi.single_apply]
    have hrew : ∀ o, value (perfect M) γ n (push M (Pi.single s 1) a o • Pi.single o 1) =
        M.prob s a o * FiniteHorizon.finiteHorizonValue M γ n o := by
      intro o
      rw [hpush, value_smul _ γ n (hP s a o), ih]
    simp only [hrew]
    simp [beliefReward, dotProduct, perfect, qValue, Pi.single_apply]

/-- **With the perfect sensor,
$V_{n+1}(b) = \max_a \sum_s b(s) \bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*_n(s')\bigr)$ for
$b \ge 0$, when $P \ge 0$.** Let $S$ and $A$ be finite sets of states and actions, with $A$
nonempty, let $r(s, a)$ and $P(s, a, s')$ be real rewards and transition weights, and $\gamma$ a
real number. For $b : S \to \mathbb{R}$ let $\rho(b, a) = \sum_s b(s) r(s, a)$. The perfect sensor
has the observations $S$ and the observation weights $Z(a, s', o) = 1$ if $o = s'$ and $0$
otherwise; $V_n$ denotes its values: $b_{a,o}(s') = \sum_s b(s) P(s, a, s') Z(a, s', o)$, $V_0 = 0$
and $V_{n+1}(b) = \max_a [\rho(b, a) + \gamma \sum_o V_n(b_{a,o})]$. Let $V^*_0 = 0$ and
$V^*_{n+1}(s) = \max_a [r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*_n(s')]$ be the values of
backward induction when the states are observed. If $P(s, a, s') \ge 0$ for all $s$, $a$, $s'$ and
$b(s) \ge 0$ for every $s$, then for every natural number $n$
$$V_{n+1}(b) = \max_a \sum_s b(s) \Bigl(r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*_n(s')\Bigr).$$

Source: derived here. Background: D. Blackwell, *Equivalent comparisons of experiments*, Annals of
Mathematical Statistics 24, 1953 (not read; unverified). -/
theorem value_perfect_succ [DecidableEq S] (M : MDP S A ℝ) (hP : ∀ s a s', 0 ≤ M.prob s a s')
    (γ : ℝ) (n : ℕ) {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) :
    value (perfect M) γ (n + 1) b = univ.sup' univ_nonempty fun a =>
      ∑ s, b s * qValue M γ (FiniteHorizon.finiteHorizonValue M γ n) s a := by
  simp only [value, beliefStep_perfect]
  refine sup'_congr univ_nonempty rfl fun a _ => ?_
  have hrew : ∀ o, value (perfect M) γ n (push M b a o • Pi.single o 1) =
      push M b a o * FiniteHorizon.finiteHorizonValue M γ n o := by
    intro o
    have hm : 0 ≤ push M b a o := sum_nonneg fun s _ => mul_nonneg (hb s) (hP s a o)
    rw [value_smul _ γ n hm, value_perfect_single M hP]
  rw [sum_congr rfl fun o _ => hrew o]
  simp only [beliefReward, dotProduct, perfect, qValue, push, sum_mul, mul_sum, mul_add,
    sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun o _ => ?_
  ring

/-- **A sensor whose observation weights are nonnegative and sum to one is at most as good as the
perfect sensor, when $\gamma \ge 0$.** Let $S$, $A$ and $O$ be finite sets of states, actions and
observations, with $A$ nonempty, and let $r(s, a)$, $P(s, a, s')$ and $Z(a, s', o)$ be real rewards,
transition weights and observation weights, and $\gamma$ a real number. For $b : S \to \mathbb{R}$,
an unnormalized belief, let $\rho(b, a) = \sum_s b(s) r(s, a)$, $b_{a,o}(s') = \sum_s b(s) P(s, a,
s') Z(a, s', o)$, $V_0(b) = 0$ and $V_{n+1}(b) = \max_a \bigl[\rho(b, a) + \gamma \sum_o
V_n(b_{a,o})\bigr]$. Let $V^{\star}_n$ be defined in the same way with the perfect sensor, whose
observations are the states and whose observation weights are $1$ if the observation is the new
state and $0$ otherwise. If $Z(a, s', o) \ge 0$ and $\sum_o Z(a, s', o) = 1$ for all $a$, $s'$, $o$,
and $\gamma \ge 0$, then $V_n(b) \le V^{\star}_n(b)$ for every natural number $n$ and every $b$.

Source: derived here. Background: D. Blackwell, *Equivalent comparisons of experiments*, Annals of
Mathematical Statistics 24, 1953 (not read; unverified). -/
theorem le_value_perfect [DecidableEq S] (M : POMDP S A O ℝ) (hobs0 : ∀ a s' o, 0 ≤ M.obs a s' o)
    (hobs : ∀ a s', ∑ o, M.obs a s' o = 1) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (b : S → ℝ) :
    value M γ n b ≤ value (perfect M.toMDP) γ n b := by
  have h : garble (perfect M.toMDP) (fun a s' o => M.obs a s' o) = M := by
    simp only [garble, perfect, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  conv_lhs => rw [← h]
  exact value_garble_le (perfect M.toMDP) hobs0 hobs hγ n b

end Cslib.Algorithms.Lean.MarkovDecision.NoisierObservations
