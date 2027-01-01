/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.SpeedyQLearning
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Synchronous speedy Q-learning

Synchronous speedy Q-learning updates every state-action pair at each step from one next state
per pair: with $\alpha_k = 1/(k+1)$, $Q_{-1} = Q_0$ and the empirical Bellman optimality operator
$\mathcal{T}_k Q(x, a) = r(x, a) + \gamma \max_b Q(y_k(x, a), b)$ of the next states $y_k$ drawn at
step $k$,

$$
Q_{k+1} = Q_k + \alpha_k\bigl(\mathcal{T}_k Q_{k-1} - Q_k\bigr) + (1 - \alpha_k)\bigl(\mathcal{T}_k
Q_k - \mathcal{T}_k Q_{k-1}\bigr).
$$

What does the error of the iterates depend on, once the next states are given?

* `empiricalQBellman`, `speedyQ`, `speedyQ_succ`, `speedyQ_congr`: the empirical operator, the
  iterates for given next states, their update, and their dependence on the earlier next states
  only.
* `abs_speedyQ_scaled_sub_le`: for $0 \le \gamma < 1$, rewards bounded by $R_{\max}$ and
  $\lVert Q_0 \rVert \le V_{\max} = R_{\max}/(1 - \gamma)$, every $k Q_k - (k - 1) Q_{k-1}$, and the
  same difference of the maxima over actions, is bounded by $V_{\max}$.
* `speedyIncrement`, `speedyNoise_eq_sum_speedyIncrement`, `abs_speedyIncrement_le`: the noise of
  the error decomposition at a pair is a sum of increments
  $\gamma(B_j(y_j(x, a)) - \sum_{s} P(s \mid x, a)\, B_j(s))$, each, for stochastic transitions,
  $0 \le \gamma < 1$ and the bounds above, of absolute value at most $2 \gamma V_{\max}$.
* `IsGenerativeDraws`, `IsGenerativeDraws.measurable_iIndepFun`: next states drawn from a
  generative model, independent over pairs and steps with $y_k(x, a)$ of law $P(\cdot \mid x, a)$;
  the maps $y_k$ of the different steps are then independent random variables.

**Reading.** The noise that drives the error of the iterates is a sum of increments bounded
independently of the step; with next states from a generative model, the next-state maps of
different steps are independent.

## Conventions

The norm of an action-value function is the supremum norm on $S \times A \to \mathbb{R}$. Indices
are natural numbers, and $Q_{k-1}$ uses truncated subtraction, so that $Q_{-1} = Q_0$.

## References

* M. Gheshlaghi Azar, R. Munos, M. Ghavamzadeh and H. J. Kappen, *Speedy Q-Learning*, Advances in
  Neural Information Processing Systems 24 (NIPS 2011).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset MeasureTheory ProbabilityTheory

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- **Empirical Bellman optimality operator of one next state per pair.** Let $M$ be a Markov
decision process with finitely many states, a nonempty finite set of actions and real rewards
$r(x, a)$, let $\gamma$ be a real number and let $y$ assign a next state $y(x, a)$ to every
state-action pair. For an action-value function $Q$,

$$
(\mathcal{T}_y Q)(x, a) = r(x, a) + \gamma \max_{b} Q(y(x, a), b).
$$

Source: M. Gheshlaghi Azar, R. Munos, M. Ghavamzadeh and H. J. Kappen, *Speedy Q-Learning*, NIPS
2011, in substance. -/
noncomputable def empiricalQBellman (M : MDP S A ℝ) (γ : ℝ) (y : S × A → S) (Q : S × A → ℝ) :
    S × A → ℝ :=
  fun p ↦ M.reward p.1 p.2 + γ * qMax Q (y p)

/-- **Two consecutive iterates of synchronous speedy Q-learning.** For next-state maps
$y_0, y_1, \dots$, a real $\gamma$ and an initial action-value function $Q_0$, the pair
$(Q_k, Q_{k-1})$, with $Q_{-1} = Q_0$.

Source: introduced here, as notation. -/
noncomputable def speedyQPair (M : MDP S A ℝ) (γ : ℝ) (y : ℕ → S × A → S) (Q0 : S × A → ℝ) :
    ℕ → (S × A → ℝ) × (S × A → ℝ)
  | 0 => (Q0, Q0)
  | k + 1 =>
    ((speedyQPair M γ y Q0 k).1 + (1 / ((k : ℝ) + 1)) •
        (empiricalQBellman M γ (y k) (speedyQPair M γ y Q0 k).2 - (speedyQPair M γ y Q0 k).1) +
      (1 - 1 / ((k : ℝ) + 1)) • (empiricalQBellman M γ (y k) (speedyQPair M γ y Q0 k).1 -
        empiricalQBellman M γ (y k) (speedyQPair M γ y Q0 k).2), (speedyQPair M γ y Q0 k).1)

/-- **Synchronous speedy Q-learning.** Let $M$ be a Markov decision process with finitely many
states, a nonempty finite set of actions and real rewards, let $\gamma$ be a real number, $Q_0$ an
initial action-value function, and $y_0, y_1, \dots$ maps from state-action pairs to states: at
step $k$ the next state drawn at the pair $(x, a)$ is $y_k(x, a)$. With $Q_{-1} = Q_0$,
$\alpha_k = 1/(k+1)$ and the empirical Bellman optimality operator
$\mathcal{T}_k Q(x, a) = r(x, a) + \gamma \max_b Q(y_k(x, a), b)$, the iterates are

$$
Q_{k+1} = Q_k + \alpha_k\bigl(\mathcal{T}_k Q_{k-1} - Q_k\bigr) + (1 - \alpha_k)\bigl(\mathcal{T}_k
Q_k - \mathcal{T}_k Q_{k-1}\bigr).
$$

In the algorithm, the next states are drawn from a generative model: independently at the
different pairs and steps, the one drawn at $(x, a)$ with law $P(\cdot \mid x, a)$.

Source: M. Gheshlaghi Azar, R. Munos, M. Ghavamzadeh and H. J. Kappen, *Speedy Q-Learning*, NIPS
2011, in substance. -/
noncomputable def speedyQ (M : MDP S A ℝ) (γ : ℝ) (y : ℕ → S × A → S) (Q0 : S × A → ℝ) (k : ℕ) :
    S × A → ℝ :=
  (speedyQPair M γ y Q0 k).1

omit [Fintype S] in
-- The second component of the pair is the previous iterate.
private theorem speedyQPair_snd (M : MDP S A ℝ) (γ : ℝ) (y : ℕ → S × A → S) (Q0 : S × A → ℝ)
    (k : ℕ) : (speedyQPair M γ y Q0 k).2 = speedyQ M γ y Q0 (k - 1) := by
  cases k with
  | zero => rfl
  | succ k => rfl

omit [Fintype S] in
/-- **The update of synchronous speedy Q-learning.** Let $M$, $\gamma$, $Q_0$ and $y$ be as for
synchronous speedy Q-learning, with iterates $Q_k$ and $Q_{-1} = Q_0$. For every $k \ge 0$, with
$\alpha_k = 1/(k+1)$ and $\mathcal{T}_k$ the empirical Bellman optimality operator of $y_k$,

$$
Q_{k+1} = Q_k + \alpha_k\bigl(\mathcal{T}_k Q_{k-1} - Q_k\bigr) + (1 - \alpha_k)\bigl(\mathcal{T}_k
Q_k - \mathcal{T}_k Q_{k-1}\bigr).
$$

Source: M. Gheshlaghi Azar, R. Munos, M. Ghavamzadeh and H. J. Kappen, *Speedy Q-Learning*, NIPS
2011, in substance. -/
theorem speedyQ_succ (M : MDP S A ℝ) (γ : ℝ) (y : ℕ → S × A → S) (Q0 : S × A → ℝ) (k : ℕ) :
    speedyQ M γ y Q0 (k + 1) = speedyQ M γ y Q0 k + (1 / ((k : ℝ) + 1)) •
        (empiricalQBellman M γ (y k) (speedyQ M γ y Q0 (k - 1)) - speedyQ M γ y Q0 k) +
      (1 - 1 / ((k : ℝ) + 1)) • (empiricalQBellman M γ (y k) (speedyQ M γ y Q0 k) -
        empiricalQBellman M γ (y k) (speedyQ M γ y Q0 (k - 1))) := by
  rw [← speedyQPair_snd]
  rfl

omit [Fintype S] in
-- The iterates up to step `k` depend only on the next states of the steps before `k`.
private theorem speedyQPair_congr (M : MDP S A ℝ) (γ : ℝ) {y y' : ℕ → S × A → S}
    (Q0 : S × A → ℝ) {k : ℕ} (h : ∀ j < k, y j = y' j) :
    speedyQPair M γ y Q0 k = speedyQPair M γ y' Q0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [speedyQPair, ih fun j hj ↦ h j (by omega), h k (by omega)]

omit [Fintype S] in
/-- **The iterates depend only on the earlier next states.** Let $M$, $\gamma$ and $Q_0$ be as for
synchronous speedy Q-learning, and $y$, $y'$ two sequences of next-state maps with $y_j = y'_j$ for
every $j < k$. Then the iterates $Q_k$ of the two sequences are equal.

Source: derived here. -/
theorem speedyQ_congr (M : MDP S A ℝ) (γ : ℝ) {y y' : ℕ → S × A → S} (Q0 : S × A → ℝ) {k : ℕ}
    (h : ∀ j < k, y j = y' j) : speedyQ M γ y Q0 k = speedyQ M γ y' Q0 k := by
  unfold speedyQ
  rw [speedyQPair_congr M γ Q0 h]

omit [Fintype S] in
-- `(k + 1) Q_{k+1} - k Q_k = k T_k Q_k - (k - 1) T_k Q_{k-1}`, pointwise.
private theorem speedyQ_mul_succ_sub (M : MDP S A ℝ) (γ : ℝ) (y : ℕ → S × A → S)
    (Q0 : S × A → ℝ) (k : ℕ) (p : S × A) :
    ((k : ℝ) + 1) * speedyQ M γ y Q0 (k + 1) p - (k : ℝ) * speedyQ M γ y Q0 k p =
      M.reward p.1 p.2 + γ * ((k : ℝ) * qMax (speedyQ M γ y Q0 k) (y k p) -
        ((k : ℝ) - 1) * qMax (speedyQ M γ y Q0 (k - 1)) (y k p)) := by
  rw [speedyQ_succ]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, empiricalQBellman]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

omit [Fintype S] in
-- The scaled difference of two maxima is bounded by the bound on the scaled differences.
private theorem abs_mul_qMax_sub_le {Q Q' : S × A → ℝ} {V : ℝ} {j : ℕ}
    (h : ∀ p, |(j : ℝ) * Q p - ((j : ℝ) - 1) * Q' p| ≤ V) (hj : 1 ≤ j) (s : S) :
    |(j : ℝ) * qMax Q s - ((j : ℝ) - 1) * qMax Q' s| ≤ V := by
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := A))
    fun b ↦ Q (s, b)
  obtain ⟨b', -, hb'⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := A))
    fun b ↦ Q' (s, b)
  have hQ : qMax Q s = Q (s, b) := hb
  have hQ' : qMax Q' s = Q' (s, b') := hb'
  have hle : ∀ c, Q (s, c) ≤ qMax Q s := fun c ↦ Finset.le_sup' (fun b ↦ Q (s, b)) (mem_univ c)
  have hle' : ∀ c, Q' (s, c) ≤ qMax Q' s := fun c ↦
    Finset.le_sup' (fun b ↦ Q' (s, b)) (mem_univ c)
  have hj0 : (0 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hj1 : (0 : ℝ) ≤ j := by positivity
  have h1 := abs_le.1 (h (s, b))
  have h2 := abs_le.1 (h (s, b'))
  rw [abs_le]
  constructor
  · -- at `b'`: `j Q(s, b') - (j - 1) Q'(s, b') ≥ -V`
    have := mul_le_mul_of_nonneg_left (hle b') hj1
    rw [hQ']
    linarith [h2.1]
  · -- at `b`: `j Q(s, b) - (j - 1) Q'(s, b) ≤ V`
    have := mul_le_mul_of_nonneg_left (hle' b) hj0
    rw [hQ]
    linarith [h1.2]

omit [Fintype S] in
/-- **The scaled differences of the iterates of speedy Q-learning are bounded.** Let $M$ be a Markov
decision process with finitely many states, a nonempty finite set of actions and rewards with
$|r(x, a)| \le R_{\max}$, let $\gamma \ge 0$ and $V$ be real numbers with
$R_{\max} + \gamma V \le V$, let $y$ be a sequence of next-state maps and $Q_0$ an initial
action-value function with $|Q_0(x, a)| \le V$ at every pair, and let $Q_k$ be the iterates of
synchronous speedy Q-learning, with $Q_{-1} = Q_0$. Then for every $j$, every pair $(x, a)$ and
every state $s$,

$$
|j Q_j(x, a) - (j - 1) Q_{j-1}(x, a)| \le V, \qquad
\Bigl|j \max_b Q_j(s, b) - (j - 1) \max_b Q_{j-1}(s, b)\Bigr| \le V.
$$

Source: M. Gheshlaghi Azar, R. Munos, M. Ghavamzadeh and H. J. Kappen, *Speedy Q-Learning*, NIPS
2011, in substance. -/
theorem abs_speedyQ_scaled_sub_le {M : MDP S A ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) {Rmax V : ℝ}
    (hr : ∀ s a, |M.reward s a| ≤ Rmax) (hV : Rmax + γ * V ≤ V) (y : ℕ → S × A → S)
    {Q0 : S × A → ℝ} (hQ0 : ∀ p, |Q0 p| ≤ V) (j : ℕ) :
    (∀ p, |(j : ℝ) * speedyQ M γ y Q0 j p - ((j : ℝ) - 1) * speedyQ M γ y Q0 (j - 1) p| ≤ V) ∧
      ∀ s, |(j : ℝ) * qMax (speedyQ M γ y Q0 j) s -
        ((j : ℝ) - 1) * qMax (speedyQ M γ y Q0 (j - 1)) s| ≤ V := by
  -- the bound on the maxima follows from the bound on the iterates
  have hmax : ∀ j : ℕ, (∀ p, |(j : ℝ) * speedyQ M γ y Q0 j p -
      ((j : ℝ) - 1) * speedyQ M γ y Q0 (j - 1) p| ≤ V) →
      ∀ s, |(j : ℝ) * qMax (speedyQ M γ y Q0 j) s -
        ((j : ℝ) - 1) * qMax (speedyQ M γ y Q0 (j - 1)) s| ≤ V := by
    intro j hD s
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · -- `j = 0`: the expression is `max_b Q_0(s, b)`
      have h0 : speedyQ M γ y Q0 0 = Q0 := rfl
      simp only [Nat.cast_zero, zero_mul, zero_sub, Nat.zero_sub, h0, neg_one_mul, sub_neg_eq_add,
        zero_add]
      obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := A))
        fun b ↦ Q0 (s, b)
      have : qMax Q0 s = Q0 (s, b) := hb
      rw [this]
      exact hQ0 _
    · exact abs_mul_qMax_sub_le hD hj s
  have hD : ∀ j : ℕ, ∀ p, |(j : ℝ) * speedyQ M γ y Q0 j p -
      ((j : ℝ) - 1) * speedyQ M γ y Q0 (j - 1) p| ≤ V := by
    intro j
    induction j with
    | zero =>
      intro p
      have h0 : speedyQ M γ y Q0 0 = Q0 := rfl
      simp only [Nat.cast_zero, zero_mul, zero_sub, Nat.zero_sub, h0, neg_one_mul, neg_neg]
      simpa using hQ0 p
    | succ j ih =>
      intro p
      have hm := hmax j ih (y j p)
      have e := speedyQ_mul_succ_sub M γ y Q0 j p
      rw [Nat.add_sub_cancel]
      push_cast
      rw [show ((j : ℝ) + 1 - 1) = (j : ℝ) by ring, e]
      calc |M.reward p.1 p.2 + γ * ((j : ℝ) * qMax (speedyQ M γ y Q0 j) (y j p) -
            ((j : ℝ) - 1) * qMax (speedyQ M γ y Q0 (j - 1)) (y j p))|
          ≤ |M.reward p.1 p.2| + γ * |(j : ℝ) * qMax (speedyQ M γ y Q0 j) (y j p) -
              ((j : ℝ) - 1) * qMax (speedyQ M γ y Q0 (j - 1)) (y j p)| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg hγ0]
        _ ≤ Rmax + γ * V := add_le_add (hr _ _) (mul_le_mul_of_nonneg_left hm hγ0)
        _ ≤ V := hV
  exact ⟨hD j, hmax j (hD j)⟩

/-- **The increments of the noise of speedy Q-learning.** Let $M$ be a Markov decision process with
finitely many states, a nonempty finite set of actions, transition probabilities $P(s \mid x, a)$,
let $\gamma$ be a real number, $y$ a sequence of next-state maps, $Q_0$ an initial action-value
function and $Q_k$ the iterates of synchronous speedy Q-learning, with $Q_{-1} = Q_0$. With
$B_i(s) = i \max_b Q_i(s, b) - (i - 1) \max_b Q_{i-1}(s, b)$, the increment at the pair
$p = (x, a)$ and the step $i$ is

$$
\gamma \sum_{s} \bigl(\mathbf{1}\{y_i(p) = s\} - P(s \mid x, a)\bigr) B_i(s)
= \gamma\Bigl(B_i(y_i(p)) - \sum_s P(s \mid x, a)\, B_i(s)\Bigr).
$$

Source: M. Gheshlaghi Azar, R. Munos, M. Ghavamzadeh and H. J. Kappen, *Speedy Q-Learning*, NIPS
2011, in substance. -/
noncomputable def speedyIncrement [DecidableEq S] (M : MDP S A ℝ) (γ : ℝ) (y : ℕ → S × A → S)
    (Q0 : S × A → ℝ) (p : S × A) (i : ℕ) : ℝ :=
  γ * ∑ s', ((if y i p = s' then (1 : ℝ) else 0) - M.prob p.1 p.2 s') *
    ((i : ℝ) * qMax (speedyQ M γ y Q0 i) s' - ((i : ℝ) - 1) * qMax (speedyQ M γ y Q0 (i - 1)) s')

-- The increment as the centred value at the drawn next state.
private theorem speedyIncrement_eq [DecidableEq S] (M : MDP S A ℝ) (γ : ℝ) (y : ℕ → S × A → S)
    (Q0 : S × A → ℝ) (p : S × A) (i : ℕ) :
    speedyIncrement M γ y Q0 p i = γ * (((i : ℝ) * qMax (speedyQ M γ y Q0 i) (y i p) -
      ((i : ℝ) - 1) * qMax (speedyQ M γ y Q0 (i - 1)) (y i p)) -
        ∑ s', M.prob p.1 p.2 s' * ((i : ℝ) * qMax (speedyQ M γ y Q0 i) s' -
          ((i : ℝ) - 1) * qMax (speedyQ M γ y Q0 (i - 1)) s')) := by
  simp only [speedyIncrement, sub_mul, sum_sub_distrib]
  congr 2
  simp

/-- **The noise of speedy Q-learning is a sum of increments.** Let $M$ be a Markov decision process
with finitely many states and a nonempty finite set of actions, $\gamma$ a real number, $y$ a
sequence of next-state maps, $Q_0$ an initial action-value function and $Q_k$ the iterates of
synchronous speedy Q-learning with the empirical operators $\mathcal{T}_k$ of $y_k$, and let
$\mathcal{T}$ be the Bellman optimality operator. For every $j$ and every pair $p$, the accumulated
noise of the error decomposition,

$$
E_j = \sum_{i \le j} \bigl(i (\mathcal{T}_i - \mathcal{T}) Q_i
- (i - 1)(\mathcal{T}_i - \mathcal{T}) Q_{i-1}\bigr),
$$

satisfies $E_j(p) = \sum_{i \le j} \xi_i(p)$, where $\xi_i(p)$ is the increment at $p$ and the
step $i$.

Source: derived here. -/
theorem speedyNoise_eq_sum_speedyIncrement [DecidableEq S] (M : MDP S A ℝ) (γ : ℝ)
    (y : ℕ → S × A → S) (Q0 : S × A → ℝ) (j : ℕ) (p : S × A) :
    speedyNoise M γ (fun k ↦ empiricalQBellman M γ (y k)) (speedyQ M γ y Q0) j p =
      ∑ i ∈ range (j + 1), speedyIncrement M γ y Q0 p i := by
  simp only [speedyNoise, Finset.sum_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  have hsum : ∑ s', M.prob p.1 p.2 s' * ((i : ℝ) * qMax (speedyQ M γ y Q0 i) s' -
      ((i : ℝ) - 1) * qMax (speedyQ M γ y Q0 (i - 1)) s') =
      (i : ℝ) * ∑ s', M.prob p.1 p.2 s' * qMax (speedyQ M γ y Q0 i) s' -
        ((i : ℝ) - 1) * ∑ s', M.prob p.1 p.2 s' * qMax (speedyQ M γ y Q0 (i - 1)) s' := by
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    congr 1 <;> exact sum_congr rfl fun _ _ ↦ by ring
  rw [speedyIncrement_eq, hsum]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, empiricalQBellman, qBellman, qValue]
  ring

omit [Fintype S] in
/-- **The increments of the noise of speedy Q-learning are bounded.** Let $M$ be a Markov decision
process with finitely many states, a nonempty finite set of actions, transition probabilities that
are nonnegative and sum to $1$ and rewards with $|r(x, a)| \le R_{\max}$, let $\gamma \ge 0$ and $V$
be real numbers with $R_{\max} + \gamma V \le V$, let $y$ be a sequence of next-state maps and $Q_0$
an initial action-value function with $|Q_0(x, a)| \le V$ at every pair. Then every increment of
the noise of synchronous speedy Q-learning has absolute value at most $2 \gamma V$.

Source: M. Gheshlaghi Azar, R. Munos, M. Ghavamzadeh and H. J. Kappen, *Speedy Q-Learning*, NIPS
2011, in substance. -/
theorem abs_speedyIncrement_le [Fintype S] [DecidableEq S] {M : MDP S A ℝ} (hM : M.Stochastic)
    {γ : ℝ} (hγ0 : 0 ≤ γ) {Rmax V : ℝ} (hr : ∀ s a, |M.reward s a| ≤ Rmax)
    (hV : Rmax + γ * V ≤ V) (y : ℕ → S × A → S) {Q0 : S × A → ℝ} (hQ0 : ∀ p, |Q0 p| ≤ V)
    (p : S × A) (i : ℕ) : |speedyIncrement M γ y Q0 p i| ≤ 2 * γ * V := by
  have hhV := (abs_speedyQ_scaled_sub_le hγ0 hr hV y hQ0 i).2
  rw [speedyIncrement_eq, abs_mul, abs_of_nonneg hγ0]
  set h : S → ℝ := fun s' ↦ (i : ℝ) * qMax (speedyQ M γ y Q0 i) s' -
    ((i : ℝ) - 1) * qMax (speedyQ M γ y Q0 (i - 1)) s' with hh
  have hP : |∑ s', M.prob p.1 p.2 s' * h s'| ≤ V := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s', |M.prob p.1 p.2 s' * h s'| ≤ ∑ s', M.prob p.1 p.2 s' * V :=
          sum_le_sum fun s' _ ↦ by
            rw [abs_mul, abs_of_nonneg (hM.1 _ _ _)]
            exact mul_le_mul_of_nonneg_left (hhV s') (hM.1 _ _ _)
      _ = V := by rw [← sum_mul, hM.2, one_mul]
  have := abs_sub (h (y i p)) (∑ s', M.prob p.1 p.2 s' * h s')
  have h1 := hhV (y i p)
  change γ * |h (y i p) - ∑ s', M.prob p.1 p.2 s' * h s'| ≤ 2 * γ * V
  nlinarith

/-! ### Next states drawn from a generative model -/

-- Random variables independent over pairs of indices give independent blocks.
private theorem iIndepFun_curry {ι κ X Ω : Type*} [MeasurableSpace X] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ι → κ → Ω → X} (hY : ∀ i j, Measurable (Y i j))
    (h : iIndepFun (fun q : ι × κ ↦ Y q.1 q.2) P) : iIndepFun (fun i ω j ↦ Y i j ω) P := by
  have hB : ∀ i, Measurable fun ω j ↦ Y i j ω := fun i ↦ measurable_pi_iff.2 (hY i)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hB]
  have hblock : ∀ i, P.map (fun ω j ↦ Y i j ω) = Measure.infinitePi fun j ↦ P.map (Y i j) :=
    fun i ↦
    (h.precomp (g := fun j ↦ (i, j)) fun a b hab ↦ by simpa using hab).map_fun_eq_infinitePi_map
      fun j ↦ hY i j
  have hjoint := h.map_fun_eq_infinitePi_map fun q : ι × κ ↦ hY q.1 q.2
  have hcomp : (fun ω i j ↦ Y i j ω) =
      (MeasurableEquiv.curry ι κ X) ∘ fun ω (q : ι × κ) ↦ Y q.1 q.2 ω := rfl
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _)
    (measurable_pi_iff.2 fun q : ι × κ ↦ hY q.1 q.2), hjoint,
    Measure.infinitePi_map_curry (μ := fun i j ↦ P.map (Y i j))]
  simp_rw [hblock]

/-- **Next states drawn from a generative model.** Let $M$ be a Markov decision process with
finitely many states and actions and transition probabilities $P(s \mid x, a)$, and let $\mu$ be a
probability measure on a measurable space $\Omega$. A family $y_k(x, a) : \Omega \to S$, for the
steps $k \ge 0$ and the state-action pairs $(x, a)$, is drawn from a generative model when every
$y_k(x, a)$ is measurable, the family is independent over the pairs and the steps together, and
$y_k(x, a)$ takes the value $s$ with probability $P(s \mid x, a)$. The $\sigma$-algebra on the
states contains the singletons, so the events that the draws take given values are independent.

Source: M. Gheshlaghi Azar, R. Munos, M. Ghavamzadeh and H. J. Kappen, *Speedy Q-Learning*, NIPS
2011, in substance. -/
structure IsGenerativeDraws [MeasurableSpace S] [MeasurableSingletonClass S] {Ω : Type*}
    [MeasurableSpace Ω] (M : MDP S A ℝ) (μ : Measure Ω) (y : ℕ → S × A → Ω → S) : Prop where
  /-- Each draw is measurable. -/
  measurable : ∀ k p, Measurable (y k p)
  /-- The draws are independent over the steps and the pairs together. -/
  indep : ProbabilityTheory.iIndepFun (fun q : ℕ × (S × A) ↦ y q.1 q.2) μ
  /-- The draw at a pair takes each value with its transition probability. -/
  law : ∀ k p s, μ.real (y k p ⁻¹' {s}) = M.prob p.1 p.2 s

omit [Fintype S] [Fintype A] [Nonempty A] in
/-- **Draws from a generative model give independent next-state maps.** Let $M$ be a Markov decision
process with finitely many states and actions, the singletons of the states being measurable, $\mu$
a probability measure, and $y_k(x, a)$ next states drawn from a generative model. Then the
next-state maps $\omega \mapsto (p \mapsto y_k(p)(\omega))$ of the steps $k$ are measurable and
independent, and $y_k(x, a)$ takes the value $s$ with probability $P(s \mid x, a)$.

Source: derived here. -/
theorem IsGenerativeDraws.measurable_iIndepFun [MeasurableSpace S] [MeasurableSingletonClass S]
    {Ω : Type*} [MeasurableSpace Ω] {M : MDP S A ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {y : ℕ → S × A → Ω → S} (h : IsGenerativeDraws M μ y) :
    (∀ k, Measurable fun ω p ↦ y k p ω) ∧ ProbabilityTheory.iIndepFun (fun k ω p ↦ y k p ω) μ ∧
      ∀ k p s, μ.real {ω | y k p ω = s} = M.prob p.1 p.2 s :=
  ⟨fun k ↦ measurable_pi_iff.2 (h.measurable k), iIndepFun_curry h.measurable h.indep, h.law⟩

end Cslib.Algorithms.Lean.MarkovDecision
