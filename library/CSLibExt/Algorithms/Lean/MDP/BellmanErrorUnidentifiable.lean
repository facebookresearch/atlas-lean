/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two Markov reward processes with the same data and Bellman errors with different minimizers

With linear function approximation, a learner sees the features of the states it visits and the
rewards it receives, not the states themselves. The mean squared Bellman error of a weight vector,
$\sum_s d(s) (E[r + \gamma V(s') \mid s] - V(s))^2$ under the stationary law $d$, depends on the
hidden process, and it cannot be determined from such data, however much of it is available: two
processes can give the same probability to every finite sequence of features and rewards while their
Bellman errors have different minimizers. The mean temporal-difference update, in contrast, is the
same for both. That the minimizer of the Bellman error cannot be learned from such data is shown by
Sutton and Barto (see the references) with two processes of which those here are a variant, with a
loop at $a$.

* `bellman_error_not_identifiable`: an example with two labels $a$ and $b$ and one-hot features. In
  process 1 the states are the labels; in process 2 the state $b$ is split into $b_1$ and $b_2$. For
  $0 < \gamma < 1$ the two processes, started from initial laws that agree at $a$ and split the mass
  of $b$ equally, produce the same law of labels and rewards, the Bellman error of process 1
  vanishes exactly at $w = 0$, and that of process 2 has the unique minimizer $(-\gamma/(\gamma^2 +
  2), \gamma/(\gamma^2 + 2))$ with minimum $1/(\gamma^2 + 2)$ (for $\gamma = 1/2$: $(-2/9, 2/9)$ and
  $4/9$), while both processes have the same mean temporal-difference update, which vanishes exactly
  at $w = 0$. So no function of the law of the data from the stationary laws gives the minimizers of
  the Bellman errors of both processes.

## Implementation notes

A process is given by the joint law `K s r s'` of the reward $r$ and the next state $s'$ from the
state $s$, with rewards in $\{-1, 0, 1\}$, and by the labels of its states. The probability of a
sequence of labels and rewards is a finite sum over the hidden state paths that carry these
labels. To compare the two processes, the sum is computed forward: the forward vector
$\alpha_n(s)$, the same sum over the paths that end at $s$, satisfies
$\alpha_{n+1}(s') = [\text{label of } s' = x_{n+1}] \sum_s \alpha_n(s) K(s, r_n, s')$. By
induction on $n$, the forward vector of process 2 equals that of process 1 at $a$ and half of
its value at $b$ at each of $b_1$ and $b_2$: given the data, the hidden state behind a label $b$
is $b_1$ or $b_2$ with probability $1/2$ each. The other items are explicit computations:
$\mathrm{BE}_1(u, v) = ((1 - \gamma)^2 (u + v)^2 + (u - v)^2)/4$,
$\mathrm{BE}_2(u, v) = 1/(\gamma^2 + 2) + (1 - \gamma)^2 (u + v)^2/4 +
(\gamma^2 + 2)(u - v + 2\gamma/(\gamma^2 + 2))^2/8$, and the coordinate $l$ of both mean
temporal-difference updates is $(\gamma (u + v)/2 - w_l)/2$.

## References

* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, second edition, MIT
  Press, 2018, Section 11.6, Example 11.4, pp. 274–276 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.BellmanErrorUnidentifiable

open Finset

section General

variable {S L : Type*} [Fintype S] [DecidableEq L]

/-- **Probability of a sequence of labels and rewards.** Let $S$ be a finite set of states and $K(s,
r, s')$ real numbers, the joint law of the reward $r$ and of the next state $s'$ from the state $s$
when they are nonnegative and sum to $1$ for each $s$. Let every state $s$ carry a label $\ell(s)$
and let $\mu$ be a real function on $S$, the initial law. For labels $x_0, \dots, x_n$ and rewards
$r_0, \dots, r_{n-1}$, the probability is $$\sum_{h} \mu(h_0) \prod_{j < n} K(h_j, r_j, h_{j+1}),$$
the sum over the sequences of states $h_0, \dots, h_n$ with $\ell(h_j) = x_j$ for every $j \le n$.

Source: introduced here as notation. -/
noncomputable def dataProb (μ : S → ℝ) (K : S → ℝ → S → ℝ) (label : S → L) (n : ℕ)
    (x : Fin (n + 1) → L) (r : Fin n → ℝ) : ℝ :=
  ∑ h : Fin (n + 1) → S, if ∀ j, label (h j) = x j then
    μ (h 0) * ∏ j : Fin n, K (h j.castSucc) (r j) (h j.succ) else 0

-- The same sum restricted to the paths that end at the state `s`: the forward vector.
private noncomputable def fwd [DecidableEq S] (μ : S → ℝ) (K : S → ℝ → S → ℝ) (label : S → L)
    (n : ℕ) (x : Fin (n + 1) → L) (r : Fin n → ℝ) (s : S) : ℝ :=
  ∑ h : Fin (n + 1) → S, if (∀ j, label (h j) = x j) ∧ h (Fin.last n) = s then
    μ (h 0) * ∏ j : Fin n, K (h j.castSucc) (r j) (h j.succ) else 0

-- The data probability is the total mass of the forward vector.
private lemma dataProb_eq_sum_fwd [DecidableEq S] (μ : S → ℝ) (K : S → ℝ → S → ℝ)
    (label : S → L) (n : ℕ) (x : Fin (n + 1) → L) (r : Fin n → ℝ) :
    dataProb μ K label n x r = ∑ s, fwd μ K label n x r s := by
  unfold dataProb fwd
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  by_cases hP : ∀ i, label (h i) = x i <;> simp [hP]

-- The forward vector at time `0`.
private lemma fwd_zero [DecidableEq S] (μ : S → ℝ) (K : S → ℝ → S → ℝ) (label : S → L)
    (x : Fin 1 → L) (r : Fin 0 → ℝ) (s : S) :
    fwd μ K label 0 x r s = if label s = x 0 then μ s else 0 := by
  unfold fwd
  rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply, Fin.prod_univ_zero, mul_one]
  rw [sum_eq_single s (fun t _ hts => by simp [hts]) (fun h => absurd (mem_univ s) h)]
  simp

-- The forward recursion.
private lemma fwd_succ [DecidableEq S] (μ : S → ℝ) (K : S → ℝ → S → ℝ) (label : S → L)
    (n : ℕ) (x : Fin (n + 2) → L) (r : Fin (n + 1) → ℝ) (s' : S) :
    fwd μ K label (n + 1) x r s' = if label s' = x (Fin.last (n + 1)) then
      ∑ s, fwd μ K label n (fun i => x i.castSucc) (fun i => r i.castSucc) s *
        K s (r (Fin.last n)) s' else 0 := by
  unfold fwd
  have hsum : ∀ F : (Fin (n + 2) → S) → ℝ,
      ∑ h, F h = ∑ t, ∑ g : Fin (n + 1) → S, F (Fin.snoc g t) := fun F => by
    rw [← (Fin.snocEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
    rfl
  rw [hsum]
  beta_reduce
  have key : ∀ (t : S) (g : Fin (n + 1) → S),
      (if (∀ i, label ((Fin.snoc g t : Fin (n + 2) → S) i) = x i) ∧
          (Fin.snoc g t : Fin (n + 2) → S) (Fin.last (n + 1)) = s' then
        μ ((Fin.snoc g t : Fin (n + 2) → S) 0) * ∏ i : Fin (n + 1),
          K ((Fin.snoc g t : Fin (n + 2) → S) i.castSucc) (r i)
            ((Fin.snoc g t : Fin (n + 2) → S) i.succ) else 0) =
      if t = s' then (if label s' = x (Fin.last (n + 1)) then
        (if ∀ i, label (g i) = x i.castSucc then
          μ (g 0) * ∏ i : Fin n, K (g i.castSucc) (r i.castSucc) (g i.succ) else 0) *
            K (g (Fin.last n)) (r (Fin.last n)) s' else 0) else 0 := by
    intro t g
    have h0 : (Fin.snoc g t : Fin (n + 2) → S) 0 = g 0 := by simp
    have hs : ∀ i : Fin n, (Fin.snoc g t : Fin (n + 2) → S) i.castSucc.succ = g i.succ :=
      fun i => by
        rw [Fin.succ_castSucc]
        exact Fin.snoc_castSucc (α := fun _ => S) (p := g) (x := t) (i := i.succ)
    simp only [Fin.forall_fin_succ', Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.succ_last, h0, hs]
    by_cases hts : t = s'
    · subst hts
      by_cases hl : label t = x (Fin.last (n + 1))
      · simp only [hl, and_true, ↓reduceIte]
        split_ifs <;> ring
      · simp [hl]
    · simp [hts]
  simp_rw [key]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  by_cases hl : label s' = x (Fin.last (n + 1))
  · simp only [hl, ↓reduceIte, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    by_cases hP : ∀ i, label (g i) = x i.castSucc
    · simp [hP]
    · simp [hP]
  · simp [hl]

/-- **Transition probability for rewards in $\{-1, 0, 1\}$.** Let $S$ be a finite set of states and
$K(s, r, s')$ real numbers, the joint law of the reward $r$ and of the next state $s'$ from the
state $s$ when they are nonnegative and sum to $1$ for each $s$. The transition probability from $s$
to $s'$ is $P(s, s') = \sum_{r \in \{-1, 0, 1\}} K(s, r, s')$.

Source: introduced here as notation. -/
noncomputable def transProb (K : S → ℝ → S → ℝ) (s s' : S) : ℝ :=
  ∑ r ∈ ({-1, 0, 1} : Finset ℝ), K s r s'

/-- **Expected reward for rewards in $\{-1, 0, 1\}$.** Let $S$ be a finite set of states and $K(s,
r, s')$ real numbers, the joint law of the reward $r$ and of the next state $s'$ from the state $s$
when they are nonnegative and sum to $1$ for each $s$. The expected reward from $s$ is $\bar r(s) =
\sum_{r \in \{-1, 0, 1\}} \sum_{s'} r\, K(s, r, s')$.

Source: introduced here as notation. -/
noncomputable def meanReward (K : S → ℝ → S → ℝ) (s : S) : ℝ :=
  ∑ r ∈ ({-1, 0, 1} : Finset ℝ), ∑ s', r * K s r s'

/-- **Mean squared Bellman error of a value given by labels.** Let $S$ be a finite set of states and
$K(s, r, s')$ real numbers, the joint law of the reward $r$ and of the next state $s'$ from the
state $s$ when they are nonnegative and sum to $1$ for each $s$. Let every state $s$ carry a label
$\ell(s)$, let $d$ be a real function on $S$, $\gamma$ a real number and $w$ a real function on the
labels, which gives the value $V(s) = w(\ell(s))$. With $\bar r(s) = \sum_{r \in \{-1, 0, 1\}}
\sum_{s'} r\, K(s, r, s')$ and $P(s, s') = \sum_{r \in \{-1, 0, 1\}} K(s, r, s')$,
$$\mathrm{BE}(w) = \sum_s d(s) \Bigl(\bar r(s) + \gamma \sum_{s'} P(s, s') V(s') - V(s)\Bigr)^2.$$
When the rewards lie in $\{-1, 0, 1\}$ and $d$ is a law on the states, it is $\sum_s d(s) (E[r +
\gamma V(s') \mid s] - V(s))^2$.

Source: the mean squared Bellman error of R. S. Sutton and A. G. Barto, *Reinforcement Learning: An
Introduction*, second edition, MIT Press, 2018 (not read; unverified), written here for rewards in
$\{-1, 0, 1\}$ and any real weights $d$. -/
noncomputable def bellmanError (d : S → ℝ) (K : S → ℝ → S → ℝ) (label : S → L) (γ : ℝ)
    (w : L → ℝ) : ℝ :=
  ∑ s, d s * (meanReward K s + γ * ∑ s', transProb K s s' * w (label s') - w (label s)) ^ 2

/-- **Mean temporal-difference update with one-hot features of labels.** Let $S$ be a finite set of
states and $K(s, r, s')$ real numbers, the joint law of the reward $r$ and of the next state $s'$
from the state $s$ when they are nonnegative and sum to $1$ for each $s$. Let every state $s$ carry
a label $\ell(s)$, let $d$ be a real function on $S$, $\gamma$ a real number and $w$ a real function
on the labels, which gives the value $V(s) = w(\ell(s))$. With $\bar r(s) = \sum_{r \in \{-1, 0,
1\}} \sum_{s'} r\, K(s, r, s')$ and $P(s, s') = \sum_{r \in \{-1, 0, 1\}} K(s, r, s')$, the
coordinate $l$ of the update is $$\sum_s d(s)\, \mathbf 1\{\ell(s) = l\} \Bigl(\bar r(s) + \gamma
\sum_{s'} P(s, s') V(s') - V(s)\Bigr).$$ When the rewards lie in $\{-1, 0, 1\}$ and $d$ is a law on
the states, it is the coordinate $l$ of $E_d[(r + \gamma V(s') - V(s)) \varphi(s)]$, where
$\varphi(s)$ is the indicator vector of the label of $s$.

Source: introduced here as notation. -/
noncomputable def tdUpdate (d : S → ℝ) (K : S → ℝ → S → ℝ) (label : S → L) (γ : ℝ)
    (w : L → ℝ) (l : L) : ℝ :=
  ∑ s, d s * (if label s = l then 1 else 0) *
    (meanReward K s + γ * ∑ s', transProb K s s' * w (label s') - w (label s))

end General

/-! ### The two processes -/

/-- **First process of the example.** The process with the states $a$ and $b$: from $a$ the reward
is $0$ and the next state is $a$ or $b$ with probability $1/2$ each; from $b$, with probability
$1/2$ the reward is $1$ and the next state is $a$, and with probability $1/2$ the reward is $-1$ and
the next state is $b$. Its value at $(s, r, s')$ is the probability of the reward $r$ and of the
next state $s'$ from $s$, with $a = 0$ and $b = 1$.

Source: a variant, with a loop at $a$, of the first of the two processes of R. S. Sutton and A. G.
Barto, *Reinforcement Learning: An Introduction*, second edition, MIT Press, 2018, Section 11.6,
Example 11.4, pp. 274–276 (not read; unverified). -/
noncomputable def K₁ (s : Fin 2) (r : ℝ) (s' : Fin 2) : ℝ :=
  if s = 0 then (if r = 0 then 1 / 2 else 0)
  else if s' = 0 then (if r = 1 then 1 / 2 else 0) else (if r = -1 then 1 / 2 else 0)

/-- **Second process of the example.** The process with the states $a$, $b_1$ and $b_2$: from $a$
the reward is $0$ and the next state is $a$, $b_1$ or $b_2$ with probabilities $1/2$, $1/4$ and
$1/4$; from $b_1$ the reward is $1$ and the next state is $a$; from $b_2$ the reward is $-1$ and the
next state is $b_1$ or $b_2$ with probability $1/2$ each. Its value at $(s, r, s')$ is the
probability of the reward $r$ and of the next state $s'$ from $s$, with $a = 0$, $b_1 = 1$ and
$b_2 = 2$.

Source: a variant, with a loop at $a$, of the second of the two processes of R. S. Sutton and A. G.
Barto, *Reinforcement Learning: An Introduction*, second edition, MIT Press, 2018, Section 11.6,
Example 11.4, pp. 274–276 (not read; unverified), in which the state $b$ of the first is split into
a state with reward $1$ that leads to $a$ and a state with reward $-1$ that leads to one of the two
states labelled $b$. -/
noncomputable def K₂ (s : Fin 3) (r : ℝ) (s' : Fin 3) : ℝ :=
  if s = 0 then (if r = 0 then (if s' = 0 then 1 / 2 else 1 / 4) else 0)
  else if s = 1 then (if r = 1 ∧ s' = 0 then 1 else 0)
  else (if r = -1 ∧ s' ≠ 0 then 1 / 2 else 0)

/-- **Labels of the second process of the example.** The state $a = 0$ has the label $a = 0$, and
the states $b_1 = 1$ and $b_2 = 2$ have the label $b = 1$.

Source: the features of the second of the two processes of R. S. Sutton and A. G. Barto,
*Reinforcement Learning: An Introduction*, second edition, MIT Press, 2018, Section 11.6, Example
11.4, pp. 274–276 (not read; unverified), in which the two states that split $b$ have the same
feature. -/
def label₂ (s : Fin 3) : Fin 2 := if s = 0 then 0 else 1

/-- **Stationary law of the first process of the example.** The law $(1/2, 1/2)$ on the states $a$
and $b$ of the process with the states $a$ and $b$: from $a$ the reward is $0$ and the next state is
$a$ or $b$ with probability $1/2$ each; from $b$, with probability $1/2$ the reward is $1$ and the
next state is $a$, and with probability $1/2$ the reward is $-1$ and the next state is $b$.

Source: introduced here. -/
noncomputable def d₁ : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- **Stationary law of the second process of the example.** The law $(1/2, 1/4, 1/4)$ on the states
$a$, $b_1$ and $b_2$ of the process with the states $a$, $b_1$ and $b_2$: from $a$ the reward is $0$
and the next state is $a$, $b_1$ or $b_2$ with probabilities $1/2$, $1/4$ and $1/4$; from $b_1$ the
reward is $1$ and the next state is $a$; from $b_2$ the reward is $-1$ and the next state is $b_1$
or $b_2$ with probability $1/2$ each.

Source: introduced here. -/
noncomputable def d₂ : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

-- A sum over the rewards `{-1, 0, 1}`.
private lemma sum_rewards (f : ℝ → ℝ) :
    ∑ r ∈ ({-1, 0, 1} : Finset ℝ), f r = f (-1) + f 0 + f 1 := by
  rw [sum_insert (by norm_num), sum_insert (by norm_num), sum_singleton]
  ring

-- The transition probabilities of process 1.
private lemma transProb₁ (s s' : Fin 2) : transProb K₁ s s' = 1 / 2 := by
  fin_cases s <;> fin_cases s' <;> simp [transProb, K₁]

-- The transition probabilities of process 2.
private lemma transProb₂ (s s' : Fin 3) :
    transProb K₂ s s' = ![![1 / 2, 1 / 4, 1 / 4], ![1, 0, 0], ![0, 1 / 2, 1 / 2]] s s' := by
  fin_cases s <;> fin_cases s' <;> simp [transProb, K₂]

-- The expected rewards of process 1 vanish.
private lemma meanReward₁ (s : Fin 2) : meanReward K₁ s = 0 := by
  fin_cases s <;> norm_num [meanReward, sum_rewards, K₁, Fin.sum_univ_two]

-- The expected rewards of process 2.
private lemma meanReward₂ (s : Fin 3) : meanReward K₂ s = ![0, 1, -1] s := by
  fin_cases s <;> norm_num [meanReward, sum_rewards, K₂, Fin.sum_univ_three]

/-! ### The data cannot tell the two processes apart -/

-- Along any sequence of labels and rewards, the forward vector of process 2 puts the mass of
-- process 1 at `a` on `a`, and splits its mass at `b` equally between `b₁` and `b₂`.
private lemma fwd_relation {μ₁ : Fin 2 → ℝ} {μ₂ : Fin 3 → ℝ} (h0 : μ₂ 0 = μ₁ 0)
    (h1 : μ₂ 1 = μ₁ 1 / 2) (h2 : μ₂ 2 = μ₁ 1 / 2) (n : ℕ) :
    ∀ (x : Fin (n + 1) → Fin 2) (r : Fin n → ℝ),
      fwd μ₂ K₂ label₂ n x r 0 = fwd μ₁ K₁ id n x r 0 ∧
      fwd μ₂ K₂ label₂ n x r 1 = fwd μ₁ K₁ id n x r 1 / 2 ∧
      fwd μ₂ K₂ label₂ n x r 2 = fwd μ₁ K₁ id n x r 1 / 2 := by
  induction n with
  | zero =>
    intro x r
    simp only [fwd_zero, label₂, id]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] <;>
      split_ifs <;> simp [h0, h1, h2]
  | succ n ih =>
    intro x r
    obtain ⟨e0, e1, e2⟩ := ih (fun i => x i.castSucc) (fun i => r i.castSucc)
    simp only [fwd_succ, Fin.sum_univ_two, Fin.sum_univ_three, e0, e1, e2, label₂, id]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [K₁, K₂, Fin.isValue, ↓reduceIte, Fin.reduceEq] <;>
      split_ifs <;> first | ring1 | simp_all

/-! ### Bellman errors and temporal-difference updates -/

-- The mean squared Bellman error of process 1.
private lemma bellmanError₁ (γ : ℝ) (w : Fin 2 → ℝ) :
    bellmanError d₁ K₁ id γ w = ((1 - γ) ^ 2 * (w 0 + w 1) ^ 2 + (w 0 - w 1) ^ 2) / 4 := by
  simp only [bellmanError, Fin.sum_univ_two, transProb₁, meanReward₁, d₁, id]
  simp
  ring

-- The mean squared Bellman error of process 2.
private lemma bellmanError₂ (γ : ℝ) (w : Fin 2 → ℝ) :
    bellmanError d₂ K₂ label₂ γ w = 1 / (γ ^ 2 + 2) + (1 - γ) ^ 2 * (w 0 + w 1) ^ 2 / 4 +
      (γ ^ 2 + 2) * (w 0 - w 1 + 2 * γ / (γ ^ 2 + 2)) ^ 2 / 8 := by
  have hpos : (0 : ℝ) < γ ^ 2 + 2 := by positivity
  simp only [bellmanError, Fin.sum_univ_three, transProb₂, meanReward₂, d₂, label₂]
  simp
  field_simp
  ring

-- The mean temporal-difference update of process 1.
private lemma tdUpdate₁ (γ : ℝ) (w : Fin 2 → ℝ) (l : Fin 2) :
    tdUpdate d₁ K₁ id γ w l = (γ * (w 0 + w 1) / 2 - w l) / 2 := by
  fin_cases l <;> simp [tdUpdate, Fin.sum_univ_two, transProb₁, meanReward₁, d₁] <;> ring

-- The mean temporal-difference update of process 2.
private lemma tdUpdate₂ (γ : ℝ) (w : Fin 2 → ℝ) (l : Fin 2) :
    tdUpdate d₂ K₂ label₂ γ w l = (γ * (w 0 + w 1) / 2 - w l) / 2 := by
  fin_cases l <;> simp [tdUpdate, Fin.sum_univ_three, transProb₂, meanReward₂, d₂, label₂] <;>
    ring

/-! ### The theorem -/

/-- **For $0 < \gamma < 1$, there are two Markov reward processes with the same law of labels and
rewards and the same mean temporal-difference update whose mean squared Bellman errors have
different minimizers.** Let $0 < \gamma < 1$ and consider two Markov reward processes whose states
carry the labels $a$ or $b$, observed only through their labels and rewards.

Process 1 has the states $a$ and $b$, labelled by themselves. From $a$ the reward is $0$ and
the next state is $a$ or $b$ with probability $1/2$ each; from $b$, with probability $1/2$ the
reward is $1$ and the next state is $a$, and with probability $1/2$ the reward is $-1$ and the
next state is $b$.

Process 2 has the states $a$, $b_1$ and $b_2$, labelled $a$, $b$ and $b$. From $a$ the reward is
$0$ and the next state is $a$, $b_1$ or $b_2$ with probabilities $1/2$, $1/4$ and $1/4$; from
$b_1$ the reward is $1$ and the next state is $a$; from $b_2$ the reward is $-1$ and the next
state is $b_1$ or $b_2$ with probability $1/2$ each.

A weight vector $w = (u, v)$ gives the value $V(s) = u$ to the states labelled $a$ and
$V(s) = v$ to those labelled $b$. For a law $d$ on the states, the mean squared Bellman error is
$\mathrm{BE}(w) = \sum_s d(s) \bigl(E[r + \gamma V(s') \mid s] - V(s)\bigr)^2$, and the mean
temporal-difference update is the vector $E_d[(r + \gamma V(s') - V(s)) \varphi(s)]$, where
$\varphi(s)$ is the indicator vector of the label of $s$. Then:

1. if the two initial laws give the same mass to $a$, and the initial law of process 2 splits
   the mass that process 1 gives to $b$ equally between $b_1$ and $b_2$, then for every $n$ the
   two processes give the same probability to every sequence of labels $x_0, \dots, x_n$ and
   rewards $r_0, \dots, r_{n-1}$;
2. the stationary laws are unique: $d_1 = (1/2, 1/2)$ for process 1 and
   $d_2 = (1/2, 1/4, 1/4)$ for process 2; and the expected rewards of process 1 vanish;
3. under $d_1$, the Bellman error of process 1 is nonnegative and vanishes only at $w = 0$, the
   value function of process 1;
4. under $d_2$, the Bellman error of process 2 is at least $1/(\gamma^2 + 2)$, with equality
   only at $w = (-\gamma/(\gamma^2 + 2), \gamma/(\gamma^2 + 2))$;
5. the mean temporal-difference updates of the two processes under their stationary laws are
   the same function of $w$, and they vanish only at $w = 0$;
6. no function of the law of the data of a process started from its stationary law gives the
   minimizers of the Bellman errors of both processes.

Source: items 1, 3 and 6 are known for two processes of this kind: two Markov reward processes, the
second of which splits a state $b$ of the first into a state with reward $1$ that leads back to $a$
and a state with reward $-1$ that stays among the states labelled $b$, give the same law of the
data, the Bellman error of the first vanishes at $w = 0$ for every discount, and the minimizers of
the two Bellman errors differ, so that the minimizer cannot be learned from the data: R. S. Sutton
and A. G. Barto, *Reinforcement Learning: An Introduction*, second edition, MIT Press, 2018, Section
11.6, Example 11.4, pp. 274–276 (not read; unverified). Derived here: this variant of the example,
with a loop at $a$; items 2, 4 and 5, that is the stationary laws, the exact minimizer and minimum
of the Bellman error of process 2 and the mean temporal-difference updates, with their proofs; the
proofs of items 1, 3 and 6 for this variant. -/
theorem bellman_error_not_identifiable {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ (μ₁ : Fin 2 → ℝ) (μ₂ : Fin 3 → ℝ), μ₂ 0 = μ₁ 0 → μ₂ 1 = μ₁ 1 / 2 → μ₂ 2 = μ₁ 1 / 2 →
      ∀ (n : ℕ) (x : Fin (n + 1) → Fin 2) (r : Fin n → ℝ),
        dataProb μ₁ K₁ id n x r = dataProb μ₂ K₂ label₂ n x r) ∧
    (∀ m : Fin 2 → ℝ, ∑ s, m s = 1 → ((∀ s', ∑ s, m s * transProb K₁ s s' = m s') ↔ m = d₁)) ∧
    (∀ m : Fin 3 → ℝ, ∑ s, m s = 1 → ((∀ s', ∑ s, m s * transProb K₂ s s' = m s') ↔ m = d₂)) ∧
    (∀ s, meanReward K₁ s = 0) ∧
    (∀ w : Fin 2 → ℝ, 0 ≤ bellmanError d₁ K₁ id γ w ∧ (bellmanError d₁ K₁ id γ w = 0 ↔ w = 0)) ∧
    (∀ w : Fin 2 → ℝ, 1 / (γ ^ 2 + 2) ≤ bellmanError d₂ K₂ label₂ γ w ∧
      (bellmanError d₂ K₂ label₂ γ w = 1 / (γ ^ 2 + 2) ↔
        w = ![-(γ / (γ ^ 2 + 2)), γ / (γ ^ 2 + 2)])) ∧
    (∀ (w : Fin 2 → ℝ) (l : Fin 2), tdUpdate d₁ K₁ id γ w l = tdUpdate d₂ K₂ label₂ γ w l) ∧
    (∀ w : Fin 2 → ℝ, (∀ l, tdUpdate d₁ K₁ id γ w l = 0) ↔ w = 0) ∧
    ¬ ∃ F : (∀ n : ℕ, (Fin (n + 1) → Fin 2) → (Fin n → ℝ) → ℝ) → (Fin 2 → ℝ),
      F (dataProb d₁ K₁ id) = 0 ∧
        F (dataProb d₂ K₂ label₂) = ![-(γ / (γ ^ 2 + 2)), γ / (γ ^ 2 + 2)] := by
  have hpos : (0 : ℝ) < γ ^ 2 + 2 := by positivity
  have h1 : (0 : ℝ) < 1 - γ := by linarith
  have hsq : (0 : ℝ) < (1 - γ) ^ 2 := by positivity
  -- Item 1: the laws of the data agree.
  have hdata : ∀ (μ₁ : Fin 2 → ℝ) (μ₂ : Fin 3 → ℝ), μ₂ 0 = μ₁ 0 → μ₂ 1 = μ₁ 1 / 2 →
      μ₂ 2 = μ₁ 1 / 2 → ∀ (n : ℕ) (x : Fin (n + 1) → Fin 2) (r : Fin n → ℝ),
        dataProb μ₁ K₁ id n x r = dataProb μ₂ K₂ label₂ n x r := by
    intro μ₁ μ₂ h0 h1 h2 n x r
    obtain ⟨e0, e1, e2⟩ := fwd_relation h0 h1 h2 n x r
    rw [dataProb_eq_sum_fwd, dataProb_eq_sum_fwd, Fin.sum_univ_two, Fin.sum_univ_three, e0, e1,
      e2]
    ring
  refine ⟨hdata, fun m hm => ⟨fun h => ?_, ?_⟩, fun m hm => ⟨fun h => ?_, ?_⟩, meanReward₁,
    fun w => ?_, fun w => ?_, fun w l => by rw [tdUpdate₁, tdUpdate₂], fun w => ?_, ?_⟩
  -- Item 2: the stationary laws.
  · have e0 := h 0
    simp only [Fin.sum_univ_two, transProb₁] at e0 hm
    funext i
    fin_cases i <;> simp [d₁] <;> linarith
  · rintro rfl s'
    simp only [Fin.sum_univ_two, transProb₁]
    fin_cases s' <;> simp [d₁] <;> norm_num
  · have e0 := h 0
    have e1 := h 1
    have e2 := h 2
    simp only [Fin.sum_univ_three, transProb₂] at e0 e1 e2 hm
    simp at e0 e1 e2
    funext i
    fin_cases i <;> simp [d₂] <;> linarith
  · rintro rfl s'
    simp only [Fin.sum_univ_three, transProb₂]
    fin_cases s' <;> simp [d₂] <;> norm_num
  -- Item 3: the Bellman error of process 1.
  · rw [bellmanError₁]
    refine ⟨by positivity, fun h => ?_, fun h => by simp [h]⟩
    have ha : (1 - γ) ^ 2 * (w 0 + w 1) ^ 2 = 0 := by
      nlinarith [mul_nonneg hsq.le (sq_nonneg (w 0 + w 1)), sq_nonneg (w 0 - w 1)]
    have hb : (w 0 - w 1) ^ 2 = 0 := by
      nlinarith [mul_nonneg hsq.le (sq_nonneg (w 0 + w 1)), sq_nonneg (w 0 - w 1)]
    have ha' : w 0 + w 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((mul_eq_zero.1 ha).resolve_left hsq.ne')
    have hb' : w 0 - w 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hb
    funext i
    fin_cases i <;> simp <;> linarith
  -- Item 4: the Bellman error of process 2.
  · rw [bellmanError₂]
    have hA : 0 ≤ (1 - γ) ^ 2 * (w 0 + w 1) ^ 2 / 4 := by positivity
    have hB : 0 ≤ (γ ^ 2 + 2) * (w 0 - w 1 + 2 * γ / (γ ^ 2 + 2)) ^ 2 / 8 := by positivity
    have hc : 2 * γ / (γ ^ 2 + 2) = 2 * (γ / (γ ^ 2 + 2)) := by ring
    refine ⟨by linarith, fun h => ?_, fun h => ?_⟩
    · have ha : (1 - γ) ^ 2 * (w 0 + w 1) ^ 2 = 0 := by linarith
      have hb : (w 0 - w 1 + 2 * γ / (γ ^ 2 + 2)) ^ 2 = 0 := by
        have : (γ ^ 2 + 2) * (w 0 - w 1 + 2 * γ / (γ ^ 2 + 2)) ^ 2 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hpos.ne'
      have ha' : w 0 + w 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
        ((mul_eq_zero.1 ha).resolve_left hsq.ne')
      have hb' : w 0 - w 1 + 2 * γ / (γ ^ 2 + 2) = 0 :=
        pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hb
      funext i
      fin_cases i <;> simp <;> linarith
    · subst h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hc]
      ring
  -- Item 5: the temporal-difference updates and their zero.
  · simp only [tdUpdate₁]
    constructor
    · intro h
      have h0 := h 0
      have h1' := h 1
      have hw : w 1 = w 0 := by linarith
      rw [hw] at h0
      have e : (1 - γ) * w 0 = 0 := by linear_combination (-2 : ℝ) * h0
      have hw0 : w 0 = 0 := (mul_eq_zero.1 e).resolve_left h1.ne'
      funext i
      fin_cases i <;> simp [hw0, hw]
    · rintro rfl l
      simp
  -- Item 6: no function of the law of the data finds both minimizers.
  · rintro ⟨F, hF1, hF2⟩
    have hlaw : dataProb d₁ K₁ id = dataProb d₂ K₂ label₂ := by
      funext n x r
      exact hdata d₁ d₂ (by simp [d₁, d₂]) (by norm_num [d₁, d₂]) (by norm_num [d₁, d₂]) n x r
    rw [hlaw, hF2] at hF1
    have h := congrFun hF1 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h
    have : 0 < γ / (γ ^ 2 + 2) := by positivity
    linarith

end Cslib.Algorithms.Lean.MarkovDecision.BellmanErrorUnidentifiable
