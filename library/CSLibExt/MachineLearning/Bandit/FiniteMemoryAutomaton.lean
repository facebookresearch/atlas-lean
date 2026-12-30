/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteMarkovChainConvergence

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A learner with finite memory between two actions

A learner with $2N$ states of memory keeps an action while it is rewarded and moves toward a
switch when it is penalized. How often is it penalized in the long run, and does more memory make
it as good as always playing the better action?

There are two actions $0$ and $1$. In every round, action $a$ is penalized with probability
$c_a \in (0, 1)$ and rewarded otherwise, and the learner is not told $c_0$ or $c_1$. Its states are
the pairs $(a, k)$ of the action $a$ it plays and a depth $k \in \{0, \dots, N - 1\}$. A reward
moves $(a, k)$ one step deeper, to $(a, k + 1)$, and keeps the deepest state $(a, N - 1)$; a penalty
moves $(a, k)$ one step back, to $(a, k - 1)$, and at depth $0$ switches to $(1 - a, 0)$. The state
is then a Markov chain with transition matrix $P$. Write
$w_a(N) = \frac{1}{c_a} \sum_{k < N} \left(\frac{1 - c_a}{c_a}\right)^k$ and
$M(N) = (c_0 w_0(N) + c_1 w_1(N))/(w_0(N) + w_1(N))$. Here "in the long run" means the limit of the
probabilities in round $n$ as $n \to \infty$, not a time average along one run.

* `afterReward`, `afterPenalty`: the moves after a reward and after a penalty.
* `transition`: the transition matrix $P$ on the states.
* `weight`: the weight $w_a(N)$ of action $a$.
* `stationaryLaw`: the law $\pi(a, k) = \frac{1}{c_a}\left(\frac{1 - c_a}{c_a}\right)^k /
  (w_0(N) + w_1(N))$.
* `actionShare`: the share $w_a(N)/(w_0(N) + w_1(N))$ of action $a$.
* `meanPenalty`: the mean penalty $M(N)$.
* `unique_stationary_law`: for $N \ge 1$, $\pi$ is the only vector of sum $1$ with
  $\pi P = \pi$, the probabilities of round $n$ converge to $\pi$ from every start, and the
  probability of a penalty in round $n$ tends to $M(N)$; for $N = 1$,
  $M(1) = 2c_0c_1/(c_0 + c_1)$.
* `more_memory_helps`: for $c_0 < c_1$ and $N \ge 1$, the share of action $0$ grows strictly with
  $N$, $M(N + 1) < M(N)$, and $M(N) < (c_0 + c_1)/2$.
* `long_memory_limit`: for $c_0 < c_1$, $M(N) \to c_0$ exactly when $c_0 \le 1/2$; for
  $c_0 > 1/2$ the limit is $\left(\frac{c_0}{2c_0 - 1} + \frac{c_1}{2c_1 - 1}\right) /
  \left(\frac{1}{2c_0 - 1} + \frac{1}{2c_1 - 1}\right)$, which is larger than $c_0$; for
  $c_0 = c_1$, $M(N) = c_0$ for every $N \ge 1$.

**Reading.** For $c = (1/5, 3/5)$ the learner is penalized in the long run with probability $3/10$
with one state per action, $6/25$ with two and $312/1465$ with three, and the limit is $1/5$. For $N
\ge 1$, one more depth per action lowers the mean penalty when the two actions differ, and changes
nothing when $c_0 = c_1$. When the two actions differ and both are penalized more often than
rewarded, even a long memory does not make the learner as good as always playing the better action:
for $c = (3/5, 4/5)$ the mean penalty tends to $13/20$, not to $3/5$.

## References

* M. L. Tsetlin, *On the behavior of finite automata in random media*, Automation and Remote
  Control 22 (1961), 1210–1219.
* K. S. Narendra and M. A. L. Thathachar, *Learning automata — a survey*, IEEE Transactions on
  Systems, Man, and Cybernetics 4 (1974), 323–334.
* D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American
  Mathematical Society, 2017.
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.FiniteMemoryAutomaton

open Filter Matrix Topology Finset MathlibExt.Probability.FiniteMarkovChainConvergence

variable {N : ℕ}

/-- **Move after a reward.** In the state $(a, k)$, with action $a \in \{0, 1\}$ and depth
$k \in \{0, \dots, N - 1\}$, a reward keeps the action and moves one step deeper, to $(a, k + 1)$;
the deepest state $(a, N - 1)$ stays where it is.

Source: the automaton of M. L. Tsetlin, *On the behavior of finite automata in random media*,
Automation and Remote Control 22 (1961), 1210–1219; the depths are numbered here from the switch. -/
def afterReward (s : Fin 2 × Fin N) : Fin 2 × Fin N :=
  (s.1, if h : s.2.val + 1 < N then ⟨s.2.val + 1, h⟩ else s.2)

/-- **Move after a penalty.** In the state $(a, k)$, with action $a \in \{0, 1\}$ and depth
$k \in \{0, \dots, N - 1\}$, a penalty moves one step back, to $(a, k - 1)$, when $k \ge 1$, and
switches to the other action, to $(1 - a, 0)$, when $k = 0$.

Source: the automaton of M. L. Tsetlin, *On the behavior of finite automata in random media*,
Automation and Remote Control 22 (1961), 1210–1219; the depths are numbered here from the switch. -/
def afterPenalty (s : Fin 2 × Fin N) : Fin 2 × Fin N :=
  if h : s.2.val = 0 then (s.1.rev, s.2) else (s.1, ⟨s.2.val - 1, by omega⟩)

/-- **Transition matrix of the learner.** For penalty probabilities $c_0, c_1$, the entry $P(s, t)$
for a state $s = (a, k)$ is $1 - c_a$ times $1$ if $t$ is the state after a reward, plus $c_a$ times
$1$ if $t$ is the state after a penalty, and $0$ otherwise.

Source: the automaton of M. L. Tsetlin, *On the behavior of finite automata in random media*,
Automation and Remote Control 22 (1961), 1210–1219; the depths are numbered here from the switch. -/
def transition (c : Fin 2 → ℝ) : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ :=
  fun s t => (1 - c s.1) * (if afterReward s = t then 1 else 0) +
    c s.1 * (if afterPenalty s = t then 1 else 0)

/-- **Weight of an action.** For penalty probabilities $c_0, c_1$, a number $N$ of depths and an
action $a$, $w_a(N) = \frac{1}{c_a} \sum_{k < N} \left(\frac{1 - c_a}{c_a}\right)^k$.

Source: the stationary law of the automaton of M. L. Tsetlin, *On the behavior of finite automata in
random media*, Automation and Remote Control 22 (1961), 1210–1219, written here with these weights.
-/
noncomputable def weight (c : Fin 2 → ℝ) (N : ℕ) (a : Fin 2) : ℝ :=
  (c a)⁻¹ * ∑ k ∈ range N, ((1 - c a) / c a) ^ k

/-- **Stationary law of the learner.** For $c_0, c_1 \in (0, 1)$ and $N \ge 1$ depths, the state
$(a, k)$ gets $\frac{1}{c_a}\left(\frac{1 - c_a}{c_a}\right)^k / (w_0(N) + w_1(N))$.

Source: the stationary law of the automaton of M. L. Tsetlin, *On the behavior of finite automata in
random media*, Automation and Remote Control 22 (1961), 1210–1219, in substance. -/
noncomputable def stationaryLaw (c : Fin 2 → ℝ) (N : ℕ) (s : Fin 2 × Fin N) : ℝ :=
  (c s.1)⁻¹ * ((1 - c s.1) / c s.1) ^ (s.2 : ℕ) / (weight c N 0 + weight c N 1)

/-- **Share of an action.** The share of action $a$ is $w_a(N)/(w_0(N) + w_1(N))$, read as $0$ when
the denominator vanishes. For $c_0, c_1 \in (0, 1)$ and $N \ge 1$, this is the mass of its states
under the stationary law.

Source: the stationary law of the automaton of M. L. Tsetlin, *On the behavior of finite automata in
random media*, Automation and Remote Control 22 (1961), 1210–1219, in substance. -/
noncomputable def actionShare (c : Fin 2 → ℝ) (N : ℕ) (a : Fin 2) : ℝ :=
  weight c N a / (weight c N 0 + weight c N 1)

/-- **Mean penalty.** For penalty probabilities $c_0, c_1$ and $N$ depths,
$M(N) = c_0 s_0 + c_1 s_1$, where $s_0$ and $s_1$ are the shares of the two actions.

Source: the mean penalty of the automaton of M. L. Tsetlin, *On the behavior of finite automata in
random media*, Automation and Remote Control 22 (1961), 1210–1219, in substance. -/
noncomputable def meanPenalty (c : Fin 2 → ℝ) (N : ℕ) : ℝ :=
  c 0 * actionShare c N 0 + c 1 * actionShare c N 1

/-! ### Moves of the automaton -/

-- A reward at a depth below the deepest moves one step deeper.
private lemma afterReward_castSucc {n : ℕ} (i : Fin 2) (j : Fin n) :
    afterReward ((i, j.castSucc) : Fin 2 × Fin (n + 1)) = (i, j.succ) := by
  simp [afterReward, Fin.ext_iff]

-- A reward at the deepest depth keeps the state.
private lemma afterReward_last {n : ℕ} (i : Fin 2) :
    afterReward ((i, Fin.last n) : Fin 2 × Fin (n + 1)) = (i, Fin.last n) := by
  simp [afterReward]

-- A penalty above depth `0` moves one step back.
private lemma afterPenalty_succ {n : ℕ} (i : Fin 2) (j : Fin n) :
    afterPenalty ((i, j.succ) : Fin 2 × Fin (n + 1)) = (i, j.castSucc) := by
  simp [afterPenalty, Fin.ext_iff]

-- A penalty at depth `0` switches to the other action.
private lemma afterPenalty_zero {n : ℕ} (i : Fin 2) :
    afterPenalty ((i, 0) : Fin 2 × Fin (n + 1)) = (i.rev, 0) := by
  simp [afterPenalty]

/-! ### Balance of the flows -/

-- If the flows across each cut balance, every test function has the same mean after one step.
private lemma balance {n : ℕ} (c : Fin 2 → ℝ) (p f : Fin 2 × Fin (n + 1) → ℝ)
    (hcut : ∀ i (j : Fin n), c i * p (i, j.succ) = (1 - c i) * p (i, j.castSucc))
    (hsw : c 0 * p (0, 0) = c 1 * p (1, 0)) :
    ∑ s, p s * ((1 - c s.1) * f (afterReward s) + c s.1 * f (afterPenalty s)) =
      ∑ s, p s * f s := by
  have hone : ∀ i : Fin 2, ∑ k : Fin (n + 1), p (i, k) * ((1 - c i) * f (afterReward (i, k)) +
      c i * f (afterPenalty (i, k))) =
      ∑ k : Fin (n + 1), p (i, k) * f (i, k) + c i * p (i, 0) * (f (i.rev, 0) - f (i, 0)) := by
    intro i
    have e1 : ∀ k : Fin (n + 1), p (i, k) * ((1 - c i) * f (afterReward (i, k)) +
        c i * f (afterPenalty (i, k))) = p (i, k) * f (i, k) +
        ((1 - c i) * p (i, k) * (f (afterReward (i, k)) - f (i, k)) +
          c i * p (i, k) * (f (afterPenalty (i, k)) - f (i, k))) := fun k => by ring
    simp only [e1, Finset.sum_add_distrib]
    congr 1
    rw [Fin.sum_univ_castSucc
        (f := fun k => (1 - c i) * p (i, k) * (f (afterReward (i, k)) - f (i, k))),
      Fin.sum_univ_succ (f := fun k => c i * p (i, k) * (f (afterPenalty (i, k)) - f (i, k)))]
    simp only [afterReward_castSucc, afterReward_last, afterPenalty_succ, afterPenalty_zero]
    have e2 : ∀ j : Fin n, c i * p (i, j.succ) * (f (i, j.castSucc) - f (i, j.succ)) =
        -((1 - c i) * p (i, j.castSucc) * (f (i, j.succ) - f (i, j.castSucc))) := fun j => by
      rw [hcut i j]; ring
    simp only [e2, Finset.sum_neg_distrib]
    ring
  have h := hone 0
  have h' := hone 1
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [h, h']
  have h0 : (0 : Fin 2).rev = 1 := rfl
  have h1 : (1 : Fin 2).rev = 0 := rfl
  rw [h0, h1]
  linear_combination (f (1, 0) - f (0, 0)) * hsw

-- A vector whose flows balance across every cut is stationary.
private lemma vecMul_transition {n : ℕ} (c : Fin 2 → ℝ) (p : Fin 2 × Fin (n + 1) → ℝ)
    (hcut : ∀ i (j : Fin n), c i * p (i, j.succ) = (1 - c i) * p (i, j.castSucc))
    (hsw : c 0 * p (0, 0) = c 1 * p (1, 0)) :
    p ᵥ* transition c = p := by
  funext t
  have h := balance c p (fun u => if u = t then 1 else 0) hcut hsw
  simp only [vecMul, dotProduct, transition]
  convert h using 1
  simp

/-! ### The transition matrix -/

section Matrix

variable {n : ℕ} {c : Fin 2 → ℝ}

-- The transition matrix is stochastic.
private lemma transition_mem (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) :
    transition (N := n + 1) c ∈ rowStochastic ℝ (Fin 2 × Fin (n + 1)) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun s t => ?_, fun s => ?_⟩
  · have h := hc s.1
    simp only [transition]
    exact add_nonneg (mul_nonneg (by linarith [h.2]) (by split_ifs <;> norm_num))
      (mul_nonneg h.1.le (by split_ifs <;> norm_num))
  · simp only [transition, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring

-- The entries of the transition matrix are nonnegative.
private lemma transition_nonneg (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1)
    (s t : Fin 2 × Fin (n + 1)) : 0 ≤ transition c s t :=
  (mem_rowStochastic_iff_sum.1 (transition_mem hc)).1 s t

-- A move after a reward has positive probability.
private lemma transition_pos_of_reward (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1)
    (s t : Fin 2 × Fin (n + 1)) (h : afterReward s = t) : 0 < transition c s t := by
  have hs := hc s.1
  have h2 : 0 ≤ c s.1 * (if afterPenalty s = t then (1 : ℝ) else 0) :=
    mul_nonneg hs.1.le (by split_ifs <;> norm_num)
  simp only [transition, h, ↓reduceIte, mul_one]
  linarith [hs.2]

-- A move after a penalty has positive probability.
private lemma transition_pos_of_penalty (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1)
    (s t : Fin 2 × Fin (n + 1)) (h : afterPenalty s = t) : 0 < transition c s t := by
  have hs := hc s.1
  have h2 : 0 ≤ (1 - c s.1) * (if afterReward s = t then (1 : ℝ) else 0) :=
    mul_nonneg (by linarith [hs.2]) (by split_ifs <;> norm_num)
  simp only [transition, h, ↓reduceIte, mul_one]
  linarith [hs.1]

-- Positive entries of powers compose.
private lemma pow_pos_trans (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) {a b : ℕ}
    {x y z : Fin 2 × Fin (n + 1)} (h1 : 0 < (transition c ^ a) x y)
    (h2 : 0 < (transition c ^ b) y z) : 0 < (transition c ^ (a + b)) x z := by
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos h1 h2) (Finset.single_le_sum
    (f := fun m => (transition c ^ a) x m * (transition c ^ b) m z)
    (fun m _ => mul_nonneg (pow_apply_nonneg (transition_nonneg hc) a x m)
      (pow_apply_nonneg (transition_nonneg hc) b m z)) (Finset.mem_univ y))

-- Penalties move from depth `k` to depth `k - r` in `r` steps.
private lemma pow_pos_down (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 2) :
    ∀ r k k' (hk : k < n + 1) (hk' : k' < n + 1), r ≤ k → k' = k - r →
      0 < (transition c ^ r) (i, ⟨k, hk⟩) (i, ⟨k', hk'⟩) := by
  intro r
  induction r with
  | zero =>
    intro k k' hk hk' _ he
    obtain rfl : k' = k := by omega
    simp
  | succ r ih =>
    intro k k' hk hk' hr he
    have h1 := ih k (k - r) hk (by omega) (by omega) rfl
    have h2 : 0 < transition c (i, ⟨k - r, by omega⟩) (i, ⟨k', hk'⟩) :=
      transition_pos_of_penalty hc _ _ (by
        have hne : k - r ≠ 0 := by omega
        simp only [afterPenalty, hne, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq, true_and]
        omega)
    exact pow_pos_trans hc h1 (b := 1) (by rwa [pow_one])

-- Rewards move from depth `0` to depth `min m n` in `m` steps.
private lemma pow_pos_up (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) (j : Fin 2) :
    ∀ m l (hl : l < n + 1), l = min m n →
      0 < (transition c ^ m) (j, ⟨0, by omega⟩) (j, ⟨l, hl⟩) := by
  intro m
  induction m with
  | zero =>
    intro l hl he
    obtain rfl : l = 0 := by omega
    simp
  | succ m ih =>
    intro l hl he
    have h1 := ih (min m n) (by omega) rfl
    have h2 : 0 < transition c (j, ⟨min m n, by omega⟩) (j, ⟨l, hl⟩) :=
      transition_pos_of_reward hc _ _ (by
        simp only [afterReward]
        split_ifs with h
        · simp only [Prod.mk.injEq, Fin.mk.injEq, true_and]; omega
        · simp only [Prod.mk.injEq, Fin.mk.injEq, true_and]; omega)
    exact pow_pos_trans hc h1 (b := 1) (by rwa [pow_one])

-- The transition matrix is primitive: all entries of its power `3n + 3` are positive.
private lemma transition_isPrimitive (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) :
    (transition (N := n + 1) c).IsPrimitive := by
  refine ⟨transition_nonneg hc, 3 * n + 3, by omega, ?_⟩
  have hrr : ∀ a : Fin 2, a.rev.rev = a := by decide
  have hrev : ∀ a b : Fin 2, ¬ b = a → b = a.rev := by decide
  rintro ⟨i, k, hk⟩ ⟨j, l, hl⟩
  have hA := pow_pos_down hc i k k 0 hk (by omega) le_rfl (by omega)
  have hsw : ∀ a : Fin 2, 0 < transition c ((a, ⟨0, by omega⟩) : Fin 2 × Fin (n + 1))
      (a.rev, ⟨0, by omega⟩) :=
    fun a => transition_pos_of_penalty hc _ _ (by simp [afterPenalty])
  obtain ⟨s, hs, hB⟩ : ∃ s, s ≤ 2 ∧
      0 < (transition c ^ s) ((i, ⟨0, by omega⟩) : Fin 2 × Fin (n + 1)) (j, ⟨0, by omega⟩) := by
    by_cases hij : j = i
    · subst hij
      refine ⟨1 + 1, le_rfl, pow_pos_trans hc (y := ((j.rev, ⟨0, by omega⟩) : Fin 2 × Fin (n + 1)))
        ?_ ?_⟩
      · rw [pow_one]; exact hsw j
      · rw [pow_one]
        have := hsw j.rev
        rwa [hrr] at this
    · have hj : j = i.rev := hrev i j hij
      subst hj
      exact ⟨1, by omega, by rw [pow_one]; exact hsw i⟩
  have hC := pow_pos_up hc j (3 * n + 3 - k - s - (n - l)) n (Nat.lt_succ_self n)
    (Nat.min_eq_right (by omega)).symm
  have hD := pow_pos_down hc j (n - l) n l (by omega) hl (by omega) (by omega)
  have h := pow_pos_trans hc (pow_pos_trans hc (pow_pos_trans hc hA hB) hC) hD
  have he : k + s + (3 * n + 3 - k - s - (n - l)) + (n - l) = 3 * n + 3 := by omega
  rwa [he] at h

end Matrix

/-! ### Weights and shares -/

section Weights

variable {c : Fin 2 → ℝ}

-- Weights are positive for `N ≥ 1`.
private lemma weight_pos (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) (hN : 0 < N) (i : Fin 2) :
    0 < weight c N i := by
  have h := hc i
  have hr : 0 ≤ (1 - c i) / c i := div_nonneg (by linarith [h.2]) h.1.le
  refine mul_pos (inv_pos.2 h.1) ?_
  calc (0 : ℝ) < ((1 - c i) / c i) ^ 0 := by simp
    _ ≤ ∑ k ∈ range N, ((1 - c i) / c i) ^ k :=
      Finset.single_le_sum (fun k _ => pow_nonneg hr k) (Finset.mem_range.2 hN)

-- The stationary law of one action sums to its share.
private lemma sum_stationaryLaw (i : Fin 2) :
    ∑ k : Fin N, stationaryLaw c N (i, k) = actionShare c N i := by
  simp only [stationaryLaw, actionShare, weight]
  rw [← Finset.sum_div, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k => ((1 - c i) / c i) ^ k) N]

-- The shares of the two actions add up to one.
private lemma actionShare_add (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) (hN : 0 < N) :
    actionShare c N 0 + actionShare c N 1 = 1 := by
  have h0 := weight_pos hc hN 0
  have h1 := weight_pos hc hN 1
  simp only [actionShare]
  field_simp

-- The mean penalty in terms of the share of action 0.
private lemma meanPenalty_eq (hc : ∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) (hN : 0 < N) :
    meanPenalty c N = c 1 - (c 1 - c 0) * actionShare c N 0 := by
  have h := actionShare_add hc hN
  simp only [meanPenalty]
  linear_combination c 1 * h

end Weights

/-- **For penalty probabilities in $(0, 1)$ and $N \ge 1$ depths, the stationary law is the only
vector of sum $1$ fixed by $P$, and the round-$n$ probabilities converge to it from every start.**
Let $c_0, c_1 \in (0, 1)$, let $N \ge 1$, let $P$ be the transition matrix and $\pi$ the
stationary law, with weights $w_a = w_a(N)$. Then:
1. $\pi \ge 0$, $\sum_s \pi(s) = 1$ and $\pi P = \pi$;
2. every vector $v$ on the states with $\sum_s v(s) = 1$ and $v P = v$ is $\pi$, also when $v$ is
   not assumed nonnegative;
3. for all states $s, t$, $P^n(s, t) \to \pi(t)$ as $n \to \infty$;
4. $\pi$ gives the states of action $a$ the mass $w_a/(w_0 + w_1)$;
5. the mean penalty under $\pi$, $\sum_t \pi(t) c_{a(t)}$ with $a(t)$ the action of $t$, is $M(N)$;
6. from every state $s$, the probability $\sum_t P^n(s, t) c_{a(t)}$ of a penalty in round $n$
   tends to $M(N)$ as $n \to \infty$;
7. for $N = 1$, $M(1) = 2c_0c_1/(c_0 + c_1)$, the harmonic mean of $c_0$ and $c_1$.

Source: the automaton and its stationary law are in substance in M. L. Tsetlin, *On the behavior of
finite automata in random media*, Automation and Remote Control 22 (1961), 1210–1219. Items 2, 3 and
6 follow from the convergence theorem for primitive stochastic matrices of D. A. Levin, Y. Peres and
E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society, 2017,
Theorem 4.9, applied once all entries of $P^{3N}$ are shown positive here. -/
theorem unique_stationary_law {c : Fin 2 → ℝ} (hc : ∀ a, c a ∈ Set.Ioo (0 : ℝ) 1) (hN : 0 < N) :
    ((∀ s, 0 ≤ stationaryLaw c N s) ∧ ∑ s, stationaryLaw c N s = 1 ∧
      stationaryLaw c N ᵥ* transition c = stationaryLaw c N) ∧
    (∀ π : Fin 2 × Fin N → ℝ, ∑ s, π s = 1 → π ᵥ* transition c = π →
      π = stationaryLaw c N) ∧
    (∀ s t : Fin 2 × Fin N,
      Tendsto (fun n => (transition c ^ n) s t) atTop (𝓝 (stationaryLaw c N t))) ∧
    (∀ a, ∑ k, stationaryLaw c N (a, k) = actionShare c N a) ∧
    ∑ t, stationaryLaw c N t * c t.1 = meanPenalty c N ∧
    (∀ s : Fin 2 × Fin N, Tendsto (fun n => ∑ t, (transition c ^ n) s t * c t.1) atTop
      (𝓝 (meanPenalty c N))) ∧
    (N = 1 → meanPenalty c N = 2 * c 0 * c 1 / (c 0 + c 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hZ : 0 < weight c (n + 1) 0 + weight c (n + 1) 1 :=
    add_pos (weight_pos hc hN 0) (weight_pos hc hN 1)
  have hnn : ∀ s, 0 ≤ stationaryLaw c (n + 1) s := by
    intro s
    have h := hc s.1
    have hr : 0 ≤ (1 - c s.1) / c s.1 := div_nonneg (by linarith [h.2]) h.1.le
    exact div_nonneg (mul_nonneg (inv_pos.2 h.1).le (pow_nonneg hr _)) hZ.le
  have hsum : ∑ s, stationaryLaw c (n + 1) s = 1 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, sum_stationaryLaw, sum_stationaryLaw]
    exact actionShare_add hc hN
  have hstat : stationaryLaw c (n + 1) ᵥ* transition c = stationaryLaw c (n + 1) := by
    refine vecMul_transition c _ (fun i j => ?_) ?_
    · have h := (hc i).1.ne'
      simp only [stationaryLaw, Fin.val_succ, Fin.val_castSucc, pow_succ]
      field_simp
    · have h0 := (hc 0).1.ne'
      have h1 := (hc 1).1.ne'
      simp only [stationaryLaw, Fin.val_zero, pow_zero]
      field_simp
  have hmean : ∑ t, stationaryLaw c (n + 1) t * c t.1 = meanPenalty c (n + 1) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_mul, sum_stationaryLaw,
      meanPenalty]
    ring
  refine ⟨⟨hnn, hsum, hstat⟩, fun π hπ1 hπ => ?_, fun s t => ?_, sum_stationaryLaw, hmean,
    fun s => ?_, fun h1 => ?_⟩
  · exact (stationary_unique (transition_mem hc) (transition_isPrimitive hc) hnn hsum hstat
      hπ1 hπ).symm
  · exact tendsto_pow_apply (transition_mem hc) (transition_isPrimitive hc) hnn hsum hstat s t
  · rw [← hmean]
    exact tendsto_finsetSum _ fun t _ => (tendsto_pow_apply (transition_mem hc)
      (transition_isPrimitive hc) hnn hsum hstat s t).mul_const (c t.1)
  · obtain rfl : n = 0 := by omega
    have h0 := (hc 0).1.ne'
    have h1 := (hc 1).1.ne'
    have h2 : c 0 + c 1 ≠ 0 := by linarith [(hc 0).1, (hc 1).1]
    simp only [meanPenalty, actionShare, weight, zero_add, Finset.range_one,
      Finset.sum_singleton, pow_zero, mul_one]
    field_simp
    linear_combination 2 * mul_inv_cancel₀ h2

/-! ### More memory -/

-- With ratios `0 < b < a`, the ratio of the partial geometric sums of `b` and `a` decreases.
private lemma geom_ratio_step {a b : ℝ} (hb : 0 < b) (hba : b < a) {N : ℕ} (hN : 0 < N) :
    (∑ k ∈ range N, a ^ k) * ∑ k ∈ range (N + 1), b ^ k <
      (∑ k ∈ range (N + 1), a ^ k) * ∑ k ∈ range N, b ^ k := by
  have h1 : (∑ k ∈ range N, a ^ k) * b ^ N < a ^ N * ∑ k ∈ range N, b ^ k := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hN⟩ fun k hk => ?_
    have hk' : k < N := Finset.mem_range.1 hk
    have e1 : a ^ N = a ^ k * a ^ (N - k) := (pow_mul_pow_sub a hk'.le).symm
    have e2 : b ^ N = b ^ k * b ^ (N - k) := (pow_mul_pow_sub b hk'.le).symm
    rw [e1, e2]
    have hab : b ^ (N - k) < a ^ (N - k) := pow_lt_pow_left₀ hba hb.le (by omega)
    have hpos : 0 < a ^ k * b ^ k := mul_pos (pow_pos (hb.trans hba) k) (pow_pos hb k)
    nlinarith
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  linear_combination h1

/-- **For penalty probabilities $0 < c_0 < c_1 < 1$ and $N \ge 1$ depths, one more depth strictly
raises the share of action $0$ and strictly lowers the mean penalty, which is below
$(c_0 + c_1)/2$.** Number the actions so that action $0$ is penalized less often, and let
$0 < c_0 < c_1 < 1$ and $N \ge 1$. Then:
1. the share of action $0$ is strictly larger with $N + 1$ depths than with $N$;
2. $M(N + 1) < M(N)$;
3. $M(N) < (c_0 + c_1)/2$, the mean penalty of a choice of each action with probability $1/2$.

Source: item 3, the learner doing better than a choice with probabilities $1/2$, is in substance in
M. L. Tsetlin, *On the behavior of finite automata in random media*, Automation and Remote Control
22 (1961), 1210–1219, and in K. S. Narendra and M. A. L. Thathachar, *Learning automata — a
survey*, IEEE Transactions on Systems, Man, and Cybernetics 4 (1974), 323–334. Items 1 and 2, the
strict gain from every extra depth, are derived here. -/
theorem more_memory_helps {c : Fin 2 → ℝ} (hc : ∀ a, c a ∈ Set.Ioo (0 : ℝ) 1)
    (h01 : c 0 < c 1) (hN : 0 < N) :
    actionShare c N 0 < actionShare c (N + 1) 0 ∧
      meanPenalty c (N + 1) < meanPenalty c N ∧ meanPenalty c N < (c 0 + c 1) / 2 := by
  have hc0 := hc 0
  have hc1 := hc 1
  set a := (1 - c 0) / c 0 with ha
  set b := (1 - c 1) / c 1 with hb
  have hb0 : 0 < b := div_pos (by linarith [hc1.2]) hc1.1
  have hba : b < a := by
    rw [ha, hb, div_lt_div_iff₀ hc1.1 hc0.1]
    nlinarith
  have hw0 : ∀ M, weight c M 0 = (c 0)⁻¹ * ∑ k ∈ range M, a ^ k := fun M => rfl
  have hw1 : ∀ M, weight c M 1 = (c 1)⁻¹ * ∑ k ∈ range M, b ^ k := fun M => rfl
  have hshare : actionShare c N 0 < actionShare c (N + 1) 0 := by
    have hZ := add_pos (weight_pos hc hN 0) (weight_pos hc hN 1)
    have hZ' := add_pos (weight_pos hc (Nat.succ_pos N) 0) (weight_pos hc (Nat.succ_pos N) 1)
    simp only [actionShare]
    rw [div_lt_div_iff₀ hZ hZ']
    have key := geom_ratio_step hb0 hba hN
    have hk : weight c N 0 * weight c (N + 1) 1 < weight c (N + 1) 0 * weight c N 1 := by
      rw [hw0, hw0, hw1, hw1]
      have hp : 0 < (c 0)⁻¹ * (c 1)⁻¹ := mul_pos (inv_pos.2 hc0.1) (inv_pos.2 hc1.1)
      nlinarith [mul_lt_mul_of_pos_left key hp]
    linear_combination hk
  refine ⟨hshare, ?_, ?_⟩
  · rw [meanPenalty_eq hc hN, meanPenalty_eq hc (Nat.succ_pos N)]
    nlinarith
  · have hwlt : weight c N 1 < weight c N 0 := by
      rw [hw0, hw1]
      have hle : ∑ k ∈ range N, b ^ k ≤ ∑ k ∈ range N, a ^ k :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ hb0.le hba.le k
      have hpos : 0 < ∑ k ∈ range N, b ^ k :=
        lt_of_lt_of_le (by simp) (Finset.single_le_sum (f := fun k => b ^ k)
          (fun k _ => pow_nonneg hb0.le k) (Finset.mem_range.2 hN))
      have hinv : (c 1)⁻¹ < (c 0)⁻¹ := (inv_lt_inv₀ hc1.1 hc0.1).2 h01
      nlinarith [mul_le_mul_of_nonneg_left hle (inv_pos.2 hc0.1).le]
    have hhalf : 1 / 2 < actionShare c N 0 := by
      have hZ := add_pos (weight_pos hc hN 0) (weight_pos hc hN 1)
      simp only [actionShare]
      rw [lt_div_iff₀ hZ]
      linarith
    rw [meanPenalty_eq hc hN]
    nlinarith

/-! ### Long memory -/

/-- **For penalty probabilities $c_0 < c_1$ in $(0, 1)$, the mean penalty tends to $c_0$ as the
number of depths grows exactly when $c_0 \le 1/2$, and to a larger limit when $c_0 > 1/2$; for
$c_0 = c_1$ it is $c_0$ for every $N \ge 1$.** Let $c_0, c_1 \in (0, 1)$ and write $L =
\left(\frac{c_0}{2c_0 - 1} + \frac{c_1}{2c_1 - 1}\right) / \left(\frac{1}{2c_0 - 1} +
\frac{1}{2c_1 - 1}\right)$.
1. If $c_0 < c_1$ and $c_0 \le 1/2$, then $M(N) \to c_0$ as $N \to \infty$, also when
   $c_0 = 1/2$.
2. If $c_0 < c_1$ and $c_0 > 1/2$, then $M(N) \to L$ as $N \to \infty$, and $c_0 < L$.
3. If $c_0 < c_1$, then $M(N) \to c_0$ if and only if $c_0 \le 1/2$.
4. If $c_0 = c_1$, then $M(N) = c_0$ for every $N \ge 1$.

Source: that the mean penalty tends to the smaller penalty probability when it is below $1/2$ is in
substance in M. L. Tsetlin, *On the behavior of finite automata in random media*, Automation and
Remote Control 22 (1961), 1210–1219. The boundary case $c_0 = 1/2$ and the limit $L$ for $c_0 > 1/2$
are derived here. -/
theorem long_memory_limit {c : Fin 2 → ℝ} (hc : ∀ a, c a ∈ Set.Ioo (0 : ℝ) 1) :
    (c 0 < c 1 → c 0 ≤ 1 / 2 → Tendsto (meanPenalty c) atTop (𝓝 (c 0))) ∧
    (c 0 < c 1 → 1 / 2 < c 0 →
      Tendsto (meanPenalty c) atTop (𝓝 ((c 0 / (2 * c 0 - 1) + c 1 / (2 * c 1 - 1)) /
        (1 / (2 * c 0 - 1) + 1 / (2 * c 1 - 1)))) ∧
      c 0 < (c 0 / (2 * c 0 - 1) + c 1 / (2 * c 1 - 1)) /
        (1 / (2 * c 0 - 1) + 1 / (2 * c 1 - 1))) ∧
    (c 0 < c 1 → (Tendsto (meanPenalty c) atTop (𝓝 (c 0)) ↔ c 0 ≤ 1 / 2)) ∧
    (c 0 = c 1 → ∀ N, 0 < N → meanPenalty c N = c 0) := by
  have hc0 := hc 0
  have hc1 := hc 1
  have hform : ∀ M, meanPenalty c M =
      (c 0 * weight c M 0 + c 1 * weight c M 1) / (weight c M 0 + weight c M 1) := fun M => by
    simp only [meanPenalty, actionShare]
    ring
  -- equal penalty probabilities
  have hd : c 0 = c 1 → ∀ N, 0 < N → meanPenalty c N = c 0 := by
    intro h N hN
    have hw : weight c N 1 = weight c N 0 := by simp only [weight, h]
    have h0 := weight_pos hc hN 0
    rw [hform, hw, ← h, div_eq_iff (ne_of_gt (by linarith))]
    ring
  -- the weights converge when the penalty probability is above one half
  have hgeom : ∀ i, 1 / 2 < c i →
      Tendsto (fun M => weight c M i) atTop (𝓝 (1 / (2 * c i - 1))) := by
    intro i hi
    have h := hc i
    have hr0 : 0 ≤ (1 - c i) / c i := div_nonneg (by linarith [h.2]) h.1.le
    have hr1 : (1 - c i) / c i < 1 := by
      rw [div_lt_one h.1]
      linarith
    have hlim := ((hasSum_geometric_of_lt_one hr0 hr1).tendsto_sum_nat).const_mul (c i)⁻¹
    have hne : 1 - (1 - c i) / c i = (2 * c i - 1) / c i := by
      field_simp
      ring
    have h2 : 2 * c i - 1 ≠ 0 := by linarith
    have he : (c i)⁻¹ * (1 - (1 - c i) / c i)⁻¹ = 1 / (2 * c i - 1) := by
      rw [hne, inv_div]
      field_simp
    rw [← he]
    exact hlim
  -- above one half
  have hb : c 0 < c 1 → 1 / 2 < c 0 →
      Tendsto (meanPenalty c) atTop (𝓝 ((c 0 / (2 * c 0 - 1) + c 1 / (2 * c 1 - 1)) /
        (1 / (2 * c 0 - 1) + 1 / (2 * c 1 - 1)))) ∧
      c 0 < (c 0 / (2 * c 0 - 1) + c 1 / (2 * c 1 - 1)) /
        (1 / (2 * c 0 - 1) + 1 / (2 * c 1 - 1)) := by
    intro h01 hhalf
    have hhalf1 : 1 / 2 < c 1 := by linarith
    have hA : 0 < 1 / (2 * c 0 - 1) := div_pos one_pos (by linarith)
    have hB : 0 < 1 / (2 * c 1 - 1) := div_pos one_pos (by linarith)
    have e0 : c 0 / (2 * c 0 - 1) = c 0 * (1 / (2 * c 0 - 1)) := by ring
    have e1 : c 1 / (2 * c 1 - 1) = c 1 * (1 / (2 * c 1 - 1)) := by ring
    refine ⟨?_, ?_⟩
    · have hnum := ((hgeom 0 hhalf).const_mul (c 0)).add ((hgeom 1 hhalf1).const_mul (c 1))
      have hden := (hgeom 0 hhalf).add (hgeom 1 hhalf1)
      have hlim := hnum.div hden (ne_of_gt (add_pos hA hB))
      rw [e0, e1, show meanPenalty c = fun M =>
        (c 0 * weight c M 0 + c 1 * weight c M 1) / (weight c M 0 + weight c M 1) from
          funext hform]
      exact hlim
    · rw [lt_div_iff₀ (add_pos hA hB), e0, e1]
      nlinarith [mul_lt_mul_of_pos_right h01 hB]
  -- at or below one half
  have ha : c 0 < c 1 → c 0 ≤ 1 / 2 → Tendsto (meanPenalty c) atTop (𝓝 (c 0)) := by
    intro h01 hhalf
    set a := (1 - c 0) / c 0 with ha_def
    set b := (1 - c 1) / c 1 with hb_def
    have hb0 : 0 < b := div_pos (by linarith [hc1.2]) hc1.1
    have hba : b < a := by
      rw [ha_def, hb_def, div_lt_div_iff₀ hc1.1 hc0.1]
      nlinarith
    have ha1 : 1 ≤ a := by
      rw [ha_def, le_div_iff₀ hc0.1]
      linarith
    have ha0 : 0 < a := lt_of_lt_of_le one_pos ha1
    set t := b / a with ht_def
    have ht0 : 0 ≤ t := div_nonneg hb0.le ha0.le
    have ht1 : t < 1 := by
      rw [ht_def, div_lt_one ha0]
      exact hba
    -- Chebyshev's sum inequality for the increasing powers of `a` and decreasing powers of `t`
    have hcheb : ∀ M : ℕ, (M : ℝ) * ∑ k ∈ range M, b ^ k ≤
        (∑ k ∈ range M, a ^ k) * ∑ k ∈ range M, t ^ k := by
      intro M
      have hmono : Monotone (fun k : Fin M => a ^ (k : ℕ)) :=
        fun x y hxy => pow_le_pow_right₀ ha1 hxy
      have hanti : Antitone (fun k : Fin M => t ^ (k : ℕ)) :=
        fun x y hxy => pow_le_pow_of_le_one ht0 ht1.le hxy
      have h := (hmono.antivary hanti).card_mul_sum_le_sum_mul_sum
      rw [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k => a ^ k * t ^ k) M,
        Fin.sum_univ_eq_sum_range (fun k => a ^ k) M,
        Fin.sum_univ_eq_sum_range (fun k => t ^ k) M] at h
      have hbk : ∀ k : ℕ, a ^ k * t ^ k = b ^ k := fun k => by
        rw [← mul_pow, ht_def, mul_div_cancel₀ _ ha0.ne']
      simpa only [hbk] using h
    have hup : ∀ M : ℕ, 0 < M →
        meanPenalty c M ≤ c 0 + (c 1 - c 0) * (c 0 / c 1) * (1 - t)⁻¹ / M := by
      intro M hM
      have hw0 := weight_pos hc hM 0
      have hw1 := weight_pos hc hM 1
      have hSa : 0 < ∑ k ∈ range M, a ^ k := by
        have : weight c M 0 = (c 0)⁻¹ * ∑ k ∈ range M, a ^ k := rfl
        rw [this] at hw0
        exact pos_of_mul_pos_right hw0 (inv_pos.2 hc0.1).le
      have hSt : ∑ k ∈ range M, t ^ k ≤ (1 - t)⁻¹ :=
        sum_le_hasSum _ (fun k _ => pow_nonneg ht0 k) (hasSum_geometric_of_lt_one ht0 ht1)
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have hq : (∑ k ∈ range M, b ^ k) / (∑ k ∈ range M, a ^ k) ≤ (1 - t)⁻¹ / M := by
        rw [div_le_div_iff₀ hSa hM']
        nlinarith [hcheb M, mul_le_mul_of_nonneg_left hSt hSa.le]
      have hmp : meanPenalty c M =
          c 0 + (c 1 - c 0) * (weight c M 1 / (weight c M 0 + weight c M 1)) := by
        rw [hform]
        field_simp
        ring
      have hsh : weight c M 1 / (weight c M 0 + weight c M 1) ≤
          (c 0 / c 1) * ((∑ k ∈ range M, b ^ k) / (∑ k ∈ range M, a ^ k)) := by
        have e : (c 0 / c 1) * ((∑ k ∈ range M, b ^ k) / (∑ k ∈ range M, a ^ k)) =
            weight c M 1 / weight c M 0 := by
          have h0 := hc0.1.ne'
          have h1 := hc1.1.ne'
          have h2 := hSa.ne'
          rw [show weight c M 1 = (c 1)⁻¹ * ∑ k ∈ range M, b ^ k from rfl,
            show weight c M 0 = (c 0)⁻¹ * ∑ k ∈ range M, a ^ k from rfl]
          field_simp
        rw [e]
        exact div_le_div_of_nonneg_left hw1.le hw0 (by linarith)
      have hfin := mul_le_mul_of_nonneg_left
        (hsh.trans (mul_le_mul_of_nonneg_left hq (div_nonneg hc0.1.le hc1.1.le)))
        (by linarith : (0 : ℝ) ≤ c 1 - c 0)
      rw [hmp]
      calc c 0 + (c 1 - c 0) * (weight c M 1 / (weight c M 0 + weight c M 1))
          ≤ c 0 + (c 1 - c 0) * ((c 0 / c 1) * ((1 - t)⁻¹ / M)) := by linarith
        _ = c 0 + (c 1 - c 0) * (c 0 / c 1) * (1 - t)⁻¹ / M := by ring
    have hlow : ∀ M : ℕ, 0 < M → c 0 ≤ meanPenalty c M := by
      intro M hM
      have hw0 := weight_pos hc hM 0
      have hw1 := weight_pos hc hM 1
      rw [meanPenalty_eq hc hM]
      have : actionShare c M 0 ≤ 1 := by
        simp only [actionShare]
        rw [div_le_one (by linarith)]
        linarith
      nlinarith
    have hlim : Tendsto (fun M : ℕ => c 0 + (c 1 - c 0) * (c 0 / c 1) * (1 - t)⁻¹ / M) atTop
        (𝓝 (c 0)) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat
        ((c 1 - c 0) * (c 0 / c 1) * (1 - t)⁻¹)).const_add (c 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (eventually_atTop.2 ⟨1, fun M hM => hlow M hM⟩)
      (eventually_atTop.2 ⟨1, fun M hM => hup M hM⟩)
  refine ⟨ha, hb, fun h01 => ⟨fun h => ?_, ha h01⟩, hd⟩
  by_contra hgt
  obtain ⟨hlim, hlt⟩ := hb h01 (not_le.1 hgt)
  exact absurd (tendsto_nhds_unique h hlim) (ne_of_lt hlt)

end Cslib.MachineLearning.Bandit.FiniteMemoryAutomaton
