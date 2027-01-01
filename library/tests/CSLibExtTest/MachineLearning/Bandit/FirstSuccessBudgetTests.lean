/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.FirstSuccessBudget
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for when one success is enough

* Two strategies, three tries, $p = 1/2$: the least worst-case failure probability is $3/8$, and
  round robin has failure probability $3/8$ when strategy $0$ works.
* One strategy: every policy fails all $n$ tries with probability $(1 - p)^n$.
* Fewer tries than strategies: the balanced failure probability is $1 - np/K$.
* $p = 1$: with three strategies the balanced failure probability is $1/3$ for two tries and $0$
  for three tries, and round robin with two tries fails with probability $1/3$; $p = 0$ gives
  $1$.
* A policy that looks at the history: its sequence law, its failure probability, and a problem
  on which it fails with probability at least $1 - p$.
* The policy that knows the working strategy fails $n$ tries with probability $(1 - p)^n$; with
  $n = mK$ tries the balanced failure probability is that of the informed policy with $m$ tries.
-/

namespace Cslib.MachineLearning.FirstSuccessBudgetTest

open Cslib.MachineLearning.FirstSuccessBudget Finset
open Cslib.Algorithms.Lean.MarkovDecision (IsRowStochastic)

/-! ### Exact numbers -/

/-- **Two strategies, three tries, $p = 1/2$.** The balanced failure probability for $K = 2$
strategies, $n = 3$ tries and $p = 1/2$ is $3/8$. -/
theorem balanced_two_three : balancedFailure 2 3 (1 / 2) = 3 / 8 := by
  norm_num [balancedFailure]

/-- **Round robin on two strategies with three tries.** If only strategy $0$ works, with
probability $1/2$, round robin with a uniformly random start fails all three tries with
probability $3/8$. -/
theorem round_robin_two_three :
    failProb (Pi.single 0 (1 / 2)) 3 (roundRobin 2) = 3 / 8 := by
  rw [(round_robin 2 3).2.2, balanced_two_three]

/-- **The least worst case for two strategies, three tries and $p = 1/2$ is $3/8$.** Over all
policies for two strategies, the least value of the largest failure probability of three tries over
the two problems in which one strategy works with probability $1/2$ is $3/8$. -/
theorem least_worst_two_three :
    IsLeast {w | ∃ π : List (Fin 2) → Fin 2 → ℝ, IsRowStochastic π ∧
        w = univ.sup' univ_nonempty fun i => failProb (Pi.single i (1 / 2)) 3 π} (3 / 8) := by
  rw [← balanced_two_three]
  exact (least_worst_case 2 3 (by norm_num) (by norm_num)).1

/-! ### Degenerate cases -/

/-- **One strategy.** With one strategy that succeeds with probability $p$ at each try, every
policy fails all $n$ tries with probability $(1 - p)^n$, which is the balanced failure probability
for $K = 1$. -/
theorem one_strategy {π : List (Fin 1) → Fin 1 → ℝ} (hπ : IsRowStochastic π) (n : ℕ) (p : ℝ) :
    failProb (Pi.single 0 p) n π = (1 - p) ^ n ∧ balancedFailure 1 n p = (1 - p) ^ n := by
  obtain ⟨-, hQ1, hrep⟩ := random_fixed_sequence hπ n
  refine ⟨?_, by simp [balancedFailure, Nat.mod_one]⟩
  rw [(hrep _).1]
  have h : ∀ s : Fin n → Fin 1, ∏ t, (1 - (Pi.single 0 p : Fin 1 → ℝ) (s t)) = (1 - p) ^ n :=
    fun s => by simp [Subsingleton.elim _ (0 : Fin 1)]
  simp only [h, ← sum_mul, hQ1, one_mul]

/-- **Fewer tries than strategies.** For $n < K$ and real $p$, the balanced expression is $1 -
np/K$. It is a failure probability for $0 \le p \le 1$. -/
theorem fewer_tries (K n : ℕ) [NeZero K] (h : n < K) (p : ℝ) :
    balancedFailure K n p = 1 - n * p / K := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  rw [balancedFailure, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
  field_simp
  ring

/-- **Sure strategies.** For $p = 1$ and three strategies, the balanced failure probability is
$1/3$ for two tries and $0$ for three tries, and round robin with two tries fails with probability
$1/3$ when only strategy $0$ works. -/
theorem sure_strategies : balancedFailure 3 2 1 = 1 / 3 ∧ balancedFailure 3 3 1 = 0 ∧
    failProb (Pi.single 0 1) 2 (roundRobin 3) = 1 / 3 := by
  refine ⟨by norm_num [balancedFailure], by norm_num [balancedFailure], ?_⟩
  rw [(round_robin 3 2).2.2]
  norm_num [balancedFailure]

/-- **Useless strategies.** For $p = 0$, the balanced failure probability is $1$ for every
$K \ge 1$ and every number of tries. -/
theorem useless_strategies (K n : ℕ) [NeZero K] : balancedFailure K n 0 = 1 := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  rw [balancedFailure]
  field_simp
  ring

/-! ### A policy that looks at the history -/

/-- **A policy that looks at the history.** On two strategies: first try strategy $0$ with
probability $1/3$ and strategy $1$ with probability $2/3$; after a failure of strategy $0$ alone,
try strategy $1$; after any other history, choose uniformly. -/
noncomputable def histPolicy (h : List (Fin 2)) : Fin 2 → ℝ :=
  if h = [] then ![1 / 3, 2 / 3] else if h = [0] then ![0, 1] else ![1 / 2, 1 / 2]

/-- The policy that looks at the history gives a law on the two strategies after every history. -/
theorem histPolicy_stochastic : IsRowStochastic histPolicy := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · unfold histPolicy
    split_ifs <;> fin_cases i <;> norm_num
  · unfold histPolicy
    split_ifs <;> norm_num [Fin.sum_univ_two]

/-- **Its sequence law for two tries.** When supplied with a failure after the first choice, the
policy that looks at the history selects $(0, 0)$ with probability $0$ and $(0, 1)$, $(1, 0)$, $(1,
1)$ with probability $1/3$ each. -/
theorem histPolicy_seqLaw :
    seqLaw 2 histPolicy ![0, 0] = 0 ∧ seqLaw 2 histPolicy ![0, 1] = 1 / 3 ∧
      seqLaw 2 histPolicy ![1, 0] = 1 / 3 ∧ seqLaw 2 histPolicy ![1, 1] = 1 / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [seqLaw, histPolicy, Fin.tail]

/-- **Its failure probability for two tries.** If strategy $0$ succeeds with probability $a$ and
strategy $1$ with probability $b$ at each try, the policy that looks at the history fails both
tries with probability $\frac23 (1 - a)(1 - b) + \frac13 (1 - b)^2$. -/
theorem histPolicy_failProb (a b : ℝ) :
    failProb ![a, b] 2 histPolicy = 2 / 3 * (1 - a) * (1 - b) + 1 / 3 * (1 - b) ^ 2 := by
  simp [failProb, Fin.sum_univ_two, histPolicy]
  ring

/-- **Its worst case.** For $0 \le p \le 1$, on one of the two problems in which only one strategy
works, with probability $p$, the policy that looks at the history fails both tries with probability
at least $1 - p$. -/
theorem histPolicy_worst {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ i, 1 - p ≤ failProb (Pi.single i p) 2 histPolicy := by
  have h := (no_better_worst_case histPolicy_stochastic 2 hp0 hp1).2.1
  have hb : balancedFailure (Fintype.card (Fin 2)) 2 p = 1 - p := by
    norm_num [balancedFailure]
  rwa [hb] at h

/-! ### The informed policy -/

/-- **The informed policy.** If only strategy $i$ works, with probability $p$, the policy that
tries only $i$ fails $n$ tries with probability $(1 - p)^n$; with $n = mK$ tries for $K \ge 1$
strategies, the balanced failure probability is $(1 - p)^m$, that of the informed policy with $m$
tries. -/
theorem informed {K : ℕ} [NeZero K] (i : Fin K) (p : ℝ) (n m : ℕ) :
    failProb (Pi.single i p) n (fun _ j => if j = i then 1 else 0) = (1 - p) ^ n ∧
      balancedFailure K (m * K) p = (1 - p) ^ m := by
  have hK0 : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  refine ⟨?_, ?_⟩
  · induction n with
    | zero => simp [failProb]
    | succ n ih =>
      rw [failProb, ih]
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte,
        Pi.single_eq_same]
      ring
  · rw [balancedFailure, Nat.mul_mod_left, Nat.mul_div_cancel _ hK0]
    field_simp
    push_cast
    ring

end Cslib.MachineLearning.FirstSuccessBudgetTest
