/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Data.List.Range
public import MathlibExt.Analysis.SpecificLimits.DiscountedSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Vector.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Planning in a deterministic simulator by optimism

A deterministic simulator gives the reward of every action after every sequence of actions. A
planner that may call it $n$ times explores the tree of the sequences of actions: which sequences
should it try, and how good is the best plan it finds? Is it better than trying all sequences of
one length?

The nodes are the finite words $w$ of actions, $|w|$ is the length of $w$ and $\rho(w)$ is the
reward of the last action of a nonempty word $w$ after the actions before it, a number in $[0, 1]$.
For $0 \le \gamma < 1$, the reward collected along $w$ is $u(w) = \sum_{i=1}^{|w|} \gamma^{i-1}
\rho(w_1 \cdots w_i)$, and every infinite sequence of actions that begins with $w$ has value between
$u(w)$ and $b(w) = u(w) + \gamma^{|w|}/(1 - \gamma)$. The optimistic planner starts from the root,
the empty word, as the only leaf, and expands at each step a leaf of largest $b$, which adds its
children (one call of the simulator gives the rewards of the children); ties are broken arbitrarily.
With infinitely many actions a run cannot continue past a tree without a leaf of largest $b$.

* `collected`, `optimisticBound`: the reward $u(w)$ collected along a word and the bound
  $b(w)$.
* `prefixOf`, `sequenceValue`, `bestValue`: the prefixes of an infinite action sequence, its value
  $\sum_{t\ge0}\gamma^t\rho(\alpha_0\cdots\alpha_t)$ and the supremum $V^*$ of the values, read as
  $0$ when there is no action.
* `wordTree`, `IsWordLeaf`, `IsOptimisticRun`: the trees of words after each expansion, their
  leaves, and the runs of the optimistic planner.
* `maxExpandedDepth`: the largest length $d_n$ of a word expanded in the first $n$ steps, with
  $d_0 = 0$.
* `nearOptimalCount`: the number $N_d$ of words $w$ of length $d$ with $V^* - u(w) \le \gamma^d/(1 -
  \gamma)$, read as $0$ if there are infinitely many.
* `expanded_words_promising`: for rewards in $[0, 1]$ and $0 \le \gamma < 1$, every word $w$
  expanded by a run has $V^* - u(w) \le \gamma^{|w|}/(1 - \gamma)$.
* `loss_le`: for rewards in $[0, 1]$, $0 \le \gamma < 1$ and $n \ge 1$ expansions, some expanded
  word of length $d_n$, and every word $w$ of the tree of largest $u$, has
  $V^* - u(w) \le \gamma^{d_n}/(1 - \gamma)$, and every infinite sequence that begins with a word of
  the tree of largest $u$ has value at least $V^* - \gamma^{d_n}/(1 - \gamma)$.
* `card_le_sum_nearOptimalCount`: for finitely many actions, at least one, rewards in $[0, 1]$
  and $0 \le \gamma < 1$, a run with $n$ expansions has $n \le \sum_{d \le d_n} N_d$, with
  $N_d$ the number of words $v$ of length $d$ with $V^* - u(v) \le \gamma^d/(1 - \gamma)$.
* `loss_of_nearOptimalCount_le`: for finitely many actions, at least one, rewards in $[0, 1]$,
  $0 < \gamma < 1$ and $n \ge 1$, a word of the tree of largest $u$ has
  $V^* - u(w) \le \gamma^{n/C - 1}/(1 - \gamma)$ if every $N_d \le C$, $C$ an integer, and
  $V^* - u(w) \le (n(\kappa - 1)/(C \kappa))^{-\log(1/\gamma) / \log \kappa}/(1 - \gamma)$ if
  every $N_d \le C \kappa^d$ with $\kappa > 1$, with $N_d$ the number of words $v$ of length $d$
  with $V^* - u(v) \le \gamma^d/(1 - \gamma)$.
* `straight_line`: for $0 < \gamma < 1$ and rewards $1$ as long as only one action $a_0$ has been
  played and $0$ otherwise, $V^* = 1/(1 - \gamma)$, every run expands $a_0^t$ at step $t$, the word
  $a_0^n$, which the tree after $n$ expansions contains, has
  $V^* - u(a_0^n) = \gamma^n/(1 - \gamma)$, and every word of length at most $d$ has
  $V^* - u(w) \ge \gamma^d/(1 - \gamma)$.
* `level_by_level`: for $K$ actions, if every word shorter than the word $e_t$ expanded at step $t$
  was expanded before step $t$, then $t \ge \sum_{i < |e_t|} K^i$.

**Reading.**

For rewards in $[0, 1]$ given by a deterministic simulator and $0 \le \gamma < 1$, every word $w$
that the optimistic planner expands has $b(w) \ge V^*$: its collected reward and the largest
possible remaining reward do not rule it out. With $K$ actions, one expansion calls the simulator
once, for the $K$ rewards of the children of a word. After $n \ge 1$ expansions, every infinite
sequence of actions that begins with a word of the tree of largest collected reward has a value at
least $V^* - \gamma^{d_n}/(1 - \gamma)$, $d_n$ the largest length of an expanded word.

For finitely many actions, at least one, the number of expansions is at most $\sum_{d \le d_n} N_d$,
with $N_d$ the number of words $v$ of length $d$ with $V^* - u(v) \le \gamma^d/(1 - \gamma)$. For $0
< \gamma < 1$: if $N_d \le C$ for every $d$, with an integer $C$, the loss of a word of the tree of
largest collected reward is at most $\gamma^{n/C - 1}/(1 - \gamma)$; if $N_d \le C \kappa^d$ with
$\kappa > 1$, it is at most a constant times $n^{-\log(1/\gamma)/\log \kappa}$. With $K \ge 2$
actions, $N_d \le K^d$ always (a test).

On the straight line (rewards $1$ as long as only one action $a_0$ has been played, $0$ otherwise)
with $K = 2$ actions, $\gamma = 9/10$ and $1000$ expansions, the optimistic planner finds the word
$a_0^{1000}$, which loses $V^* - u = 0.9^{1000}/0.1 \approx 1.7 \cdot 10^{-45}$. A planner that
expands the words level by level has, after $1000$ expansions, expanded only words of length at most
$9$, so every word $w$ of its tree loses $V^* - u(w) \ge 0.9^{10}/0.1 \approx 3.49$.

**Not claimed:** random transitions or rewards, the best possible planner, or the time needed to
find a leaf of largest $b$.

## References

* J.-F. Hren and R. Munos, *Optimistic Planning of Deterministic Systems*, Recent Advances in
  Reinforcement Learning (EWRL 2008), Springer (not read; unverified).
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129, Section
  3.3.1, Corollary 3.3 for the loss of DOO (not read; unverified).
* R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its
  smoothness*, Advances in Neural Information Processing Systems 24 (NeurIPS 2011), Corollary 1, for
  the loss of DOO in the case of the exponent $0$ (not read; unverified).
-/

@[expose] public section

open Finset MathlibExt.DiscountedSum

namespace Cslib.Algorithms.Lean.MarkovDecision.OptimisticDeterministicPlanning

variable {A : Type*}

/-- **The reward collected along a word.** For a type $A$ of actions, rewards
$\rho : A^* \to \mathbb R$ on the finite words of actions (the reward of the last action of a
nonempty word after the actions before it) and a real $\gamma$, the reward collected along a word
$w = w_1 \cdots w_m$ is $u(w) = \sum_{i=1}^{m} \gamma^{i-1} \rho(w_1 \cdots w_i)$, with $u = 0$
for the empty word and $\gamma^0 = 1$.

Source: the partial discounted return of J.-F. Hren and R. Munos, *Optimistic Planning of
Deterministic Systems*, EWRL 2008 (not read; unverified), written on words. -/
noncomputable def collected (ρ : List A → ℝ) (γ : ℝ) (w : List A) : ℝ :=
  ∑ k ∈ range w.length, γ ^ k * ρ (w.take (k + 1))

/-- **The optimistic bound of a word.** For rewards $\rho$ on the finite words of actions, a real
$\gamma$ and a word $w$ of length $|w|$, the optimistic bound of $w$ is
$b(w) = u(w) + \gamma^{|w|}/(1 - \gamma)$, where $u(w)$ is the reward collected along $w$ and
$x/0 = 0$.

Source: the bound of the optimistic planner of J.-F. Hren and R. Munos, *Optimistic Planning of
Deterministic Systems*, Recent Advances in Reinforcement Learning (EWRL 2008), Springer (not read;
unverified). -/
noncomputable def optimisticBound (ρ : List A → ℝ) (γ : ℝ) (w : List A) : ℝ :=
  collected ρ γ w + γ ^ w.length / (1 - γ)

/-- **The prefix of an infinite sequence of actions.** For an infinite sequence of actions
$\alpha = \alpha_0 \alpha_1 \cdots$ and an integer $n \ge 0$, the word
$\alpha_0 \cdots \alpha_{n-1}$ of its first $n$ actions, empty for $n = 0$.

Source: introduced here. -/
def prefixOf (α : ℕ → A) (n : ℕ) : List A := (List.range n).map α

/-- **The value of an infinite sequence of actions.** For rewards $\rho$ on the finite words of
actions, a real $\gamma$ and an infinite sequence of actions
$\alpha = \alpha_0 \alpha_1 \cdots$, the value of $\alpha$ is
$\sum_{t \ge 0} \gamma^t \rho(\alpha_0 \cdots \alpha_t)$ when the series is summable, and $0$
otherwise. For rewards in $[0, 1]$ and $0 \le \gamma < 1$ the series is summable
and the value lies in $[0, 1/(1 - \gamma)]$.

Source: the discounted return of an action sequence in J.-F. Hren and R. Munos, *Optimistic Planning
of Deterministic Systems*, EWRL 2008 (not read; unverified), here with a convention for nonsummable
series. -/
noncomputable def sequenceValue (ρ : List A → ℝ) (γ : ℝ) (α : ℕ → A) : ℝ :=
  discountedValue γ fun t => ρ (prefixOf α (t + 1))

/-- **The best value.** For rewards $\rho$ on the finite words of actions and a real $\gamma$, the
best value $V^*$ is the supremum of the values of the infinite sequences of actions, read as $0$
when these values are not bounded above. For rewards in
$[0, 1]$ and $0 \le \gamma < 1$ the values are at most $1/(1 - \gamma)$ and $V^*$ is their least
upper bound when there is at least one action; with no action there is no infinite sequence and
$V^* = 0$.

Source: the optimal discounted return in J.-F. Hren and R. Munos, *Optimistic Planning of
Deterministic Systems*, EWRL 2008 (not read; unverified), here expressed as a supremum over
arbitrary action types. -/
noncomputable def bestValue (ρ : List A → ℝ) (γ : ℝ) : ℝ := ⨆ α : ℕ → A, sequenceValue ρ γ α

/-- **The tree of words after $t$ expansions.** For words $e_0, e_1, \dots$ of actions, the tree
after $0$ expansions is $T_0 = \{\varepsilon\}$, the root alone ($\varepsilon$ the empty word), and
the tree after $t + 1$ expansions is $T_{t+1} = T_t \cup \{e_t a : a \in A\}$, where $e_t a$ is
the word $e_t$ followed by the action $a$.

Source: the expansion tree of J.-F. Hren and R. Munos, *Optimistic Planning of Deterministic
Systems*, EWRL 2008 (not read; unverified), here defined recursively for arbitrary sequences of
expansion choices. -/
def wordTree (e : ℕ → List A) : ℕ → Set (List A)
  | 0 => {[]}
  | t + 1 => wordTree e t ∪ Set.range fun a => e t ++ [a]

/-- **A leaf of a set of words.** A word $w$ is a leaf of a set $T$ of words if $w \in T$ and no
word $w a$, $a$ an action, lies in $T$.

Source: the leaf condition in the planning tree of J.-F. Hren and R. Munos, *Optimistic Planning of
Deterministic Systems*, EWRL 2008 (not read; unverified), here applied to any set of words. -/
def IsWordLeaf (T : Set (List A)) (w : List A) : Prop := w ∈ T ∧ ∀ a, w ++ [a] ∉ T

/-- **A run of the optimistic planner.** For rewards $\rho$ on the finite words of actions, a real
$\gamma$ and a budget $n$, the words $e_0, \dots, e_{n-1}$ are the words expanded by a run of the
optimistic planner with budget $n$ if, for every $t < n$, $e_t$ is a leaf of the tree $T_t$ after
$t$ expansions whose optimistic bound $b(e_t)$ is the largest among the leaves of $T_t$. Ties are
broken arbitrarily, so a run is any sequence that follows these rules. Expanding $e_t$ adds its
children $e_t a$ to the tree, and one call of the simulator gives their rewards
$\rho(e_t a)$; only $e_0, \dots, e_{n-1}$ matter.

Source: the optimistic planner of J.-F. Hren and R. Munos, *Optimistic Planning of Deterministic
Systems*, Recent Advances in Reinforcement Learning (EWRL 2008), Springer (not read; unverified). -/
def IsOptimisticRun (ρ : List A → ℝ) (γ : ℝ) (n : ℕ) (e : ℕ → List A) : Prop :=
  ∀ t < n, IsWordLeaf (wordTree e t) (e t) ∧
    ∀ w, IsWordLeaf (wordTree e t) w → optimisticBound ρ γ w ≤ optimisticBound ρ γ (e t)

/-- **The largest depth of an expanded word.** For words $e_0, e_1, \dots$ and an integer $n \ge 0$,
set $d_n = \max_{t < n} |e_t|$, with $d_0 = 0$.

Source: the deepest expansion in the analysis of J.-F. Hren and R. Munos, *Optimistic Planning of
Deterministic Systems*, EWRL 2008 (not read; unverified), here with depth zero for no expansions. -/
def maxExpandedDepth (e : ℕ → List A) (n : ℕ) : ℕ := (range n).sup fun t => (e t).length

/-- **The number of near-optimal words of a given length.** For rewards $\rho$ on the finite words
of actions, a real $\gamma$ and an integer $d \ge 0$, the number $N_d$ of words $w$ of length $d$
with $V^* - u(w) \le \gamma^d/(1 - \gamma)$, where $V^*$ is the best value and $u(w)$ the reward
collected along $w$. Read $x/0 = 0$ and count an infinite set as $0$.

Source: the level count of nodes whose optimistic bound reaches the optimal value in the branching
analysis of J.-F. Hren and R. Munos, *Optimistic Planning of Deterministic Systems*, EWRL 2008 (not
read; unverified), here with a convention for infinite sets. -/
noncomputable def nearOptimalCount (ρ : List A → ℝ) (γ : ℝ) (d : ℕ) : ℕ :=
  {w : List A | w.length = d ∧ bestValue ρ γ - collected ρ γ w ≤ γ ^ d / (1 - γ)}.ncard

variable {ρ : List A → ℝ} {γ : ℝ}

/-! ### Words, prefixes and the reward collected along them -/

-- The prefix of length `n` of a sequence has length `n`.
@[simp] private theorem length_prefixOf (α : ℕ → A) (n : ℕ) : (prefixOf α n).length = n := by
  simp [prefixOf]

-- The prefixes of a prefix are prefixes.
private theorem take_prefixOf (α : ℕ → A) {i n : ℕ} (h : i ≤ n) :
    (prefixOf α n).take i = prefixOf α i := by
  rw [prefixOf, ← List.map_take, List.take_range, min_eq_left h, prefixOf]

-- The prefix of length `n + 1` adds the action `α n`.
private theorem prefixOf_succ (α : ℕ → A) (n : ℕ) :
    prefixOf α (n + 1) = prefixOf α n ++ [α n] := by
  simp [prefixOf, List.range_succ]

-- Appending an action adds its discounted reward.
private theorem collected_append (w : List A) (a : A) :
    collected ρ γ (w ++ [a]) = collected ρ γ w + γ ^ w.length * ρ (w ++ [a]) := by
  rw [collected, List.length_append, List.length_singleton, sum_range_succ, collected]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [List.take_append_of_le_length (by simp at hi; omega)]
  · rw [List.take_of_length_le (by simp)]

-- The reward collected along the prefix of length `h` of a sequence.
private theorem collected_prefixOf (α : ℕ → A) (h : ℕ) :
    collected ρ γ (prefixOf α h) = ∑ i ∈ range h, γ ^ i * ρ (prefixOf α (i + 1)) := by
  rw [collected, length_prefixOf]
  exact sum_congr rfl fun i hi => by rw [take_prefixOf α (by simp at hi; omega)]

-- With rewards in `[0, 1]` and `0 ≤ γ`, the reward collected along a word is nonnegative and at
-- most the geometric sum.
private theorem collected_nonneg (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ)
    (w : List A) : 0 ≤ collected ρ γ w :=
  sum_nonneg fun i _ => mul_nonneg (pow_nonneg hγ0 i) (hρ _).1

private theorem collected_le (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ)
    (w : List A) : collected ρ γ w ≤ ∑ i ∈ range w.length, γ ^ i :=
  sum_le_sum fun i _ => mul_le_of_le_one_right (pow_nonneg hγ0 i) (hρ _).2

-- With rewards in `[0, 1]` and `0 ≤ γ < 1`, the optimistic bound of every word is at most
-- `1 / (1 - γ)`.
private theorem optimisticBound_le (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (w : List A) : optimisticBound ρ γ w ≤ 1 / (1 - γ) := by
  have h1 := collected_le hρ hγ0 w
  rw [geom_sum_eq hγ1.ne] at h1
  have h2 : 1 - γ ≠ 0 := by linarith
  have h3 : (γ ^ w.length - 1) / (γ - 1) = (1 - γ ^ w.length) / (1 - γ) := by
    rw [← neg_sub, ← neg_sub 1 γ, neg_div_neg_eq]
  rw [optimisticBound]
  rw [h3] at h1
  have h4 : (1 - γ ^ w.length) / (1 - γ) + γ ^ w.length / (1 - γ) = 1 / (1 - γ) := by
    rw [← add_div]
    ring_nf
  linarith

-- The value of a sequence lies between the reward collected along its prefix of length `h` and
-- the optimistic bound of that prefix.
private theorem collected_le_sequenceValue_le (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (α : ℕ → A) (h : ℕ) :
    collected ρ γ (prefixOf α h) ≤ sequenceValue ρ γ α ∧
      sequenceValue ρ γ α ≤ optimisticBound ρ γ (prefixOf α h) := by
  have hr : ∀ t, |ρ (prefixOf α (t + 1))| ≤ 1 := fun t => by
    rw [abs_of_nonneg (hρ _).1]
    exact (hρ _).2
  constructor
  · rw [collected_prefixOf]
    exact (summable_discounted hγ0 hγ1 hr).sum_le_tsum _ fun t _ =>
      mul_nonneg (pow_nonneg hγ0 t) (hρ _).1
  · have h1 := (abs_le.1 (abs_discountedValue_sub_truncatedValue_le hγ0 hγ1 hr h)).2
    rw [truncatedValue, one_mul] at h1
    rw [optimisticBound, collected_prefixOf, length_prefixOf, sequenceValue]
    linarith

-- The values of the sequences are at most `1 / (1 - γ)`.
private theorem sequenceValue_le (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (α : ℕ → A) : sequenceValue ρ γ α ≤ 1 / (1 - γ) := by
  have := (collected_le_sequenceValue_le hρ hγ0 hγ1 α 0).2
  simpa [optimisticBound, collected, prefixOf] using this

-- The best value is at least the value of each sequence.
private theorem sequenceValue_le_bestValue (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (α : ℕ → A) : sequenceValue ρ γ α ≤ bestValue ρ γ :=
  le_ciSup ⟨1 / (1 - γ), Set.forall_mem_range.2 (sequenceValue_le hρ hγ0 hγ1)⟩ α

-- The best value is at most `1 / (1 - γ)`.
private theorem bestValue_le (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) : bestValue ρ γ ≤ 1 / (1 - γ) := by
  rcases isEmpty_or_nonempty (ℕ → A) with h | h
  · rw [bestValue, Real.iSup_of_isEmpty]
    have : 0 < 1 - γ := by linarith
    positivity
  · exact ciSup_le (sequenceValue_le hρ hγ0 hγ1)

/-! ### The trees of words -/

/-- **The words of the tree after $t$ expansions.** For words $e_s$ over actions $A$, define the
tree $T_s$ after $s$ expansions by $T_0 = \{\varepsilon\}$ (the empty word alone) and $T_{s+1} = T_s
\cup \{e_s a : a \in A\}$. A word $w$ lies in $T_t$ if and only if $w = \varepsilon$ or $w = e_s a$
for some $s < t$ and some action $a$.

Source: derived here. -/
theorem mem_wordTree {e : ℕ → List A} {t : ℕ} {w : List A} :
    w ∈ wordTree e t ↔ w = [] ∨ ∃ s < t, ∃ a, e s ++ [a] = w := by
  induction t with
  | zero => simp [wordTree]
  | succ t ih =>
    simp only [wordTree, Set.mem_union, ih, Set.mem_range]
    constructor
    · rintro ((h | ⟨s, hs, a, ha⟩) | ⟨a, ha⟩)
      · exact Or.inl h
      · exact Or.inr ⟨s, by omega, a, ha⟩
      · exact Or.inr ⟨t, by omega, a, ha⟩
    · rintro (h | ⟨s, hs, a, ha⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
        · exact Or.inl (Or.inr ⟨s, hs, a, ha⟩)
        · exact Or.inr ⟨a, ha⟩

/-- **A child of a word lies in the tree exactly when the word was expanded before.** For words
$e_s$ over actions $A$, define the tree $T_s$ after $s$ expansions by $T_0 = \{\varepsilon\}$ (the
empty word alone) and $T_{s+1} = T_s \cup \{e_s a : a \in A\}$. For a word $w$, an action $a$ and $t
\ge 0$, the word $w a$ lies in $T_t$ if and only if $w = e_s$ for some $s < t$.

Source: derived here. -/
theorem append_mem_wordTree {e : ℕ → List A} {t : ℕ} {w : List A} {a : A} :
    w ++ [a] ∈ wordTree e t ↔ ∃ s < t, e s = w := by
  rw [mem_wordTree]
  constructor
  · rintro (h | ⟨s, hs, b, hb⟩)
    · simp at h
    · exact ⟨s, hs, (List.append_inj' hb rfl).1⟩
  · rintro ⟨s, hs, rfl⟩
    exact Or.inr ⟨s, hs, a, rfl⟩

-- The trees grow.
private theorem wordTree_mono (e : ℕ → List A) : Monotone (wordTree e) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

-- The root lies in every tree.
private theorem nil_mem_wordTree (e : ℕ → List A) (t : ℕ) : [] ∈ wordTree e t :=
  mem_wordTree.2 (Or.inl rfl)

-- If every expanded word was in the tree at its expansion, the words of the tree after `t`
-- expansions have length at most `t`.
private theorem length_le_of_mem {e : ℕ → List A} {t : ℕ}
    (he : ∀ s < t, e s ∈ wordTree e s) {w : List A} (hw : w ∈ wordTree e t) :
    w.length ≤ t := by
  induction t generalizing w with
  | zero => simp [wordTree] at hw; simp [hw]
  | succ t ih =>
    rcases hw with hw | ⟨a, rfl⟩
    · exact (ih (fun s hs => he s (by omega)) hw).trans (Nat.le_succ t)
    · have := ih (fun s hs => he s (by omega)) (he t (by omega))
      simp only [List.length_append, List.length_singleton]
      omega

-- Every sequence has a prefix that is a leaf of the tree after `t` expansions, when every
-- expanded word was in the tree at its expansion.
private theorem exists_isWordLeaf_prefixOf {e : ℕ → List A} {t : ℕ}
    (he : ∀ s < t, e s ∈ wordTree e s) (α : ℕ → A) :
    ∃ h, IsWordLeaf (wordTree e t) (prefixOf α h) := by
  classical
  set m := Nat.findGreatest (fun h => prefixOf α h ∈ wordTree e t) t
  have hm : prefixOf α m ∈ wordTree e t :=
    Nat.findGreatest_spec (P := fun h => prefixOf α h ∈ wordTree e t) (Nat.zero_le t)
      (by simpa [prefixOf] using nil_mem_wordTree e t)
  refine ⟨m, hm, fun b hb => ?_⟩
  obtain ⟨s, hs, hes⟩ := append_mem_wordTree.1 hb
  have hsucc : prefixOf α (m + 1) ∈ wordTree e t := by
    rw [prefixOf_succ, ← hes]
    exact append_mem_wordTree.2 ⟨s, hs, rfl⟩
  have hlen := length_le_of_mem he hsucc
  rw [length_prefixOf] at hlen
  exact Nat.findGreatest_is_greatest (P := fun h => prefixOf α h ∈ wordTree e t)
    (Nat.lt_succ_self m) hlen hsucc

-- In a run, each expanded word is in the tree at its expansion.
private theorem IsOptimisticRun.mem {n : ℕ} {e : ℕ → List A} (hrun : IsOptimisticRun ρ γ n e)
    {t : ℕ} (ht : t < n) : e t ∈ wordTree e t := (hrun t ht).1.1

/-- **For rewards in $[0, 1]$ and $0 \le \gamma < 1$, every word $w$ expanded by a run of the
optimistic planner has $V^* - u(w) \le \gamma^{|w|}/(1 - \gamma)$.** Let $A$ be a type of actions,
$\rho$ rewards on the finite words of actions with $0 \le \rho(w) \le 1$ for every word $w$, and
$0 \le \gamma < 1$. Let $e_0, \dots, e_{n-1}$ be the words expanded by a run of the optimistic
planner with budget $n$, and $t < n$. Then $V^* - u(e_t) \le \gamma^{|e_t|}/(1 - \gamma)$,
equivalently $b(e_t) \ge V^*$, where $V^*$ is the best value, $u$ the reward collected along a
word, $b$ the optimistic bound and $|e_t|$ the length of $e_t$.

Source: the optimistic selection argument of J.-F. Hren and R. Munos, *Optimistic Planning of
Deterministic Systems*, EWRL 2008 (not read; unverified): the chosen bound is at least the optimal
value. Derived here: the extension to arbitrary action types and zero discount. -/
theorem expanded_words_promising (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {n : ℕ} {e : ℕ → List A} (hrun : IsOptimisticRun ρ γ n e) {t : ℕ}
    (ht : t < n) :
    bestValue ρ γ - collected ρ γ (e t) ≤ γ ^ (e t).length / (1 - γ) := by
  suffices h : bestValue ρ γ ≤ optimisticBound ρ γ (e t) by
    rw [optimisticBound] at h
    linarith
  rcases isEmpty_or_nonempty (ℕ → A) with hA | hA
  · rw [bestValue, Real.iSup_of_isEmpty, optimisticBound]
    have : 0 < 1 - γ := by linarith
    have := collected_nonneg hρ hγ0 (e t)
    positivity
  · refine ciSup_le fun α => ?_
    obtain ⟨h, hleaf⟩ :=
      exists_isWordLeaf_prefixOf (fun s hs => hrun.mem (hs.trans ht)) α
    exact (collected_le_sequenceValue_le hρ hγ0 hγ1 α h).2.trans ((hrun t ht).2 _ hleaf)

/-- **For rewards in $[0, 1]$, $0 \le \gamma < 1$ and $n \ge 1$ expansions of the optimistic
planner, some expanded word of the largest length $d_n$, and every word $w$ of the tree of largest
collected reward, have $V^* - u(w) \le \gamma^{d_n}/(1 - \gamma)$, and every infinite sequence of
actions that begins with such a $w$ has a value at least $V^* - \gamma^{d_n}/(1 - \gamma)$.** Let
$A$ be a type of actions, $\rho$ rewards on the finite words of actions with $0 \le \rho(w) \le 1$
for every word $w$, $0 \le \gamma < 1$ and $n \ge 1$. Let $e_0, \dots, e_{n-1}$ be the words
expanded by a run of the optimistic planner with budget $n$, $T_n$ its tree after $n$ expansions
and $d_n = \max_{t < n} |e_t|$. Then:

1. some $t < n$ has $|e_t| = d_n$ and $V^* - u(e_t) \le \gamma^{d_n}/(1 - \gamma)$;
2. every $w \in T_n$ with $u(v) \le u(w)$ for every $v \in T_n$ has
   $V^* - u(w) \le \gamma^{d_n}/(1 - \gamma)$, and every infinite sequence of actions $\alpha$
   whose first $|w|$ actions form $w$ has
   $V^* - \mathrm{value}(\alpha) \le \gamma^{d_n}/(1 - \gamma)$.

Here $V^*$ is the best value, $u$ the reward collected along a word and $\mathrm{value}(\alpha)$
the value of $\alpha$.

Source: the depth bound for optimistic planning of J.-F. Hren and R. Munos, *Optimistic Planning of
Deterministic Systems*, EWRL 2008 (not read; unverified). Derived here: the extension to arbitrary
action types and zero discount, with the inequality stated for every continuation of every
maximizing word. -/
theorem loss_le (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {n : ℕ}
    (hn : 1 ≤ n) {e : ℕ → List A} (hrun : IsOptimisticRun ρ γ n e) :
    (∃ t < n, (e t).length = maxExpandedDepth e n ∧
      bestValue ρ γ - collected ρ γ (e t) ≤ γ ^ maxExpandedDepth e n / (1 - γ)) ∧
    ∀ w ∈ wordTree e n, (∀ v ∈ wordTree e n, collected ρ γ v ≤ collected ρ γ w) →
      bestValue ρ γ - collected ρ γ w ≤ γ ^ maxExpandedDepth e n / (1 - γ) ∧
      ∀ α, prefixOf α w.length = w →
        bestValue ρ γ - sequenceValue ρ γ α ≤ γ ^ maxExpandedDepth e n / (1 - γ) := by
  obtain ⟨t, ht, hsup⟩ := exists_mem_eq_sup (range n) (nonempty_range_iff.2 (by omega))
    fun s => (e s).length
  rw [mem_range] at ht
  have hdeep : (e t).length = maxExpandedDepth e n := hsup.symm
  have hprom := expanded_words_promising hρ hγ0 hγ1 hrun ht
  rw [hdeep] at hprom
  refine ⟨⟨t, ht, hdeep, hprom⟩, fun w hw hmax => ?_⟩
  have hmem : e t ∈ wordTree e n := wordTree_mono e ht.le (hrun.mem ht)
  have hw' : bestValue ρ γ - collected ρ γ w ≤ γ ^ maxExpandedDepth e n / (1 - γ) := by
    linarith [hmax _ hmem]
  refine ⟨hw', fun α hα => ?_⟩
  have := (collected_le_sequenceValue_le hρ hγ0 hγ1 α w.length).1
  rw [hα] at this
  linarith

-- In a run with at least one action, the expanded words are distinct.
private theorem IsOptimisticRun.injOn [Nonempty A] {n : ℕ} {e : ℕ → List A}
    (hrun : IsOptimisticRun ρ γ n e) : Set.InjOn e {t | t < n} := by
  have key : ∀ s t, s < t → t < n → e s ≠ e t := fun s t hst htn heq =>
    (hrun t htn).1.2 (Classical.arbitrary A) (append_mem_wordTree.2 ⟨s, hst, heq⟩)
  intro s hs t ht hst
  rcases lt_trichotomy s t with h | h | h
  · exact absurd hst (key s t h ht)
  · exact h
  · exact absurd hst.symm (key t s h hs)

/-- **For finitely many actions, at least one, rewards in $[0, 1]$ and $0 \le \gamma < 1$, a run of
the optimistic planner with $n$ expansions has $n \le \sum_{d \le d_n} N_d$.** Let $A$ be a
finite nonempty type of actions, $\rho$ rewards on the finite words of actions with
$0 \le \rho(w) \le 1$ for every word $w$, and $0 \le \gamma < 1$. Let $e_0, \dots, e_{n-1}$ be the
words expanded by a run of the optimistic planner with budget $n$ and $d_n = \max_{t < n} |e_t|$
($d_0 = 0$). Then $n \le \sum_{d=0}^{d_n} N_d$, where $N_d$ is the number of words $w$ of length
$d$ with $V^* - u(w) \le \gamma^d/(1 - \gamma)$, $V^*$ the best value and $u$ the reward collected
along a word.

Source: the counting argument of J.-F. Hren and R. Munos, *Optimistic Planning of Deterministic
Systems*, EWRL 2008 (not read; unverified): expanded nodes belong to the near-optimal levels up to
the deepest expansion. The inequality here includes zero budget and zero discount. -/
theorem card_le_sum_nearOptimalCount [Finite A] [Nonempty A]
    (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {n : ℕ}
    {e : ℕ → List A} (hrun : IsOptimisticRun ρ γ n e) :
    n ≤ ∑ d ∈ range (maxExpandedDepth e n + 1), nearOptimalCount ρ γ d := by
  classical
  set S : ℕ → Set (List A) := fun d =>
    {w : List A | w.length = d ∧ bestValue ρ γ - collected ρ γ w ≤ γ ^ d / (1 - γ)} with hS
  have hfin : ∀ d, (S d).Finite := fun d =>
    (List.finite_length_eq A d).subset fun w hw => hw.1
  have hcard : ((range n).image e).card = n := by
    rw [card_image_of_injOn (fun s hs t ht hst => hrun.injOn (by simpa using hs)
      (by simpa using ht) hst), card_range]
  have hsub : (range n).image e ⊆
      (range (maxExpandedDepth e n + 1)).biUnion fun d => (hfin d).toFinset := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
    rw [mem_range] at ht
    refine mem_biUnion.2 ⟨(e t).length, mem_range.2 (Nat.lt_succ_of_le ?_), ?_⟩
    · exact le_sup (f := fun s => (e s).length) (mem_range.2 ht)
    · rw [Set.Finite.mem_toFinset]
      exact ⟨rfl, expanded_words_promising hρ hγ0 hγ1 hrun ht⟩
  calc n = ((range n).image e).card := hcard.symm
    _ ≤ ((range (maxExpandedDepth e n + 1)).biUnion fun d => (hfin d).toFinset).card :=
        card_le_card hsub
    _ ≤ ∑ d ∈ range (maxExpandedDepth e n + 1), ((hfin d).toFinset).card := card_biUnion_le
    _ = ∑ d ∈ range (maxExpandedDepth e n + 1), nearOptimalCount ρ γ d := by
        refine sum_congr rfl fun d _ => ?_
        rw [nearOptimalCount, Set.ncard_eq_toFinset_card _ (hfin d)]

-- A power of `γ` as a power of a power of `κ`.
private theorem pow_eq_rpow_log_div {κ : ℝ} (hγ0 : 0 < γ) (hκ : 1 < κ) (D : ℕ) :
    γ ^ D = (κ ^ D) ^ (Real.log γ / Real.log κ) := by
  have hκ0 : 0 < κ := by linarith
  have hlog : Real.log κ ≠ 0 := (Real.log_pos hκ).ne'
  rw [← Real.rpow_natCast κ D, ← Real.rpow_mul hκ0.le, Real.rpow_def_of_pos hκ0,
    ← Real.rpow_natCast γ D, Real.rpow_def_of_pos hγ0]
  congr 1
  field_simp

/-- **For finitely many actions, at least one, rewards in $[0, 1]$, $0 < \gamma < 1$ and $n \ge 1$
expansions of the optimistic planner, every word $w$ of the tree of largest collected reward has
$V^* - u(w) \le \gamma^{n/C - 1}/(1 - \gamma)$ if every $N_d \le C$, and
$V^* - u(w) \le (n(\kappa - 1)/(C\kappa))^{-\log(1/\gamma)/\log \kappa}/(1 - \gamma)$ if every
$N_d \le C \kappa^d$ with $\kappa > 1$, where $N_d$ is the number of words $v$ of length $d$ with
$V^* - u(v) \le \gamma^d/(1 - \gamma)$.** Let $A$ be a finite nonempty type of actions, $\rho$
rewards on the finite words of actions with $0 \le \rho(w) \le 1$ for every word $w$,
$0 < \gamma < 1$ and $n \ge 1$. Let $e_0, \dots, e_{n-1}$ be the words expanded by a run of the
optimistic planner with budget $n$, $T_n$ its tree after $n$ expansions, and $w \in T_n$ with
$u(v) \le u(w)$ for every $v \in T_n$, where $u$ is the reward collected along a word. Let $N_d$ be
the number of words $v$ of length $d$ with $V^* - u(v) \le \gamma^d/(1 - \gamma)$, $V^*$ the best
value. Then:

1. for every integer $C$ with $N_d \le C$ for every $d$:
   $V^* - u(w) \le \gamma^{n/C - 1}/(1 - \gamma)$, with the real power; such a $C$ is at least
   $1$, since $N_0 = 1$;
2. for all reals $C$ and $\kappa > 1$ with $N_d \le C \kappa^d$ for every $d$:
   $V^* - u(w) \le (n(\kappa - 1)/(C\kappa))^{\log \gamma / \log \kappa}/(1 - \gamma)$, with the
   natural logarithm and the real power; the exponent $\log \gamma / \log \kappa$ equals
   $-\log(1/\gamma)/\log \kappa < 0$, so the bound is a constant times
   $n^{-\log(1/\gamma)/\log \kappa}$.

Source: the count-to-depth argument and the power rate of item 2 for branching factor $\kappa > 1$
come from J.-F. Hren and R. Munos, *Optimistic Planning of Deterministic Systems*, EWRL 2008 (not
read; unverified). When the count hypotheses follow from the near-optimality condition of
deterministic optimistic optimization, items 1 and 2 correspond to its zero and positive exponents,
respectively (connection not formalized): R. Munos, *From Bandits to Monte-Carlo Tree Search: The
Optimistic Principle Applied to Optimization and Planning*, 2014, Section 3.3.1, Corollary 3.3 (not
read; unverified); for item 1 also R. Munos, *Optimistic optimization of a deterministic function
without the knowledge of its smoothness*, 2011, Corollary 1 (not read; unverified). Here both
constants are obtained directly from the stated level counts. -/
theorem loss_of_nearOptimalCount_le [Finite A] [Nonempty A]
    (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) {n : ℕ} (hn : 1 ≤ n)
    {e : ℕ → List A} (hrun : IsOptimisticRun ρ γ n e) {w : List A} (hw : w ∈ wordTree e n)
    (hmax : ∀ v ∈ wordTree e n, collected ρ γ v ≤ collected ρ γ w) :
    (∀ C : ℕ, (∀ d, nearOptimalCount ρ γ d ≤ C) →
      bestValue ρ γ - collected ρ γ w ≤ γ ^ ((n : ℝ) / C - 1) / (1 - γ)) ∧
    ∀ C κ : ℝ, 1 < κ → (∀ d, (nearOptimalCount ρ γ d : ℝ) ≤ C * κ ^ d) →
      bestValue ρ γ - collected ρ γ w ≤
        (n * (κ - 1) / (C * κ)) ^ (Real.log γ / Real.log κ) / (1 - γ) := by
  set D := maxExpandedDepth e n with hD
  have hloss := ((loss_le hρ hγ0.le hγ1 hn hrun).2 w hw hmax).1
  have hcount := card_le_sum_nearOptimalCount hρ hγ0.le hγ1 hrun
  have h1γ : 0 < 1 - γ := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨fun C hC => ?_, fun C κ hκ hC => ?_⟩
  · -- `n ≤ C (D + 1)`, so `D ≥ n / C - 1`.
    have h1 : n ≤ C * (D + 1) := by
      calc n ≤ ∑ d ∈ range (D + 1), nearOptimalCount ρ γ d := hcount
        _ ≤ ∑ _d ∈ range (D + 1), C := sum_le_sum fun d _ => hC d
        _ = C * (D + 1) := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
    have hCpos : 0 < C := by
      rcases Nat.eq_zero_or_pos C with h | h
      · rw [h, zero_mul] at h1; omega
      · exact h
    have hCR : (0 : ℝ) < C := by exact_mod_cast hCpos
    have h2 : (n : ℝ) / C - 1 ≤ D := by
      have : (n : ℝ) ≤ C * (D + 1) := by exact_mod_cast h1
      rw [div_sub_one hCR.ne', div_le_iff₀ hCR]
      linarith
    have h3 : γ ^ D ≤ γ ^ ((n : ℝ) / C - 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1.le h2
    calc bestValue ρ γ - collected ρ γ w ≤ γ ^ D / (1 - γ) := hloss
      _ ≤ γ ^ ((n : ℝ) / C - 1) / (1 - γ) := div_le_div_of_nonneg_right h3 h1γ.le
  · -- `n ≤ C (κ ^ (D + 1) - 1) / (κ - 1) < C κ ^ (D + 1) / (κ - 1)`.
    have hκ0 : 0 < κ := by linarith
    have hκ1 : 0 < κ - 1 := by linarith
    have h1 : (n : ℝ) ≤ C * ((κ ^ (D + 1) - 1) / (κ - 1)) := by
      calc (n : ℝ) ≤ ∑ d ∈ range (D + 1), (nearOptimalCount ρ γ d : ℝ) := by
            exact_mod_cast hcount
        _ ≤ ∑ d ∈ range (D + 1), C * κ ^ d := sum_le_sum fun d _ => hC d
        _ = C * ((κ ^ (D + 1) - 1) / (κ - 1)) := by
            rw [← mul_sum, geom_sum_eq (by linarith)]
    have hgeo : 0 ≤ (κ ^ (D + 1) - 1) / (κ - 1) := by
      have : 1 ≤ κ ^ (D + 1) := one_le_pow₀ hκ.le
      positivity
    have hCpos : 0 < C := by
      by_contra hC0
      push Not at hC0
      have : C * ((κ ^ (D + 1) - 1) / (κ - 1)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 hgeo
      linarith
    have hx : 0 < n * (κ - 1) / (C * κ) := by positivity
    have h2 : n * (κ - 1) / (C * κ) ≤ κ ^ D := by
      rw [div_le_iff₀ (by positivity)]
      have : C * ((κ ^ (D + 1) - 1) / (κ - 1)) * (κ - 1) = C * (κ ^ (D + 1) - 1) := by
        field_simp
      have h3 : (n : ℝ) * (κ - 1) ≤ C * (κ ^ (D + 1) - 1) := by
        rw [← this]
        exact mul_le_mul_of_nonneg_right h1 hκ1.le
      rw [pow_succ] at h3
      nlinarith
    have hexp : Real.log γ / Real.log κ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hγ0.le hγ1.le) (Real.log_pos hκ).le
    have h4 : γ ^ D ≤ (n * (κ - 1) / (C * κ)) ^ (Real.log γ / Real.log κ) := by
      rw [pow_eq_rpow_log_div hγ0 hκ D]
      exact Real.rpow_le_rpow_of_nonpos hx h2 hexp
    calc bestValue ρ γ - collected ρ γ w ≤ γ ^ D / (1 - γ) := hloss
      _ ≤ _ := div_le_div_of_nonneg_right h4 h1γ.le

-- The reward collected along a word of `j` actions `a₀`, when each of them has reward `1`.
private theorem collected_replicate {a₀ : A} (hρ1 : ∀ j, ρ (List.replicate (j + 1) a₀) = 1)
    (j : ℕ) : collected ρ γ (List.replicate j a₀) = ∑ i ∈ range j, γ ^ i := by
  induction j with
  | zero => simp [collected]
  | succ j ih =>
    rw [List.replicate_succ', collected_append, ih, List.length_replicate, ← List.replicate_succ',
      hρ1, mul_one, sum_range_succ]

-- The geometric sum `∑_{i < j} γ ^ i = (1 - γ ^ j) / (1 - γ)`.
private theorem geom_sum_eq' (hγ1 : γ < 1) (j : ℕ) :
    ∑ i ∈ range j, γ ^ i = (1 - γ ^ j) / (1 - γ) := by
  rw [geom_sum_eq hγ1.ne]
  have h1 : γ - 1 ≠ 0 := by linarith
  have h2 : 1 - γ ≠ 0 := by linarith
  field_simp
  ring

/-- **For $0 < \gamma < 1$ and the rewards $1$ as long as only one action $a_0$ has been played and
$0$ otherwise, $V^* = 1/(1 - \gamma)$, the words $a_0^t$ form a run of the optimistic planner for
every budget and every run expands $a_0^t$ at step $t$, $V^* - u(a_0^n) = \gamma^n/(1 - \gamma)$,
and every word $w$ of length at most $d$ has $V^* - u(w) \ge \gamma^d/(1 - \gamma)$.** Let $A$ be a
type of actions, $a_0 \in A$, $0 < \gamma < 1$, and let $\rho(w) = 1$ if every action of the word
$w$ is $a_0$ and $\rho(w) = 0$ otherwise. Write $a_0^t$ for the word of $t$ actions $a_0$. Then:

1. $V^* = 1/(1 - \gamma)$;
2. for every budget $n$, the words $e_t = a_0^t$ are the words expanded by a run of the optimistic
   planner;
3. every run of the optimistic planner with budget $n$ expands $e_t = a_0^t$ for every $t < n$;
4. $V^* - u(a_0^n) = \gamma^n/(1 - \gamma)$ for every $n$;
5. $V^* - u(w) \ge \gamma^d/(1 - \gamma)$ for every $d$ and every word $w$ of length at most $d$.

Here $V^*$ is the best value and $u$ the reward collected along a word.

Source: derived here. -/
theorem straight_line (a₀ : A) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let ρ : List A → ℝ := {w | ∀ x ∈ w, x = a₀}.indicator 1
    bestValue ρ γ = 1 / (1 - γ) ∧
    (∀ n, IsOptimisticRun ρ γ n fun t => List.replicate t a₀) ∧
    (∀ n e, IsOptimisticRun ρ γ n e → ∀ t < n, e t = List.replicate t a₀) ∧
    (∀ n, bestValue ρ γ - collected ρ γ (List.replicate n a₀) = γ ^ n / (1 - γ)) ∧
    ∀ d (w : List A), w.length ≤ d → γ ^ d / (1 - γ) ≤ bestValue ρ γ - collected ρ γ w := by
  intro ρ
  have hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1 := fun w => by
    simp only [ρ, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> norm_num
  have hρrep : ∀ j, ρ (List.replicate j a₀) = 1 := fun j =>
    Set.indicator_of_mem (s := {w : List A | ∀ x ∈ w, x = a₀})
      (fun x hx => List.eq_of_mem_replicate hx) _
  have hρbad : ∀ j (b : A), b ≠ a₀ → ρ (List.replicate j a₀ ++ [b]) = 0 := fun j b hb =>
    Set.indicator_of_notMem (s := {w : List A | ∀ x ∈ w, x = a₀})
      (fun h => hb (h b (by simp))) _
  have h1γ : 0 < 1 - γ := by linarith
  have hcoll : ∀ j, collected ρ γ (List.replicate j a₀) = (1 - γ ^ j) / (1 - γ) := fun j => by
    rw [collected_replicate (fun j => hρrep (j + 1)), geom_sum_eq' hγ1]
  -- The best value is `1 / (1 - γ)`, the value of the constant sequence `a₀`.
  have hbest : bestValue ρ γ = 1 / (1 - γ) := by
    refine le_antisymm (bestValue_le hρ hγ0.le hγ1) ?_
    have hval : sequenceValue ρ γ (fun _ => a₀) = 1 / (1 - γ) := by
      have : ∀ t, ρ (prefixOf (fun _ => a₀) (t + 1)) = 1 := fun t => by
        rw [show prefixOf (fun _ : ℕ => a₀) (t + 1) = List.replicate (t + 1) a₀ by
          simp [prefixOf, List.map_const']]
        exact hρrep _
      simp only [sequenceValue, discountedValue, this, mul_one]
      rw [tsum_geometric_of_lt_one hγ0.le hγ1, one_div]
    rw [← hval]
    exact sequenceValue_le_bestValue hρ hγ0.le hγ1 _
  have hb : ∀ j, optimisticBound ρ γ (List.replicate j a₀) = 1 / (1 - γ) := fun j => by
    rw [optimisticBound, hcoll, List.length_replicate]
    field_simp
    ring
  have hbbad : ∀ j (b : A), b ≠ a₀ →
      optimisticBound ρ γ (List.replicate j a₀ ++ [b]) = 1 / (1 - γ) - γ ^ j := fun j b hbb => by
    rw [optimisticBound, collected_append, hcoll, hρbad j b hbb, List.length_append,
      List.length_replicate, List.length_singleton]
    field_simp
    ring
  -- After the words `a₀ ⋯ a₀` of lengths `s < t`, the word of length `t` is a leaf.
  have hvleaf : ∀ (e : ℕ → List A) t, (∀ s < t, e s = List.replicate s a₀) →
      IsWordLeaf (wordTree e t) (List.replicate t a₀) := fun e t ih => by
    refine ⟨?_, fun b hb => ?_⟩
    · rcases Nat.eq_zero_or_pos t with rfl | ht0
      · exact nil_mem_wordTree e 0
      · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
        rw [List.replicate_succ']
        exact append_mem_wordTree.2 ⟨k, by omega, ih k (by omega)⟩
    · obtain ⟨s', hs', hes'⟩ := append_mem_wordTree.1 hb
      rw [ih s' hs'] at hes'
      have := congrArg List.length hes'
      simp only [List.length_replicate] at this
      omega
  refine ⟨hbest, fun n t _ => ⟨hvleaf _ t fun s _ => rfl, fun w _ => ?_⟩,
    fun n e hrun => ?_, fun m => ?_, fun d w hw => ?_⟩
  · rw [hb]
    exact optimisticBound_le hρ hγ0.le hγ1 w
  · intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro htn
      have hleaf := (hrun t htn).1
      rcases mem_wordTree.1 hleaf.1 with h0 | ⟨s, hst, a, hsa⟩
      · rcases Nat.eq_zero_or_pos t with rfl | ht0
        · exact h0
        · refine absurd (append_mem_wordTree.2 ⟨0, ht0, ?_⟩) (hleaf.2 a₀)
          rw [h0, ih 0 ht0 (by omega)]
          rfl
      · rw [ih s hst (by omega)] at hsa
        by_cases ha : a = a₀
        · subst ha
          rw [← List.replicate_succ'] at hsa
          rcases Nat.lt_or_ge (s + 1) t with hlt | hge
          · refine absurd (append_mem_wordTree.2 ⟨s + 1, hlt, ?_⟩) (hleaf.2 a)
            rw [ih (s + 1) hlt (by omega), hsa]
          · rw [← hsa]
            congr 1
            omega
        · -- The word `a₀ ⋯ a₀` of length `t` is a leaf of larger bound.
          exfalso
          have hle := (hrun t htn).2 _ (hvleaf e t fun s hs => ih s hs (by omega))
          rw [hb, ← hsa, hbbad s a ha] at hle
          have : 0 < γ ^ s := pow_pos hγ0 s
          linarith
  · rw [hbest, hcoll]
    field_simp
    ring
  · have h1 := collected_le hρ hγ0.le w
    have h2 : ∑ i ∈ range w.length, γ ^ i ≤ ∑ i ∈ range d, γ ^ i :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hw)
        fun i _ _ => pow_nonneg hγ0.le i
    rw [geom_sum_eq' hγ1] at h1 h2
    rw [geom_sum_eq' hγ1] at h2
    rw [hbest]
    have h3 : collected ρ γ w ≤ (1 - γ ^ d) / (1 - γ) := h1.trans h2
    have h4 : 1 / (1 - γ) - (1 - γ ^ d) / (1 - γ) = γ ^ d / (1 - γ) := by
      field_simp
      ring
    linarith

/-- **For $K$ actions, if every word shorter than the word $e_t$ expanded at step $t$ was expanded
before step $t$, then $t \ge \sum_{i < |e_t|} K^i$.** Let $A$ be a finite type of $K$ actions,
$e_0,e_1,\dots$ words of actions and $t\ge0$ an integer such that each word $w$ with $|w|<|e_t|$ is
$e_s$ for some $s<t$. Then $\sum_{i=0}^{|e_t| - 1} K^i \le t$.

Source: derived here. -/
theorem level_by_level [Fintype A] (e : ℕ → List A) (t : ℕ)
    (hlevel : ∀ w : List A, w.length < (e t).length → ∃ s < t, e s = w) :
    ∑ k ∈ range (e t).length, Fintype.card A ^ k ≤ t := by
  classical
  set j := (e t).length
  let W : ℕ → Finset (List A) := fun i => (univ : Finset (List.Vector A i)).image (·.toList)
  have hW : ∀ i, (W i).card = Fintype.card A ^ i := fun i => by
    rw [card_image_of_injective _ List.Vector.toList_injective, card_univ, card_vector]
  have hdisj : ∀ i ∈ range j, ∀ i' ∈ range j, i ≠ i' → Disjoint (W i) (W i') :=
    fun i _ i' _ hii' => disjoint_left.2 fun w hw hw' => by
      obtain ⟨v, -, rfl⟩ := mem_image.1 hw
      obtain ⟨v', -, hv'⟩ := mem_image.1 hw'
      have := congrArg List.length hv'
      simp only [List.Vector.toList_length] at this
      exact hii' this.symm
  have hsub : (range j).biUnion W ⊆ (range t).image e := by
    intro w hw
    obtain ⟨i, hi, hwi⟩ := mem_biUnion.1 hw
    obtain ⟨v, -, rfl⟩ := mem_image.1 hwi
    obtain ⟨s, hs, hes⟩ := hlevel v.toList (by simpa using hi)
    exact mem_image.2 ⟨s, mem_range.2 hs, hes⟩
  calc ∑ i ∈ range j, Fintype.card A ^ i = ((range j).biUnion W).card := by
        rw [card_biUnion hdisj]
        exact sum_congr rfl fun i _ => (hW i).symm
    _ ≤ ((range t).image e).card := card_le_card hsub
    _ ≤ (range t).card := card_image_le
    _ = t := card_range t

end Cslib.Algorithms.Lean.MarkovDecision.OptimisticDeterministicPlanning
