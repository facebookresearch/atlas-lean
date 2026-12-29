/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.NavigationFunction
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Count
public import Mathlib.Order.Bounds.Defs
import CSLibExt.Complexity.Savitch
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

/-!
# Bidirectional search

A search from the start and a search from the goals can run at the same time: one deepens the
set of states reachable from the start, the other the set of states from which a goal can be
reached, and they stop when the two sets meet. When do they meet, and which side should be
deepened next?

**Setting.** States carry actions, and each action leads to a successor state. The distance of a
state to a set of goals is the least number of actions of a walk from it to a goal, and infinite
when there is none. After $k$ forward and $m$ backward rounds, the forward search knows the states
reachable from the start $s$ by at most $k$ actions, and the backward search the states at distance
at most $m$. A schedule $\sigma : \mathbb{N} \to \{\text{true}, \text{false}\}$ deepens the forward
side in round $j$ when $\sigma(j)$ is true; after $n$ rounds the forward side has been deepened
$k_n$ times, the number of $j < n$ with $\sigma(j)$ true, and the backward side $n - k_n$ times. For
the cost, $a_j$ and $c_j$ are natural numbers. They stand for the numbers of states expanded, that
is, whose successors or predecessors are looked at, by the forward and the backward round number
$j + 1$.

* `exists_relatesWithinSteps_distance_le_iff`: some state is reachable from $s$ by at most $k$
  actions and at distance at most $m$ exactly when the distance of $s$ is at most $k + m$.
* `exists_meet_iff_distance_le`: for every schedule, the two searches meet after $n$ rounds
  exactly when the distance of $s$ is at most $n$.
* `PohlRule`: a schedule deepens a side only when its next layer is not larger than the next
  layer of the other side.
* `exists_pohlRule`: for every two sequences a schedule follows Pohl's rule.
* `isLeast_cost_of_pohlRule`: for nondecreasing $a$ and $c$, every schedule that follows Pohl's
  rule expands after $n$ rounds the least number $\sum_{j<k} a_j + \sum_{j<n-k} c_j$ over all
  $k \le n$, whatever it does at ties.
* `pohlRule_shrinking_layers`: for $a = (5, 1, 1, \dots)$ and $c = (3, 100, 100, \dots)$ every
  schedule that follows Pohl's rule expands $8$ states in two rounds, while the least number over
  all splits of two rounds is $6$.

**Reading.** However a schedule spends its rounds, the two searches meet exactly when the number
of rounds reaches the distance: the schedule changes only the work. Pohl's rule merges the two
sequences of layer sizes greedily. When the layers do not shrink it expands the fewest states
over all splits of the rounds; when they shrink it can expand more than the best split.

## References

* I. Pohl, *Bi-directional search*, Machine Intelligence 6, Edinburgh University Press (1971).
-/

@[expose] public section

namespace Cslib.Planning.BidirectionalSearch

open Finset Cslib.Planning.Navigation

/-! ### Meeting in the middle -/

section Meet

variable {X : Type*} {A : X → Type*} (step : (x : X) → A x → X) (goal : Set X)

variable {step goal}

-- The distance is at most `n` exactly when a goal is reached in at most `n` steps.
private theorem distance_le_iff {x : X} {n : ℕ} :
    distance step goal x ≤ n ↔ ∃ j ≤ n, HitsIn step goal x j := by
  constructor
  · intro h
    have hr : GoalReachable step goal x := by
      by_contra hn
      rw [← distance_eq_top] at hn
      rw [hn] at h
      exact absurd h (by simp)
    obtain ⟨d, hd, hmem, -⟩ := distance_spec hr
    rw [hd] at h
    exact ⟨d, by exact_mod_cast h, hmem⟩
  · rintro ⟨j, hj, hit⟩
    obtain ⟨d, hd, -, hleast⟩ := distance_spec (show GoalReachable step goal x from ⟨j, hit⟩)
    rw [hd]
    exact_mod_cast (hleast hit).trans hj

variable (step goal)

/-- **Some state reachable from $s$ by at most $k$ actions is at distance at most $m$ from the
goals exactly when the distance of $s$ is at most $k + m$.** Let states carry types of actions,
each action of a state leading to a successor state, let $G$ be a set of goals, $s$ a state and
$k, m$ natural numbers. The distance of a state to $G$ is the least number of actions of a walk
from it to a state of $G$, and infinite when there is none. Then some state $y$ can be reached
from $s$ by a walk of at most $k$ actions and has distance at most $m$ to $G$ if and only if $s$
has distance at most $k + m$ to $G$.

Source: derived here; bidirectional search is in substance that of I. Pohl, *Bi-directional search*,
Machine Intelligence 6, Edinburgh University Press (1971). -/
theorem exists_relatesWithinSteps_distance_le_iff (s : X) (k m : ℕ) :
    (∃ y, Relation.RelatesWithinSteps (Edge step) s y k ∧ distance step goal y ≤ m) ↔
      distance step goal s ≤ (k + m : ℕ) := by
  constructor
  · rintro ⟨y, ⟨j, hj, hsy⟩, hy⟩
    obtain ⟨u, hu, g, hg, hyg⟩ := distance_le_iff.1 hy
    exact distance_le_iff.2 ⟨j + u, by omega, g, hg, hsy.trans hyg⟩
  · intro h
    obtain ⟨d, hd, g, hg, hsg⟩ := distance_le_iff.1 h
    obtain ⟨y, hsy, hyg⟩ := Cslib.Complexity.Savitch.relatesInSteps_split hsg
      (min k d) (min_le_right k d)
    exact ⟨y, ⟨min k d, min_le_left k d, hsy⟩,
      distance_le_iff.2 ⟨d - min k d, by omega, g, hg, hyg⟩⟩

/-- **For every schedule of forward and backward rounds, the forward search from $s$ and the
backward search from the goals meet after $n$ rounds exactly when the distance of $s$ to the
goals is at most $n$.** Let states carry types of actions, each action of a state leading to a
successor state, let $G$ be a set of goals, $s$ a state, $\sigma : \mathbb{N} \to
\{\text{true}, \text{false}\}$ a schedule and $n$ a natural number, and let $k$ be the number of
$j < n$ with $\sigma(j)$ true. The distance of a state to $G$ is the least number of actions of a
walk from it to a state of $G$, and infinite when there is none. Then some state can be reached
from $s$ by at most $k$ actions and has distance at most $n - k$ to $G$ if and only if $s$ has
distance at most $n$ to $G$. When no goal can be reached from $s$, this never holds.

Source: derived here; bidirectional search is in substance that of I. Pohl, *Bi-directional search*,
Machine Intelligence 6, Edinburgh University Press (1971). -/
theorem exists_meet_iff_distance_le (σ : ℕ → Bool) (s : X) (n : ℕ) :
    (∃ y, Relation.RelatesWithinSteps (Edge step) s y (Nat.count (fun j => σ j = true) n) ∧
        distance step goal y ≤ (n - Nat.count (fun j => σ j = true) n : ℕ)) ↔
      distance step goal s ≤ n := by
  rw [exists_relatesWithinSteps_distance_le_iff,
    Nat.add_sub_cancel' (Nat.count_le (fun j => σ j = true))]

end Meet

/-! ### The cost of a schedule -/

/-- **Pohl's rule for two sequences of layer sizes.** For sequences $a$ and $c$ of natural numbers,
a schedule $\sigma : \mathbb{N} \to \{\text{true}, \text{false}\}$ follows Pohl's rule when for
every $n$, with $k$ the number of $j < n$ with $\sigma(j)$ true and $m = n - k$: if $\sigma(n)$ is
true then $a_k \le c_m$, and if $\sigma(n)$ is false then $c_m \le a_k$. With $\sigma(n)$ true for a
forward round, $a_k$ and $c_m$ stand for the sizes of the next forward and backward layers before
round $n$: the rule deepens a side whose next layer is not larger, and allows either side at ties.

Source: in substance the comparison of the two frontiers of I. Pohl, *Bi-directional search*,
Machine Intelligence 6, Edinburgh University Press (1971); written here for layer sizes. -/
def PohlRule (a c : ℕ → ℕ) (σ : ℕ → Bool) : Prop :=
  ∀ n, (σ n = true →
      a (Nat.count (fun j => σ j = true) n) ≤ c (n - Nat.count (fun j => σ j = true) n)) ∧
    (σ n = false →
      c (n - Nat.count (fun j => σ j = true) n) ≤ a (Nat.count (fun j => σ j = true) n))

variable {a c : ℕ → ℕ}

-- The invariants of Pohl's rule: every backward layer already expanded is at most every forward
-- layer not yet expanded, and the other way round.
private theorem pohlRule_invariant (ha : Monotone a) (hc : Monotone c) {σ : ℕ → Bool}
    (hσ : PohlRule a c σ) (n : ℕ) :
    (∀ j < n - Nat.count (fun u => σ u = true) n,
        ∀ j', Nat.count (fun u => σ u = true) n ≤ j' → c j ≤ a j') ∧
      (∀ j < Nat.count (fun u => σ u = true) n,
        ∀ j', n - Nat.count (fun u => σ u = true) n ≤ j' → a j ≤ c j') := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hle : Nat.count (fun u => σ u = true) n ≤ n := Nat.count_le _
    rw [Nat.count_succ]
    cases hσn : σ n with
    | true =>
      have hr := (hσ n).1 hσn
      simp only [↓reduceIte]
      refine ⟨fun j hj j' hj' => ih1 j (by omega) j' (by omega), fun j hj j' hj' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact ih2 j hj j' (by omega)
      · exact hr.trans (hc (by omega))
    | false =>
      have hr := (hσ n).2 hσn
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      refine ⟨fun j hj j' hj' => ?_, fun j hj j' hj' => ih2 j hj j' (by omega)⟩
      rcases (show j < n - Nat.count (fun u => σ u = true) n ∨
          j = n - Nat.count (fun u => σ u = true) n by omega) with hj | rfl
      · exact ih1 j hj j' hj'
      · exact hr.trans (ha hj')

-- Exchange: under the invariants, the split `K + M = n` costs at most every other split.
private theorem cost_le_of_invariant {K M : ℕ}
    (h1 : ∀ j < M, ∀ j', K ≤ j' → c j ≤ a j') (h2 : ∀ j < K, ∀ j', M ≤ j' → a j ≤ c j')
    (k : ℕ) (hk : k ≤ K + M) :
    ∑ j ∈ range K, a j + ∑ j ∈ range M, c j ≤
      ∑ j ∈ range k, a j + ∑ j ∈ range (K + M - k), c j := by
  rcases le_or_gt K k with hKk | hkK
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hKk
    have hM : K + M - (K + t) + t = M := by omega
    have e : ∑ j ∈ range M, c j =
        ∑ j ∈ range (K + M - (K + t)), c j + ∑ u ∈ range t, c (K + M - (K + t) + u) := by
      rw [← Finset.sum_range_add, hM]
    rw [e, Finset.sum_range_add]
    have hsum : ∑ u ∈ range t, c (K + M - (K + t) + u) ≤ ∑ u ∈ range t, a (K + u) :=
      Finset.sum_le_sum fun u hu => h1 _ (by have := Finset.mem_range.1 hu; omega) _ (by omega)
    omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hkK
    have eA : ∑ j ∈ range (k + t + 1), a j = ∑ j ∈ range k, a j + ∑ u ∈ range (t + 1), a (k + u) :=
  by
      rw [show k + t + 1 = k + (t + 1) by omega, Finset.sum_range_add]
    have eC : ∑ j ∈ range (k + t + 1 + M - k), c j =
        ∑ j ∈ range M, c j + ∑ u ∈ range (t + 1), c (M + u) := by
      rw [show k + t + 1 + M - k = M + (t + 1) by omega, Finset.sum_range_add]
    rw [eA, eC]
    have hsum : ∑ u ∈ range (t + 1), a (k + u) ≤ ∑ u ∈ range (t + 1), c (M + u) :=
      Finset.sum_le_sum fun u hu => h2 _ (by have := Finset.mem_range.1 hu; omega) _ (by omega)
    omega

/-- **For nondecreasing sequences $a$ and $c$ of layer sizes, every schedule that follows Pohl's
rule has after $n$ rounds the least cost $\sum_{j<k} a_j + \sum_{j<n-k} c_j$ over all $k \le n$.**
Let $a$ and $c$ be sequences of natural numbers with $a_j \le a_{j+1}$ and $c_j \le c_{j+1}$ for
all $j$, and let $\sigma : \mathbb{N} \to \{\text{true}, \text{false}\}$ be a schedule such that for
every $n$, with $k$ the number of $j < n$ with $\sigma(j)$ true and $m = n - k$, $\sigma(n)$ true
implies $a_k \le c_m$ and $\sigma(n)$ false implies $c_m \le a_k$. Then for every $n$, with $k_n$
the number of $j < n$ with $\sigma(j)$ true,
$$\sum_{j<k_n} a_j + \sum_{j<n-k_n} c_j = \min_{0 \le k \le n}
\Bigl(\sum_{j<k} a_j + \sum_{j<n-k} c_j\Bigr).$$
When $a_j$ and $c_j$ stand for the numbers of states expanded by the forward and backward round
number $j + 1$, the schedule expands after $n$ rounds the least total number of states over all
splits of the $n$ rounds into $k$ forward and $n - k$ backward rounds, whatever it does at ties.
For $n = 0$ both sides are $0$.

Source: derived here; the rule is in substance that of I. Pohl, *Bi-directional search*, Machine
Intelligence 6, Edinburgh University Press (1971). -/
theorem isLeast_cost_of_pohlRule (ha : Monotone a) (hc : Monotone c) {σ : ℕ → Bool}
    (hσ : PohlRule a c σ) (n : ℕ) :
    IsLeast {C | ∃ k ≤ n, C = ∑ j ∈ range k, a j + ∑ j ∈ range (n - k), c j}
      (∑ j ∈ range (Nat.count (fun u => σ u = true) n), a j +
        ∑ j ∈ range (n - Nat.count (fun u => σ u = true) n), c j) := by
  have hle : Nat.count (fun u => σ u = true) n ≤ n := Nat.count_le _
  refine ⟨⟨_, hle, rfl⟩, ?_⟩
  rintro C ⟨k, hk, rfl⟩
  obtain ⟨h1, h2⟩ := pohlRule_invariant ha hc hσ n
  have := cost_le_of_invariant h1 h2 k (by omega)
  rwa [Nat.add_sub_cancel' hle] at this

-- The numbers of forward and backward rounds of the schedule that goes forward exactly when the
-- forward frontier is not larger.
private def pohlState (a c : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    if a (pohlState a c n).1 ≤ c (pohlState a c n).2 then
      ((pohlState a c n).1 + 1, (pohlState a c n).2)
    else ((pohlState a c n).1, (pohlState a c n).2 + 1)

/-- **For every two sequences of layer sizes some schedule follows Pohl's rule.** For all
sequences $a$ and $c$ of natural numbers there is a schedule
$\sigma : \mathbb{N} \to \{\text{true}, \text{false}\}$ such that for every $n$, with $k$ the number
of $j < n$ with $\sigma(j)$ true and $m = n - k$, $\sigma(n)$ true implies $a_k \le c_m$ and
$\sigma(n)$ false implies $c_m \le a_k$.

Source: derived here. -/
theorem exists_pohlRule (a c : ℕ → ℕ) : ∃ σ, PohlRule a c σ := by
  let σ : ℕ → Bool := fun n => decide (a (pohlState a c n).1 ≤ c (pohlState a c n).2)
  have key : ∀ n, Nat.count (fun u => σ u = true) n = (pohlState a c n).1 ∧
      (pohlState a c n).1 + (pohlState a c n).2 = n := by
    intro n
    induction n with
    | zero => simp [pohlState]
    | succ n ih =>
      rw [Nat.count_succ]
      by_cases h : a (pohlState a c n).1 ≤ c (pohlState a c n).2
      · have hσ : σ n = true := by simp [σ, h]
        simp only [hσ, ↓reduceIte, pohlState, h]
        omega
      · have hσ : σ n = false := by simp [σ, h]
        simp only [hσ, Bool.false_eq_true, ↓reduceIte, pohlState, h, add_zero]
        omega
  refine ⟨σ, fun n => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := key n
    rw [h1, show n - (pohlState a c n).1 = (pohlState a c n).2 by omega]
    simpa [σ] using h
  · obtain ⟨h1, h2⟩ := key n
    rw [h1, show n - (pohlState a c n).1 = (pohlState a c n).2 by omega]
    have : ¬ a (pohlState a c n).1 ≤ c (pohlState a c n).2 := by simpa [σ] using h
    omega

/-! ### Layers that shrink -/

/-- **For forward layer sizes $5, 1, 1, \dots$ and backward layer sizes $3, 100, 100, \dots$, every
schedule that follows Pohl's rule costs $8$ after two rounds, while the least cost of two rounds is
$6$.** Let $a_0 = 5$ and $a_j = 1$ for $j \ge 1$, and $c_0 = 3$ and $c_j = 100$ for $j \ge 1$. Every
schedule $\sigma$ such that for every $n$, with $k$ the number of $j < n$ with $\sigma(j)$ true and
$m = n - k$, $\sigma(n)$ true implies $a_k \le c_m$ and $\sigma(n)$ false implies $c_m \le a_k$, has
after two rounds, with $k$ the number of $j < 2$ with $\sigma(j)$ true, the cost
$\sum_{j<k} a_j + \sum_{j<2-k} c_j = 8$. The least of the costs $\sum_{j<k} a_j + \sum_{j<2-k} c_j$
over $k \in \{0, 1, 2\}$ is $6$.

Source: derived here. -/
theorem pohlRule_shrinking_layers {σ : ℕ → Bool}
    (hσ : PohlRule (fun j => if j = 0 then 5 else 1) (fun j => if j = 0 then 3 else 100) σ) :
    ∑ j ∈ range (Nat.count (fun u => σ u = true) 2), (if j = 0 then 5 else 1) +
        ∑ j ∈ range (2 - Nat.count (fun u => σ u = true) 2), (if j = 0 then 3 else 100) = 8 ∧
      IsLeast {C | ∃ k ≤ 2, C = ∑ j ∈ range k, (if j = 0 then 5 else 1) +
        ∑ j ∈ range (2 - k), (if j = 0 then 3 else 100)} 6 := by
  have h0 : σ 0 = false := by
    cases h : σ 0
    · rfl
    · have := (hσ 0).1 h
      simp at this
  have hc1 : Nat.count (fun u => σ u = true) 1 = 0 := by
    rw [Nat.count_succ, Nat.count_zero, h0]
    rfl
  have h1 : σ 1 = true := by
    cases h : σ 1
    · have := (hσ 1).2 h
      rw [hc1] at this
      simp at this
    · rfl
  have hc2 : Nat.count (fun u => σ u = true) 2 = 1 := by
    rw [Nat.count_succ, hc1, h1]
    rfl
  refine ⟨by rw [hc2]; decide, ⟨2, le_rfl, by decide⟩, ?_⟩
  rintro C ⟨k, hk, rfl⟩
  interval_cases k <;> decide

end Cslib.Planning.BidirectionalSearch
