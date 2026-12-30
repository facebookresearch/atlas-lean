/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exploring a tree so that every policy can be judged

A tree of decisions is explored by one sampling policy, and its data must serve to judge every other
policy. Choosing the actions uniformly at random may reach the end of a long path only with
exponentially small probability. Which sampling policy treats all policies alike?

The states form finite levels $X_0, X_1, \dots$, $A$ is a finite nonempty set of actions, and every
state $y$ of level $k + 1$ has a parent pair $(x, a)$: the state $x$ of level $k$ and the action
$a$ that lead to $y$. A policy $\pi$ gives the states $x$ of every level $k$ weights
$\pi_k(a \mid x)$, and $\rho_\pi(x)$ is the product of the weights of the actions on the way to
$x$. Fix a level $h$. For a state $x$ of level $k \le h$, $c(x)$ is its number of descendants at
level $h$, and $c(x, a)$ is the sum of $c(y)$ over the states $y$ with parent $(x, a)$. The
balanced policy $\beta$ plays $a$ at $x$ with probability $c(x, a)/c(x)$ at the levels $k < h$,
and with probability $1/|A|$ where $c(x) = 0$ and at the levels $k \ge h$.

* `reach`: the weight $\rho_\pi(x)$ of a state.
* `count`, `countAction`: the numbers of descendants $c(x)$ and $c(x, a)$ at a given depth.
* `balanced`: the balanced policy $\beta$ for the level $h$.
* `ratio`: the ratio $\rho_\pi(x)\pi_k(a \mid x)/(\rho_\mu(x)\mu_k(a \mid x))$ of a policy $\pi$
  against a sampling policy $\mu$, with a quotient by $0$ read as $0$.
* `balanced_coverage`: $\rho_\beta(x)\beta_h(a \mid x) > 0$ for every $x \in X_h$ and $a \in A$;
  for every $\pi$ with $\pi \ge 0$ and $\sum_a \pi_k(a \mid x) \le 1$ at the levels $k \le h$, the
  sum over $x \in X_h$ and $a \in A$ of the ratios of $\pi$ against $\beta$ is at most
  $|X_h||A|$, with equality when $\pi$ sums to one at the levels $k \le h$ and $c(x, a) > 0$ for
  every state $x$ of a level $k < h$ and every action $a$.
* `balanced_estimate`: for such a $\pi$, weights $w(x) \ge 0$ at level $h$ with $\sum_{x \in X_h}
  w(x)\rho_\pi(x) \le 1$ and losses $|\ell(x, a)| \le 1$, the sum over the pairs $(x, a)$ of the
  estimate (ratio times $\ell$) with the weights $w(x)\rho_\beta(x)\beta_h(a \mid x)$ is $\sum_{x,
  a} w(x)\rho_\pi(x)\pi_h(a \mid x)\ell(x, a)$, and the sum of its squares with the same weights is
  at most $|X_h||A|$; these weights need not sum to one.
* `uniform_vs_balanced`: on a tree with one state per level in which only the action $a_0$ leads
  on, the uniform policy gives level $h$ the weight $|A|^{-h}$ and the balanced policy the weight
  $1$; for the policy that always plays $a_0$, the second moment of the ratio at level $h$ is
  $|A|^{h+1}$ under the uniform policy and $|A|$ under the balanced policy.

**Reading.** For every $x \in X_h$ and $a \in A$, $\rho_\beta(x)\beta_h(a \mid x) > 0$: every
state–action pair of level $h$ has a positive weight under $\beta$, and the quotients of the
coverage theorem are true quotients. When $c(x, a) > 0$ for every state $x$ of a level $k < h$ and
every action $a$, the sum of the ratios is the same number $|X_h||A|$ for every policy that is
nonnegative and sums to one at the levels $k \le h$: in this sense no policy is covered worse than
another. In the estimate, when the weights $w(x)\rho_\beta(x)\beta_h(a \mid x)$ sum to at most one,
the two sums stand for the mean and the second moment of the estimate for one pair $(x, a)$ drawn
with these weights as probabilities, read as $0$ when no pair is drawn. When $w(x)$ is the product
of the chances of the environment on the way to $x$, that is the chance of the first state times the
chances of the next states given the state and the action, this pair stands for the state and the
action at level $h$ of one play of $\beta$. $\beta$ does not depend on $\pi$, so the same draws
serve every policy $\pi$ with $\sum_{x \in X_h} w(x)\rho_\pi(x) \le 1$. On a path of $h$ levels on
which only the action $a_0$ leads on, for the policy that always plays $a_0$, the uniform policy
gives the second moment $|A|^{h+1}$ of the ratio, against $|A|$ for the balanced policy.

Not claimed: that no sampling policy has a smaller sum of ratios for every policy, several players
with information sets, or losses at several levels.

## References

* Y. Bai, C. Jin, S. Mei and T. Yu, *Near-optimal learning of extensive-form games with imperfect
  information*, Proceedings of the 39th International Conference on Machine Learning (ICML), 2022.
* C. Fiegel, P. Ménard, T. Kozuno, R. Munos, V. Perchet and M. Valko, *Adapting to game trees in
  zero-sum imperfect information games*, Proceedings of the 40th International Conference on
  Machine Learning (ICML), 2023.
* Y. Shoham and K. Leyton-Brown, *Multiagent Systems: Algorithmic, Game-Theoretic, and Logical
  Foundations*, Cambridge University Press, 2009, Revision 1.1 (2010), §5.2.3.
-/

@[expose] public section

namespace MathlibExt.GameTheory.BalancedTreeExploration

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {X : ℕ → Type*} [∀ k, Fintype (X k)]
  [∀ k, DecidableEq (X k)] (parent : ∀ k, X (k + 1) → X k × A)

/-- **The weight of a state under a policy.** Let $A$ be a type of actions, $X_0, X_1, \dots$ types
of states (the levels), and for every state $y$ of level $k + 1$ let $(x, a) = \mathrm{parent}_k(y)$
be the state $x$ of level $k$ and the action $a$ that lead to $y$. For a policy $\pi$, that is real
weights $\pi_k(a \mid x)$ for the states $x$ of every level $k$, the weight of a state is
$\rho_\pi(x) = 1$ at level $0$ and $\rho_\pi(y) = \rho_\pi(x)\,\pi_k(a \mid x)$ for a state $y$ of
level $k + 1$ with parent $(x, a)$: the product of the weights of the actions on the way to $y$.

Source: these are the realization weights of the sequence form for one player: Y. Shoham and K.
Leyton-Brown, *Multiagent Systems: Algorithmic, Game-Theoretic, and Logical Foundations*, Cambridge
University Press, 2009, Revision 1.1 (2010), §5.2.3. -/
def reach (π : ∀ k, X k → A → ℝ) : ∀ k, X k → ℝ
  | 0, _ => 1
  | k + 1, y => reach π k (parent k y).1 * π k (parent k y).1 (parent k y).2

/-- **The number of descendants of a state at a given depth.** Let $A$ be a type of actions, $X_0,
X_1, \dots$ types of states (the levels), and for every state $y$ of level $k + 1$ let $(x, a) =
\mathrm{parent}_k(y)$ be the state $x$ of level $k$ and the action $a$ that lead to $y$. Suppose
that every level is finite. For a state $x$ of level $k$, its number $c_d(x)$ of descendants at
level $k + d$ is $c_0(x) = 1$ and $c_{d+1}(x) = \sum_y c_d(y)$ over the states $y$ of level $k + 1$
whose parent state is $x$.

Source: the numbers of descendants at a later level used to define the
balanced exploration policy of Y. Bai, C. Jin, S. Mei and T. Yu, *Near-optimal learning of
extensive-form games with imperfect information*, Proceedings of the 39th International Conference
on Machine Learning (ICML), 2022; written here for every depth $d$. -/
def count : ℕ → ∀ k, X k → ℕ
  | 0, _, _ => 1
  | d + 1, k, x => ∑ y : X (k + 1), if (parent k y).1 = x then count d (k + 1) y else 0

/-- **The number of descendants of an action at a given depth.** Let $A$ be a type of actions, $X_0,
X_1, \dots$ types of states (the levels), and for every state $y$ of level $k + 1$ let $(x, a) =
\mathrm{parent}_k(y)$ be the state $x$ of level $k$ and the action $a$ that lead to $y$. Suppose
that every level is finite, and for a state $z$ of level $j$ let $c_d(z)$ be its number of
descendants at level $j + d$. For a state $x$ of level $k$ and an action $a$, the number of
descendants of $(x, a)$ at level $k + 1 + d$ is $c_d(x, a) = \sum_y c_d(y)$ over the states $y$ of
level $k + 1$ with $\mathrm{parent}_k(y) = (x, a)$.

Source: the numbers of descendants of a
state–action pair at a later level used to define the balanced exploration policy of Y. Bai, C. Jin,
S. Mei and T. Yu, *Near-optimal learning of extensive-form games with imperfect information*,
Proceedings of the 39th International Conference on Machine Learning (ICML), 2022; written here for
every depth $d$. -/
def countAction (d k : ℕ) (x : X k) (a : A) : ℕ :=
  ∑ y : X (k + 1), if parent k y = (x, a) then count parent d (k + 1) y else 0

/-- **The balanced policy for a level $h$.** Let $A$ be a type of actions, $X_0, X_1, \dots$ types
of states (the levels), and for every state $y$ of level $k + 1$ let $(x, a) = \mathrm{parent}_k(y)$
be the state $x$ of level $k$ and the action $a$ that lead to $y$. Suppose that every level is
finite and that $A$ is finite. For a state $x$ of level $k \le h$ let $c(x)$ be its number of
descendants at level $h$, and for $k < h$ let $c(x, a)$ be the number of those whose path passes
through the action $a$ at $x$. The balanced policy is $\beta_k(a \mid x) = c(x, a)/c(x)$ for $k < h$
and $c(x) \ne 0$, and $\beta_k(a \mid x) = 1/|A|$ otherwise, in particular at every level $k \ge h$.

Source: the balanced exploration policy of Y. Bai, C. Jin, S. Mei and T. Yu, *Near-optimal learning
of extensive-form games with imperfect information*, Proceedings of the 39th International
Conference on Machine Learning (ICML), 2022. It is also used by C. Fiegel, P. Ménard, T. Kozuno, R.
Munos, V. Perchet and M. Valko, *Adapting to game trees in zero-sum imperfect information games*,
Proceedings of the 40th International Conference on Machine Learning (ICML), 2023. -/
noncomputable def balanced (h k : ℕ) (x : X k) (a : A) : ℝ :=
  if k < h ∧ count parent (h - k) k x ≠ 0 then
    (countAction parent (h - k - 1) k x a : ℝ) / count parent (h - k) k x
  else 1 / Fintype.card A

/-- **The ratio of a policy against a sampling policy.** Let $A$ be a type of actions, $X_0, X_1,
\dots$ types of states (the levels), and for every state $y$ of level $k + 1$ let $(x, a) =
\mathrm{parent}_k(y)$ be the state $x$ of level $k$ and the action $a$ that lead to $y$. For
policies $\mu$ and $\pi$, that is real weights $\mu_k(a \mid x)$ and $\pi_k(a \mid x)$, with the
weights $\rho_\mu$ and $\rho_\pi$ of the states (the products of the weights of the actions on the
way), the ratio at a state $x$ of level $k$ and an action $a$ is $\rho_\pi(x)\pi_k(a \mid
x)/(\rho_\mu(x)\mu_k(a \mid x))$, a quotient by $0$ being $0$.

Source: introduced here as notation. -/
noncomputable def ratio (μ π : ∀ k, X k → A → ℝ) (k : ℕ) (x : X k) (a : A) : ℝ :=
  reach parent π k x * π k x a / (reach parent μ k x * μ k x a)

-- The count at depth `d + 1` is the sum over the actions of the counts of the actions.
private theorem count_succ (d k : ℕ) (x : X k) :
    count parent (d + 1) k x = ∑ a, countAction parent d k x a := by
  simp only [count, countAction]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rcases hp : parent k y with ⟨x', a'⟩
  by_cases hx : x' = x
  · subst hx
    simp [Prod.mk.injEq]
  · simp [hx]

-- A sum over the states of level `k + 1`, weighted by their counts, grouped by their parents.
private theorem sum_children (d k : ℕ) (G : X k × A → ℝ) :
    ∑ y : X (k + 1), (count parent d (k + 1) y : ℝ) * G (parent k y) =
      ∑ x, ∑ a, (countAction parent d k x a : ℝ) * G (x, a) := by
  have h1 : ∀ y : X (k + 1), (count parent d (k + 1) y : ℝ) * G (parent k y) =
      ∑ p : X k × A, if parent k y = p then (count parent d (k + 1) y : ℝ) * G p else 0 := by
    intro y
    rw [sum_ite_eq]
    simp
  simp_rw [h1]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  simp only [countAction, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, sum_mul, ite_mul, zero_mul]

-- The counts of the states of level `k` at depth `d` add up to the number of states of level
-- `k + d`.
omit [Fintype A] [DecidableEq A] in
private theorem sum_count (d : ℕ) :
    ∀ k, ∑ x : X k, count parent d k x = Fintype.card (X (k + d)) := by
  induction d with
  | zero => intro k; simp [count]
  | succ d ih =>
    intro k
    simp only [count]
    rw [Finset.sum_comm]
    have h : ∀ y : X (k + 1), (∑ x : X k, if (parent k y).1 = x then count parent d (k + 1) y
        else 0) = count parent d (k + 1) y := fun y => by rw [sum_ite_eq]; simp
    simp_rw [h]
    rw [ih (k + 1), show k + 1 + d = k + (d + 1) by omega]

-- The count-weighted ratio of the reach probabilities of `π` and of the balanced policy at
-- level `k`.
private noncomputable def weighted (h : ℕ) (π : ∀ k, X k → A → ℝ) (k : ℕ) : ℝ :=
  ∑ x : X k, (count parent (h - k) k x : ℝ) *
    (reach parent π k x / reach parent (balanced parent h) k x)

-- Reach probabilities of a policy that is nonnegative at the levels below `k` are nonnegative.
omit [Fintype A] [DecidableEq A] [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)] in
private theorem reach_nonneg {π : ∀ k, X k → A → ℝ} {h : ℕ} (hπ0 : ∀ k ≤ h, ∀ x a, 0 ≤ π k x a) :
    ∀ k ≤ h, ∀ x : X k, 0 ≤ reach parent π k x
  | 0, _, _ => zero_le_one
  | k + 1, hk, y => mul_nonneg (reach_nonneg hπ0 k (by omega) _) (hπ0 k (by omega) _ _)

-- The balanced policy is nonnegative.
private theorem balanced_nonneg (h k : ℕ) (x : X k) (a : A) : 0 ≤ balanced parent h k x a := by
  unfold balanced
  split_ifs <;> positivity

-- One level down the weighted sum does not increase, and it stays the same when every action
-- has a descendant at level `h` and `π` sums to one.
private theorem weighted_succ {h k : ℕ} (hk : k < h) {π : ∀ k, X k → A → ℝ}
    (hπ0 : ∀ k ≤ h, ∀ x a, 0 ≤ π k x a) (hπ1 : ∀ k ≤ h, ∀ x, ∑ a, π k x a ≤ 1) :
    weighted parent h π (k + 1) ≤ weighted parent h π k ∧
      ((∀ (x : X k) a, 0 < countAction parent (h - k - 1) k x a) →
        (∀ x, ∑ a, π k x a = 1) → weighted parent h π (k + 1) = weighted parent h π k) := by
  obtain ⟨d, hd⟩ : ∃ d, h - k = d + 1 := ⟨h - k - 1, by omega⟩
  have hd' : h - (k + 1) = d := by omega
  have hd'' : h - k - 1 = d := by omega
  -- the weighted sum at level `k + 1`, grouped by parents
  have e1 : weighted parent h π (k + 1) = ∑ x : X k,
      (reach parent π k x / reach parent (balanced parent h) k x) *
        ∑ a, (countAction parent d k x a : ℝ) * (π k x a / balanced parent h k x a) := by
    calc weighted parent h π (k + 1) = ∑ y : X (k + 1), (count parent d (k + 1) y : ℝ) *
          (fun p : X k × A => reach parent π k p.1 * π k p.1 p.2 /
            (reach parent (balanced parent h) k p.1 * balanced parent h k p.1 p.2))
            (parent k y) := by
          simp only [weighted, hd']
          rfl
      _ = ∑ x, ∑ a, (countAction parent d k x a : ℝ) *
          (fun p : X k × A => reach parent π k p.1 * π k p.1 p.2 /
            (reach parent (balanced parent h) k p.1 * balanced parent h k p.1 p.2)) (x, a) :=
          sum_children parent d k (fun p : X k × A => reach parent π k p.1 * π k p.1 p.2 /
            (reach parent (balanced parent h) k p.1 * balanced parent h k p.1 p.2))
      _ = _ := by
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          dsimp only
          rw [mul_div_mul_comm]
          ring
  have e0 : weighted parent h π k =
      ∑ x : X k, (reach parent π k x / reach parent (balanced parent h) k x) *
      (count parent (d + 1) k x : ℝ) := by
    simp only [weighted, hd]
    exact sum_congr rfl fun x _ => by ring
  -- each action term
  have hterm : ∀ (x : X k) (a : A),
      (countAction parent d k x a : ℝ) * (π k x a / balanced parent h k x a) ≤
      (count parent (d + 1) k x : ℝ) * π k x a ∧
      (0 < countAction parent d k x a →
        (countAction parent d k x a : ℝ) * (π k x a / balanced parent h k x a) =
        (count parent (d + 1) k x : ℝ) * π k x a) := by
    intro x a
    have hπ := hπ0 k hk.le x a
    have hle : countAction parent d k x a ≤ count parent (d + 1) k x := by
      rw [count_succ]
      exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
    have heq : 0 < countAction parent d k x a → (countAction parent d k x a : ℝ) *
        (π k x a / balanced parent h k x a) = (count parent (d + 1) k x : ℝ) * π k x a := by
      intro hpos
      have hc : count parent (d + 1) k x ≠ 0 := by omega
      have hβ : balanced parent h k x a =
          (countAction parent d k x a : ℝ) / count parent (d + 1) k x := by
        simp only [balanced, hd, hk, ne_eq, hc, not_false_eq_true, and_self, ite_true,
          Nat.add_sub_cancel]
      rw [hβ]
      have h1 : (countAction parent d k x a : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      have h2 : (count parent (d + 1) k x : ℝ) ≠ 0 := by exact_mod_cast hc
      field_simp
    refine ⟨?_, heq⟩
    rcases Nat.eq_zero_or_pos (countAction parent d k x a) with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul]
      positivity
    · exact (heq hpos).le
  have hsum : ∀ x : X k,
      ∑ a, (countAction parent d k x a : ℝ) * (π k x a / balanced parent h k x a) ≤
      count parent (d + 1) k x := by
    intro x
    calc _ ≤ ∑ a, (count parent (d + 1) k x : ℝ) * π k x a := sum_le_sum fun a _ => (hterm x a).1
      _ = (count parent (d + 1) k x : ℝ) * ∑ a, π k x a := by rw [mul_sum]
      _ ≤ count parent (d + 1) k x := by
        have := hπ1 k hk.le x
        have : (0 : ℝ) ≤ count parent (d + 1) k x := Nat.cast_nonneg _
        nlinarith
  have hR : ∀ x : X k, 0 ≤ reach parent π k x / reach parent (balanced parent h) k x := fun x =>
    div_nonneg (reach_nonneg parent hπ0 k hk.le x)
      (reach_nonneg parent (fun k _ x a => balanced_nonneg parent h k x a) k hk.le x)
  refine ⟨?_, fun hpos hπ1' => ?_⟩
  · rw [e1, e0]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hsum x) (hR x)
  · rw [e1, e0]
    refine sum_congr rfl fun x _ => ?_
    congr 1
    rw [← hd''] at hterm
    calc ∑ a, (countAction parent d k x a : ℝ) * (π k x a / balanced parent h k x a)
        = ∑ a, (count parent (d + 1) k x : ℝ) * π k x a := by
          refine sum_congr rfl fun a _ => ?_
          have := (hterm x a).2
          rw [hd''] at this
          exact this (by have := hpos x a; rwa [hd''] at this)
      _ = count parent (d + 1) k x := by rw [← mul_sum, hπ1' x, mul_one]

-- A state of level `k + 1` counts in the count of the action that leads to it.
omit [Fintype A] in
private theorem count_le_countAction (d k : ℕ) (y : X (k + 1)) :
    count parent d (k + 1) y ≤ countAction parent d k (parent k y).1 (parent k y).2 := by
  unfold countAction
  have h := single_le_sum (f := fun y' : X (k + 1) =>
    if parent k y' = ((parent k y).1, (parent k y).2) then count parent d (k + 1) y' else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ y)
  simpa using h

-- The count of an action is at most the count of its state.
omit [Fintype A] in
private theorem countAction_le_count (d k : ℕ) (x : X k) (a : A) :
    countAction parent d k x a ≤ count parent (d + 1) k x := by
  simp only [countAction, count]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : parent k y = (x, a)
  · simp [hy]
  · simp only [hy, ite_false]
    exact Nat.zero_le _

-- The balanced policy reaches every state that has a descendant at level `h`.
private theorem reach_balanced_pos (h : ℕ) :
    ∀ k ≤ h, ∀ x : X k, 0 < count parent (h - k) k x →
      0 < reach parent (balanced parent h) k x
  | 0, _, _, _ => zero_lt_one
  | k + 1, hk, y, hy => by
    obtain ⟨d, hd⟩ : ∃ d, h - k = d + 1 := ⟨h - k - 1, by omega⟩
    have hd' : h - (k + 1) = d := by omega
    rw [hd'] at hy
    have hA := (count_le_countAction parent d k y).trans_lt' hy
    have hc := (countAction_le_count parent d k _ _).trans_lt' hA
    have hR := reach_balanced_pos h k (by omega) (parent k y).1 (by rw [hd]; exact hc)
    have hβ : 0 < balanced parent h k (parent k y).1 (parent k y).2 := by
      simp only [balanced, hd, show k < h by omega, ne_eq, hc.ne', not_false_eq_true, and_self,
        ite_true, Nat.add_sub_cancel]
      positivity
    exact mul_pos hR hβ

-- The balanced policy is uniform at level `h`.
private theorem balanced_self (h : ℕ) (x : X h) (a : A) :
    balanced parent h h x a = 1 / Fintype.card A := by
  simp [balanced]

-- The weighted sum does not increase from level `0` to level `j ≤ h`, and it stays the same when
-- every action has a descendant at level `h` and `π` sums to one.
private theorem weighted_le {h : ℕ} {π : ∀ k, X k → A → ℝ}
    (hπ0 : ∀ k ≤ h, ∀ x a, 0 ≤ π k x a) (hπ1 : ∀ k ≤ h, ∀ x, ∑ a, π k x a ≤ 1) :
    ∀ j ≤ h, weighted parent h π j ≤ weighted parent h π 0 ∧
      ((∀ k < h, ∀ (x : X k) a, 0 < countAction parent (h - k - 1) k x a) →
        (∀ k ≤ h, ∀ x, ∑ a, π k x a = 1) → weighted parent h π j = weighted parent h π 0)
  | 0, _ => ⟨le_rfl, fun _ _ => rfl⟩
  | j + 1, hj => by
    obtain ⟨ih1, ih2⟩ := weighted_le hπ0 hπ1 j (by omega)
    obtain ⟨s1, s2⟩ := weighted_succ parent (show j < h by omega) hπ0 hπ1
    exact ⟨s1.trans ih1, fun hpos hπ1' =>
      (s2 (hpos j (by omega)) (hπ1' j (by omega))).trans (ih2 hpos hπ1')⟩

-- The weighted sum at level `0` is the number of states of level `h`.
private theorem weighted_zero (h : ℕ) (π : ∀ k, X k → A → ℝ) :
    weighted parent h π 0 = Fintype.card (X h) := by
  have e := sum_count parent h 0
  rw [Nat.zero_add] at e
  simp only [weighted, Nat.sub_zero, reach, div_one, mul_one]
  exact_mod_cast e

-- At level `h` the sum of the ratios over the actions is `|A|` times the ratio of the reach
-- probabilities times the total weight of `π`.
private theorem sum_ratio_self (h : ℕ) (π : ∀ k, X k → A → ℝ) (x : X h) :
    ∑ a, ratio parent (balanced parent h) π h x a = Fintype.card A *
      ((reach parent π h x / reach parent (balanced parent h) h x) * ∑ a, π h x a) := by
  simp only [ratio, balanced_self, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_inv_rev, inv_inv, div_eq_mul_inv]
  ring

/-- **For finite levels of states, a finite nonempty set of actions, a level $h$ and every policy
$\pi$ with $\pi \ge 0$ and $\sum_a \pi_k(a \mid x) \le 1$ at the levels $k \le h$, the balanced
policy $\beta$ gives every state–action pair of level $h$ a positive weight, and $\sum_{x \in
X_h}\sum_a \rho_\pi(x)\pi_h(a \mid x)/(\rho_\beta(x)\beta_h(a \mid x)) \le |X_h||A|$, with equality
when $\pi$ sums to one at the levels $k \le h$ and every action at every state of the levels below
$h$ leads to a state with a descendant at level $h$.** Let $A$ be a finite nonempty set of actions,
$X_0, X_1, \dots$ finite sets of states, and for every state $y$ of level $k + 1$ let
$\mathrm{parent}_k(y)$ be the pair of the state of level $k$ and the action that lead to $y$. For a
policy $\mu$, that is weights $\mu_k(a \mid x)$ for the states $x$ of every level $k$, let
$\rho_\mu(x)$ be the product of the weights of the actions on the way to $x$. Fix a level $h$. For a
state $x$ of level $k \le h$ let $c(x)$ be its number of descendants at level $h$, and for $k < h$
let $c(x, a)$ be the sum of $c(y)$ over the states $y$ with $\mathrm{parent}_k(y) = (x, a)$. Let
$\beta_k(a \mid x) = c(x, a)/c(x)$ for $k < h$ and $c(x) \ne 0$, and $\beta_k(a \mid x) = 1/|A|$
otherwise. For a policy $\pi$, $x \in X_h$ and $a \in A$ let $r_\pi(x, a) = \rho_\pi(x)\pi_h(a \mid
x)/(\rho_\beta(x)\beta_h(a \mid x))$, a quotient by $0$ being $0$. Suppose $\pi_k(a \mid x) \ge 0$
and $\sum_{a \in A}\pi_k(a \mid x) \le 1$ for every $k \le h$, $x \in X_k$ and $a \in A$. Then:

1. $\rho_\beta(x)\beta_h(a \mid x) > 0$ for every $x \in X_h$ and $a \in A$;
2. $\sum_{x \in X_h}\sum_{a \in A} r_\pi(x, a) \le |X_h||A|$;
3. if $c(x, a) > 0$ for every $k < h$, $x \in X_k$ and $a \in A$, and $\sum_{a \in A}\pi_k(a \mid x)
   = 1$ for every $k \le h$ and $x \in X_k$, then $\sum_{x \in X_h}\sum_{a \in A} r_\pi(x, a) =
   |X_h||A|$.

Source: the balanced policy and, in substance, the identity of item 3 are in Y. Bai, C. Jin, S. Mei
and T. Yu, *Near-optimal learning of extensive-form games with imperfect information*, Proceedings
of the 39th International Conference on Machine Learning (ICML), 2022. Derived here: item 2, for
policies that sum to at most one and states without descendants at level $h$, with its proof. -/
theorem balanced_coverage [Nonempty A] (h : ℕ) {π : ∀ k, X k → A → ℝ}
    (hπ0 : ∀ k ≤ h, ∀ x a, 0 ≤ π k x a) (hπ1 : ∀ k ≤ h, ∀ x, ∑ a, π k x a ≤ 1) :
    (∀ (x : X h) a, 0 < reach parent (balanced parent h) h x * balanced parent h h x a) ∧
      ∑ x : X h, ∑ a, ratio parent (balanced parent h) π h x a ≤
        Fintype.card (X h) * Fintype.card A ∧
      ((∀ k < h, ∀ (x : X k) a, 0 < countAction parent (h - k - 1) k x a) →
        (∀ k ≤ h, ∀ x, ∑ a, π k x a = 1) →
        ∑ x : X h, ∑ a, ratio parent (balanced parent h) π h x a =
          Fintype.card (X h) * Fintype.card A) := by
  have hpos : ∀ (x : X h) a, 0 < reach parent (balanced parent h) h x * balanced parent h h x a :=
    fun x a => mul_pos (reach_balanced_pos parent h h le_rfl x (by simp [count]))
      (by rw [balanced_self]; positivity)
  have hK : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
  have hR : ∀ x : X h, 0 ≤ reach parent π h x / reach parent (balanced parent h) h x := fun x =>
    div_nonneg (reach_nonneg parent hπ0 h le_rfl x)
      (reach_nonneg parent (fun k _ x a => balanced_nonneg parent h k x a) h le_rfl x)
  have hW : weighted parent h π h =
      ∑ x : X h, reach parent π h x / reach parent (balanced parent h) h x := by
    simp [weighted, count]
  obtain ⟨w1, w2⟩ := weighted_le parent hπ0 hπ1 h le_rfl
  rw [weighted_zero, hW] at w1
  refine ⟨hpos, ?_, fun hc hπ1' => ?_⟩
  · simp_rw [sum_ratio_self]
    rw [← mul_sum, mul_comm]
    calc (∑ x : X h, reach parent π h x / reach parent (balanced parent h) h x *
          ∑ a, π h x a) * Fintype.card A
        ≤ (∑ x : X h, reach parent π h x / reach parent (balanced parent h) h x) *
            Fintype.card A := by
          refine mul_le_mul_of_nonneg_right (sum_le_sum fun x _ => ?_) hK
          exact mul_le_of_le_one_right (hR x) (hπ1 h le_rfl x)
      _ ≤ Fintype.card (X h) * Fintype.card A := mul_le_mul_of_nonneg_right w1 hK
  · have e := w2 hc hπ1'
    rw [weighted_zero, hW] at e
    simp_rw [sum_ratio_self, hπ1' h le_rfl, mul_one]
    rw [← mul_sum, e, mul_comm]

/-- **For finite levels of states, a finite nonempty set of actions, a level $h$, a policy $\pi$
with $\pi \ge 0$ and $\sum_a \pi_k(a \mid x) \le 1$ at the levels $k \le h$, weights $w(x) \ge 0$ at
level $h$ with $\sum_{x \in X_h} w(x)\rho_\pi(x) \le 1$ and losses $|\ell(x, a)| \le 1$, the sum of
the estimate $r_\pi(x, a)\ell(x, a)$ over the pairs $(x, a)$ with the weights
$w(x)\rho_\beta(x)\beta_h(a \mid x)$ of the balanced policy $\beta$ is $\sum_{x, a}
w(x)\rho_\pi(x)\pi_h(a \mid x)\ell(x, a)$, and the sum of its squares with the same weights is at
most $|X_h||A|$.** Let $A$ be a finite nonempty set of actions, $X_0, X_1, \dots$ finite sets of
states, and for every state $y$ of level $k + 1$ let $\mathrm{parent}_k(y)$ be the pair of the state
of level $k$ and the action that lead to $y$. For a policy $\mu$, that is weights $\mu_k(a \mid x)$
for the states $x$ of every level $k$, let $\rho_\mu(x)$ be the product of the weights of the
actions on the way to $x$. Fix a level $h$. For a state $x$ of level $k \le h$ let $c(x)$ be its
number of descendants at level $h$, and for $k < h$ let $c(x, a)$ be the sum of $c(y)$ over the
states $y$ with $\mathrm{parent}_k(y) = (x, a)$. Let $\beta_k(a \mid x) = c(x, a)/c(x)$ for $k < h$
and $c(x) \ne 0$, and $\beta_k(a \mid x) = 1/|A|$ otherwise. For a policy $\pi$, $x \in X_h$ and $a
\in A$ let $r_\pi(x, a) = \rho_\pi(x)\pi_h(a \mid x)/(\rho_\beta(x)\beta_h(a \mid x))$, a quotient
by $0$ being $0$. Suppose $\pi_k(a \mid x) \ge 0$ and $\sum_{a \in A}\pi_k(a \mid x) \le 1$ for
every $k \le h$, $x \in X_k$ and $a \in A$. Let $w(x) \ge 0$ for $x \in X_h$ with $\sum_{x \in X_h}
w(x)\rho_\pi(x) \le 1$, and let $\ell(x, a)$ be real numbers with $|\ell(x, a)| \le 1$. Then:

1. $\sum_{x \in X_h}\sum_{a \in A} w(x)\rho_\beta(x)\beta_h(a \mid x)\,r_\pi(x, a)\ell(x, a) =
   \sum_{x \in X_h}\sum_{a \in A} w(x)\rho_\pi(x)\pi_h(a \mid x)\ell(x, a)$;
2. $\sum_{x \in X_h}\sum_{a \in A} w(x)\rho_\beta(x)\beta_h(a \mid x)\,(r_\pi(x, a)\ell(x, a))^2 \le
   |X_h||A|$.

The weights $w(x)\rho_\beta(x)\beta_h(a \mid x)$ need not sum to one. When they sum to at most one,
the two sums stand for the mean and the second moment of the estimate for one pair $(x, a)$ drawn
with these weights as probabilities, read as $0$ when no pair is drawn. When $w(x)$ is the product
of the chances of the environment on the way to $x$, that is the chance of the first state times the
chances of the next states given the state and the action, this pair stands for the state and the
action at level $h$ of one play of $\beta$.

Source: in substance, importance-weighted estimates of losses from the play of the balanced policy
are in Y. Bai, C. Jin, S. Mei and T. Yu, *Near-optimal learning of extensive-form games with
imperfect information*, Proceedings of the 39th International Conference on Machine Learning
(ICML), 2022. Derived here: items 1 and 2 in this form, with their proofs. -/
theorem balanced_estimate [Nonempty A] (h : ℕ) {π : ∀ k, X k → A → ℝ}
    (hπ0 : ∀ k ≤ h, ∀ x a, 0 ≤ π k x a) (hπ1 : ∀ k ≤ h, ∀ x, ∑ a, π k x a ≤ 1)
    {w : X h → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw : ∑ x, w x * reach parent π h x ≤ 1)
    {ℓ : X h → A → ℝ} (hℓ : ∀ x a, |ℓ x a| ≤ 1) :
    let β := balanced parent h
    ∑ x, ∑ a, w x * (reach parent β h x * β h x a) * (ratio parent β π h x a * ℓ x a) =
        ∑ x, ∑ a, w x * (reach parent π h x * π h x a) * ℓ x a ∧
      ∑ x, ∑ a, w x * (reach parent β h x * β h x a) * (ratio parent β π h x a * ℓ x a) ^ 2 ≤
        Fintype.card (X h) * Fintype.card A := by
  intro β
  obtain ⟨hpos, hsum, -⟩ := balanced_coverage parent h hπ0 hπ1
  have hρ : ∀ x : X h, 0 ≤ reach parent π h x := reach_nonneg parent hπ0 h le_rfl
  have hcancel : ∀ (x : X h) a, reach parent β h x * β h x a * ratio parent β π h x a =
      reach parent π h x * π h x a := fun x a => by
    simp only [ratio]
    exact mul_div_cancel₀ _ (hpos x a).ne'
  refine ⟨sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_, ?_⟩
  · rw [← hcancel x a]
    ring
  · refine le_trans (sum_le_sum fun x _ => sum_le_sum fun a _ => ?_) hsum
    have hr : 0 ≤ ratio parent β π h x a :=
      div_nonneg (mul_nonneg (hρ x) (hπ0 h le_rfl x a)) (hpos x a).le
    have hwρ : w x * reach parent π h x ≤ 1 :=
      (single_le_sum (f := fun x => w x * reach parent π h x)
        (fun x _ => mul_nonneg (hw0 x) (hρ x)) (mem_univ x)).trans hw
    have hπa : π h x a ≤ 1 :=
      (single_le_sum (fun a _ => hπ0 h le_rfl x a) (mem_univ a)).trans (hπ1 h le_rfl x)
    have hℓ2 : ℓ x a ^ 2 ≤ 1 := by
      have := hℓ x a
      nlinarith [abs_nonneg (ℓ x a), sq_abs (ℓ x a)]
    have hwρπ : w x * (reach parent π h x * π h x a) ≤ 1 := by
      have h0 : 0 ≤ w x * reach parent π h x := mul_nonneg (hw0 x) (hρ x)
      calc w x * (reach parent π h x * π h x a) = w x * reach parent π h x * π h x a := by ring
        _ ≤ 1 * 1 := mul_le_mul hwρ hπa (hπ0 h le_rfl x a) zero_le_one
        _ = 1 := one_mul 1
    have e : w x * (reach parent β h x * β h x a) * (ratio parent β π h x a * ℓ x a) ^ 2 =
        w x * (reach parent π h x * π h x a) * ratio parent β π h x a * ℓ x a ^ 2 := by
      rw [← hcancel x a]
      ring
    rw [e]
    have h1 : 0 ≤ w x * (reach parent π h x * π h x a) :=
      mul_nonneg (hw0 x) (mul_nonneg (hρ x) (hπ0 h le_rfl x a))
    calc w x * (reach parent π h x * π h x a) * ratio parent β π h x a * ℓ x a ^ 2
        ≤ 1 * ratio parent β π h x a * 1 := by
          gcongr
      _ = ratio parent β π h x a := by ring

/-- **On a tree with one state per level in which only the action $a_0$ leads on, the uniform policy
on a finite nonempty set $A$ of actions gives level $h$ the weight $|A|^{-h}$ and the balanced
policy the weight $1$; for the policy that always plays $a_0$, the second moment of the ratio at
level $h$ is $|A|^{h+1}$ under the uniform policy and $|A|$ under the balanced policy.** Let $A$ be
a finite nonempty set of actions and $a_0 \in A$. Let every level consist of one state, and let the
parent of the state of level $k + 1$ be the state of level $k$ with the action $a_0$. Let $u_k(a) =
1/|A|$ be the uniform policy, $\pi_k(a) = 1$ for $a = a_0$ and $0$ otherwise, and $\beta$ the
balanced policy for the level $h$: $\beta_k(a) = c(a)/c$ for $k < h$, where $c = 1$ is the number of
descendants at level $h$ of the state of level $k$ and $c(a)$ the number of those reached through
$a$, and $\beta_k(a) = 1/|A|$ for $k \ge h$. Let $\rho_\mu$ be the product of the weights of a
policy $\mu$ on the way, and $r_\mu(a) = \rho_\pi\pi_h(a)/(\rho_\mu\mu_h(a))$ at level $h$. Then:

1. $\rho_u = |A|^{-h}$ and $\rho_\beta = 1$ at level $h$;
2. $\sum_{a \in A}\rho_u u_h(a)\,r_u(a)^2 = |A|^{h+1}$;
3. $\sum_{a \in A}\rho_\beta\beta_h(a)\,r_\beta(a)^2 = |A|$.

Source: derived here, with its proof. -/
theorem uniform_vs_balanced [Nonempty A] (a₀ : A) (h : ℕ) :
    let parent : ∀ k, (fun _ : ℕ => Unit) (k + 1) → (fun _ : ℕ => Unit) k × A :=
      fun _ _ => ((), a₀)
    let unif : ∀ k, (fun _ : ℕ => Unit) k → A → ℝ := fun _ _ _ => 1 / Fintype.card A
    let π : ∀ k, (fun _ : ℕ => Unit) k → A → ℝ := fun _ _ a => if a = a₀ then 1 else 0
    let β := balanced (X := fun _ : ℕ => Unit) parent h
    reach (X := fun _ : ℕ => Unit) parent unif h () = (1 / Fintype.card A) ^ h ∧
      reach (X := fun _ : ℕ => Unit) parent β h () = 1 ∧
      ∑ a, reach (X := fun _ : ℕ => Unit) parent unif h () * unif h () a *
          ratio (X := fun _ : ℕ => Unit) parent unif π h () a ^ 2 = Fintype.card A ^ (h + 1) ∧
      ∑ a, reach (X := fun _ : ℕ => Unit) parent β h () * β h () a *
          ratio (X := fun _ : ℕ => Unit) parent β π h () a ^ 2 = Fintype.card A := by
  intro parent unif π β
  have hK : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hcount : ∀ d k, count (X := fun _ : ℕ => Unit) parent d k () = 1 := by
    intro d
    induction d with
    | zero => intro k; rfl
    | succ d ih => intro k; simp [count, ih]
  have hβ : ∀ k < h, β k () a₀ = 1 := by
    intro k hk
    simp only [β, balanced, hcount, hk, ne_eq, one_ne_zero, not_false_eq_true, and_self,
      ite_true, Nat.cast_one, div_one]
    simp [countAction, hcount, parent]
  have hunif : ∀ k, reach (X := fun _ : ℕ => Unit) parent unif k () = (1 / Fintype.card A) ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change reach (X := fun _ : ℕ => Unit) parent unif k () * unif k () a₀ = _
      rw [ih, pow_succ]
  have hπ : ∀ k, reach (X := fun _ : ℕ => Unit) parent π k () = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change reach (X := fun _ : ℕ => Unit) parent π k () * π k () a₀ = _
      simp [ih, π]
  have hreachβ : ∀ k ≤ h, reach (X := fun _ : ℕ => Unit) parent β k () = 1 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      change reach (X := fun _ : ℕ => Unit) parent β k () * β k () a₀ = _
      rw [ih (by omega), hβ k (by omega), mul_one]
  have hβh : ∀ a, β h () a = 1 / Fintype.card A := fun a => by simp [β, balanced]
  refine ⟨hunif h, hreachβ h le_rfl, ?_, ?_⟩
  · simp only [ratio, hunif, hπ, unif, π]
    rw [sum_eq_single a₀ (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true]
    field_simp
    rw [pow_succ, ← mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hK.ne', one_pow, one_mul]
  · simp only [ratio, hreachβ h le_rfl, hπ, hβh, π]
    rw [sum_eq_single a₀ (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true]
    field_simp

end MathlibExt.GameTheory.BalancedTreeExploration
