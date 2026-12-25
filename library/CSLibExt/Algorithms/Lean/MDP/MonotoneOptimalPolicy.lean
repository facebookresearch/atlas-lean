/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Monotone optimal policies

For a finite discounted Markov decision process whose states and actions are linearly ordered,
suppose that higher states have higher rewards and stochastically higher next states, and that
the rewards and the tail probabilities `q k s a = ∑_{y ≥ k} P(s, a, y)` have increasing
differences in the state and the action. Then the optimal value is nondecreasing and there is an
optimal deterministic policy that is nondecreasing in the state.

* `monotone_maximizers`: if `f` has increasing differences, the maximizers of `f x ·` move up with
  `x` in the strong set order, and the largest and the smallest maximizers are nondecreasing.
* `monotone_optimal_policy`: under the four conditions above, every nondecreasing value function
  keeps these properties under the Bellman update, the optimal value is nondecreasing, the optimal
  action values have increasing differences, and the policies choosing the largest or the
  smallest optimal action are nondecreasing and optimal.

## Implementation notes

A nondecreasing function `V` on a finite chain is integrated against a signed weight `d` whose
tails `∑_{y ≥ k} d y` are nonnegative and whose total is zero: the sum `∑ y, d y * V y` is then
nonnegative, by induction on the number of states above `k` for the sums
`∑_{y ≥ k} d y * (V y - V k)`. The two weights used are the differences of two transition rows and
the mixed second difference of four rows.

## References

* [D. Katselis, *Lecture 9: Discounted Cost MDPs, Value and Policy Iteration, Monotone Policies*,
  ECE586, University of Illinois at Urbana-Champaign, 2019][katselis2019monotone] (read:
  Section 9.5).
* D. M. Topkis, *Minimizing a submodular function on a lattice*, Operations Research 26(2),
  305–321, 1978 (not read; unverified).
* R. F. Serfozo, *Monotone optimal policies for Markov decision processes*, Mathematical
  Programming Studies 6, 202–215, 1976 (not read; unverified).
* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley,
  1994 (not read; unverified).
* J. E. Smith and K. F. McCardle, *Structural properties of stochastic dynamic programs*,
  Operations Research 50(5), 796–809, 2002 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset Filter Topology

/-- **Topkis's lemma on chains.** Let $X$ and $Y$ be linearly ordered sets and $f$ a real function
on $X \times Y$ with increasing differences: $f(x', y) - f(x, y) \le f(x', y') - f(x, y')$
whenever $x \le x'$ and $y \le y'$. Then:

1. if $x \le x'$, $y$ maximizes $f(x, \cdot)$ and $y'$ maximizes $f(x', \cdot)$, then
   $\max(y, y')$ maximizes $f(x', \cdot)$ and $\min(y, y')$ maximizes $f(x, \cdot)$;
2. every map $\sigma$ from $X$ to $Y$ such that $\sigma(x)$ is the largest maximizer of
   $f(x, \cdot)$ for every $x$ is nondecreasing;
3. every map $\sigma$ from $X$ to $Y$ such that $\sigma(x)$ is the smallest maximizer of
   $f(x, \cdot)$ for every $x$ is nondecreasing.

Source: items 2 and 3 are, for minimizers of functions with decreasing differences, Theorem 9.5.3
of [D. Katselis, *Lecture 9: Discounted Cost MDPs, Value and Policy Iteration, Monotone Policies*,
ECE586, University of Illinois at Urbana-Champaign, 2019 (p. 9-16)][katselis2019monotone] (read:
Section 9.5), which proves the case of unique minimizers and attributes the theorem to Topkis.
Derived here: item 1, and items 2 and 3 with ties. Background: D. M. Topkis, *Minimizing a
submodular function on a lattice*, Operations Research 26(2), 305–321, 1978 (not read;
unverified). -/
theorem monotone_maximizers {X Y : Type*} [LinearOrder X] [LinearOrder Y] {f : X → Y → ℝ}
    (hf : ∀ x x' y y', x ≤ x' → y ≤ y' → f x' y - f x y ≤ f x' y' - f x y') :
    (∀ x x' y y', x ≤ x' → (∀ b, f x b ≤ f x y) → (∀ b, f x' b ≤ f x' y') →
      (∀ b, f x' b ≤ f x' (max y y')) ∧ ∀ b, f x b ≤ f x (min y y')) ∧
    (∀ σ : X → Y, (∀ x b, f x b ≤ f x (σ x)) → (∀ x y, (∀ b, f x b ≤ f x y) → y ≤ σ x) →
      Monotone σ) ∧
    (∀ σ : X → Y, (∀ x b, f x b ≤ f x (σ x)) → (∀ x y, (∀ b, f x b ≤ f x y) → σ x ≤ y) →
      Monotone σ) := by
  have item1 : ∀ x x' y y', x ≤ x' → (∀ b, f x b ≤ f x y) → (∀ b, f x' b ≤ f x' y') →
      (∀ b, f x' b ≤ f x' (max y y')) ∧ ∀ b, f x b ≤ f x (min y y') := by
    intro x x' y y' hx hy hy'
    rcases le_total y y' with h | h
    · rw [max_eq_right h, min_eq_left h]
      exact ⟨hy', hy⟩
    · rw [max_eq_left h, min_eq_right h]
      have hd := hf x x' y' y hx h
      refine ⟨fun b => ?_, fun b => ?_⟩
      · linarith [hy y', hy' b]
      · linarith [hy b, hy' y]
  refine ⟨item1, fun σ hσ hlarge x x' hx => ?_, fun σ hσ hsmall x x' hx => ?_⟩
  · have h := (item1 x x' (σ x) (σ x') hx (hσ x) (hσ x')).1
    exact le_trans (le_max_left _ _) (hlarge x' _ h)
  · have h := (item1 x x' (σ x) (σ x') hx (hσ x) (hσ x')).2
    exact le_trans (hsmall x _ h) (min_le_right _ _)

variable {S A : Type*} [Fintype S] [LinearOrder S] [Fintype A] [LinearOrder A] [Nonempty A]
  {M : MDP S A ℝ} {γ : ℝ}

-- For a signed weight with nonnegative tails and a nondecreasing `V`, every tail sum
-- `∑_{y ≥ k} d y * (V y - V k)` is nonnegative.
omit [Fintype A] [LinearOrder A] [Nonempty A] in
private lemma tail_sum_nonneg {d V : S → ℝ} (hV : Monotone V)
    (hd : ∀ k, 0 ≤ ∑ y ∈ univ.filter (fun y => k ≤ y), d y) (k : S) :
    0 ≤ ∑ y ∈ univ.filter (fun y => k ≤ y), d y * (V y - V k) := by
  suffices H : ∀ n, ∀ k : S, (univ.filter (fun y => k < y)).card = n →
      0 ≤ ∑ y ∈ univ.filter (fun y => k ≤ y), d y * (V y - V k) from H _ k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    by_cases hne : (univ.filter (fun y => k < y)).Nonempty
    · set k' := (univ.filter (fun y => k < y)).min' hne with hk'def
      have hkk' : k < k' := (mem_filter.1 (min'_mem _ hne)).2
      have hmin : ∀ y, k < y → k' ≤ y := fun y hy => min'_le _ _ (mem_filter.2 ⟨mem_univ y, hy⟩)
      have hset : univ.filter (fun y => k ≤ y) = insert k (univ.filter (fun y => k' ≤ y)) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · intro hy
          rcases eq_or_lt_of_le hy with h | h
          · exact Or.inl h.symm
          · exact Or.inr (hmin y h)
        · rintro (rfl | hy)
          · exact le_rfl
          · exact (hkk'.trans_le hy).le
      have hnot : k ∉ univ.filter (fun y => k' ≤ y) := by
        simp only [mem_filter, mem_univ, true_and, not_le]
        exact hkk'
      have hcard : (univ.filter (fun y => k' < y)).card < n := by
        rw [← hk]
        refine card_lt_card ⟨fun y hy => ?_, fun h => ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hy ⊢
          exact hkk'.trans hy
        · have := h (mem_filter.2 ⟨mem_univ k', hkk'⟩)
          simp at this
      have hih := ih _ hcard k' rfl
      have hsplit : ∑ y ∈ univ.filter (fun y => k' ≤ y), d y * (V y - V k) =
          ∑ y ∈ univ.filter (fun y => k' ≤ y), d y * (V y - V k') +
            (V k' - V k) * ∑ y ∈ univ.filter (fun y => k' ≤ y), d y := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun y _ => by ring
      rw [hset, sum_insert hnot, sub_self, mul_zero, zero_add, hsplit]
      exact add_nonneg hih (mul_nonneg (sub_nonneg.2 (hV hkk'.le)) (hd k'))
    · have hset : univ.filter (fun y => k ≤ y) = {k} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro hy
          by_contra hne'
          exact hne ⟨y, mem_filter.2 ⟨mem_univ y, lt_of_le_of_ne hy (Ne.symm hne')⟩⟩
        · rintro rfl
          exact le_rfl
      rw [hset, sum_singleton, sub_self, mul_zero]

-- For a signed weight with nonnegative tails and total zero, and a nondecreasing `V`, the sum
-- `∑ y, d y * V y` is nonnegative.
omit [Fintype A] [LinearOrder A] [Nonempty A] in
private lemma sum_mul_nonneg_of_tails [Nonempty S] {d V : S → ℝ} (hV : Monotone V)
    (hd : ∀ k, 0 ≤ ∑ y ∈ univ.filter (fun y => k ≤ y), d y) (hsum : ∑ y, d y = 0) :
    0 ≤ ∑ y, d y * V y := by
  set k₀ := (univ : Finset S).min' univ_nonempty with hk₀
  have hset : univ.filter (fun y => k₀ ≤ y) = univ := by
    ext y
    simp only [mem_filter, mem_univ, true_and, iff_true]
    exact min'_le _ _ (mem_univ y)
  have h := tail_sum_nonneg hV hd k₀
  rw [hset] at h
  have e : ∑ y, d y * V y = ∑ y, d y * (V y - V k₀) + V k₀ * ∑ y, d y := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [e, hsum, mul_zero, add_zero]
  exact h

-- The expected next value of a nondecreasing `V` is nondecreasing in the state and has
-- increasing differences, when the tail probabilities have these properties.
omit [Fintype A] [Nonempty A] in
private lemma expect_props [Nonempty S] (hM : M.Stochastic) {q : S → S → A → ℝ}
    (hq : ∀ k s a, q k s a = ∑ y ∈ univ.filter (fun y => k ≤ y), M.prob s a y)
    (hq2 : ∀ k a, Monotone fun s => q k s a)
    (hq4 : ∀ k s s' a a', s ≤ s' → a ≤ a' → q k s' a - q k s a ≤ q k s' a' - q k s a')
    {V : S → ℝ} (hV : Monotone V) :
    (∀ a s s', s ≤ s' → ∑ y, M.prob s a y * V y ≤ ∑ y, M.prob s' a y * V y) ∧
    ∀ s s' a a', s ≤ s' → a ≤ a' →
      ∑ y, M.prob s' a y * V y - ∑ y, M.prob s a y * V y ≤
        ∑ y, M.prob s' a' y * V y - ∑ y, M.prob s a' y * V y := by
  refine ⟨fun a s s' hs => ?_, fun s s' a a' hs ha => ?_⟩
  · have h := sum_mul_nonneg_of_tails (d := fun y => M.prob s' a y - M.prob s a y) hV
      (fun k => by
        rw [sum_sub_distrib, ← hq, ← hq]
        exact sub_nonneg.2 (hq2 k a hs))
      (by rw [sum_sub_distrib, hM.2, hM.2, sub_self])
    simp only [sub_mul, sum_sub_distrib] at h
    linarith
  · have h := sum_mul_nonneg_of_tails
      (d := fun y => M.prob s' a' y - M.prob s a' y - M.prob s' a y + M.prob s a y) hV
      (fun k => by
        simp only [sum_add_distrib, sum_sub_distrib]
        rw [← hq, ← hq, ← hq, ← hq]
        linarith [hq4 k s s' a a' hs ha])
      (by simp only [sum_add_distrib, sum_sub_distrib, hM.2]; ring)
    simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib] at h
    linarith

-- A greedy policy for the optimal value is optimal.
omit [LinearOrder S] [LinearOrder A] in
private lemma policyValue_eq_of_greedy (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {σ : S → A}
    (hσ : ∀ s b, qValue M γ (optimalValue M γ hM hγ0 hγ1) s b ≤
      qValue M γ (optimalValue M γ hM hγ0 hγ1) s (σ s)) :
    policyValue M γ hM hγ0 hγ1 σ = optimalValue M γ hM hγ0 hγ1 := by
  refine (eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 σ (funext fun s => ?_)).symm
  have h1 : qValue M γ (optimalValue M γ hM hγ0 hγ1) s (σ s) =
      bellman M γ (optimalValue M γ hM hγ0 hγ1) s :=
    le_antisymm (le_sup' _ (mem_univ _)) (sup'_le _ _ fun b _ => hσ s b)
  change qValue M γ (optimalValue M γ hM hγ0 hγ1) s (σ s) = _
  rw [h1]
  exact congrFun (bellman_optimalValue hM hγ0 hγ1) s

/-- **Monotone optimal policies.** Let $M$ be a Markov decision process whose finite nonempty sets
of states $S$ and actions $A$ are linearly ordered, with real rewards $r(s, a)$ and transition
probabilities $P(y \mid s, a)$ that are nonnegative and sum to $1$ over $y$, and let
$0 \le \gamma < 1$. Let $q(k \mid s, a) = \sum_{y \ge k} P(y \mid s, a)$ be the tail
probabilities. Say that a real function $f$ on $S \times A$ has increasing differences if
$f(s', a) - f(s, a) \le f(s', a') - f(s, a')$ whenever $s \le s'$ and $a \le a'$. For a function
$V$ on the states let $Q_V(s, a) = r(s, a) + \gamma \sum_y P(y \mid s, a) V(y)$,
$(TV)(s) = \max_a Q_V(s, a)$ and $T^n V$ the $n$-th iterate; let $V^*$ be the optimal value,
$Q^* = Q_{V^*}$, and $V^\sigma$ the value of a map $\sigma$ from states to actions. Assume that:
$r(\cdot, a)$ is nondecreasing for every action $a$; $q(k \mid \cdot, a)$ is nondecreasing for
every state $k$ and action $a$; $r$ has increasing differences; and $q(k \mid \cdot, \cdot)$ has
increasing differences for every state $k$. Call $\sigma$ a largest (smallest) greedy policy for
$V$ if, for every state $s$, $\sigma(s)$ is the largest (smallest) maximizer of $Q_V(s, \cdot)$.
Then:

1. for every nondecreasing function $V$ on the states, $Q_V(\cdot, a)$ is nondecreasing for every
   action $a$, $Q_V$ has increasing differences, $T^n V$ is nondecreasing for every $n$, and every
   largest or smallest greedy policy for $V$ is nondecreasing;
2. $V^*$ is nondecreasing and $Q^*$ has increasing differences;
3. every largest or smallest greedy policy $\sigma$ for $V^*$ is nondecreasing and optimal:
   $V^\sigma = V^*$;
4. in particular, there is a nondecreasing deterministic policy $\sigma$ with $V^\sigma = V^*$.

Source: item 4 is, for costs, Theorem 9.5.7 of [D. Katselis, *Lecture 9: Discounted Cost MDPs,
Value and Policy Iteration, Monotone Policies*, ECE586, University of Illinois at
Urbana-Champaign, 2019 (p. 9-18)][katselis2019monotone] (read: Section 9.5), whose sketch of the
proof states item 2. Derived here: items 1 and 3, and the proofs. Background: R. F. Serfozo,
*Monotone optimal policies for Markov decision processes*, Mathematical Programming Studies 6,
202–215, 1976 (not read; unverified); D. M. Topkis, *Minimizing a submodular function on a
lattice*, Operations Research 26(2), 305–321, 1978 (not read; unverified); M. L. Puterman, *Markov
Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley, 1994 (not read; unverified);
J. E. Smith and K. F. McCardle, *Structural properties of stochastic dynamic programs*, Operations
Research 50(5), 796–809, 2002 (not read; unverified). -/
theorem monotone_optimal_policy [Nonempty S] (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {q : S → S → A → ℝ}
    (hq : ∀ k s a, q k s a = ∑ y ∈ univ.filter (fun y => k ≤ y), M.prob s a y)
    (hr1 : ∀ a, Monotone fun s => M.reward s a) (hq2 : ∀ k a, Monotone fun s => q k s a)
    (hr3 : ∀ s s' a a', s ≤ s' → a ≤ a' →
      M.reward s' a - M.reward s a ≤ M.reward s' a' - M.reward s a')
    (hq4 : ∀ k s s' a a', s ≤ s' → a ≤ a' → q k s' a - q k s a ≤ q k s' a' - q k s a') :
    (∀ V : S → ℝ, Monotone V →
      (∀ a, Monotone fun s => qValue M γ V s a) ∧
      (∀ s s' a a', s ≤ s' → a ≤ a' →
        qValue M γ V s' a - qValue M γ V s a ≤ qValue M γ V s' a' - qValue M γ V s a') ∧
      (∀ n, Monotone (valueIteration M γ n V)) ∧
      ∀ σ : S → A, (∀ s b, qValue M γ V s b ≤ qValue M γ V s (σ s)) →
        ((∀ s b, (∀ b', qValue M γ V s b' ≤ qValue M γ V s b) → b ≤ σ s) ∨
          (∀ s b, (∀ b', qValue M γ V s b' ≤ qValue M γ V s b) → σ s ≤ b)) → Monotone σ) ∧
    (Monotone (optimalValue M γ hM hγ0 hγ1) ∧
      ∀ s s' a a', s ≤ s' → a ≤ a' →
        qValue M γ (optimalValue M γ hM hγ0 hγ1) s' a -
            qValue M γ (optimalValue M γ hM hγ0 hγ1) s a ≤
          qValue M γ (optimalValue M γ hM hγ0 hγ1) s' a' -
            qValue M γ (optimalValue M γ hM hγ0 hγ1) s a') ∧
    (∀ σ : S → A, (∀ s b, qValue M γ (optimalValue M γ hM hγ0 hγ1) s b ≤
          qValue M γ (optimalValue M γ hM hγ0 hγ1) s (σ s)) →
        ((∀ s b, (∀ b', qValue M γ (optimalValue M γ hM hγ0 hγ1) s b' ≤
            qValue M γ (optimalValue M γ hM hγ0 hγ1) s b) → b ≤ σ s) ∨
          (∀ s b, (∀ b', qValue M γ (optimalValue M γ hM hγ0 hγ1) s b' ≤
            qValue M γ (optimalValue M γ hM hγ0 hγ1) s b) → σ s ≤ b)) →
        Monotone σ ∧ policyValue M γ hM hγ0 hγ1 σ = optimalValue M γ hM hγ0 hγ1) ∧
    ∃ σ : S → A, Monotone σ ∧ policyValue M γ hM hγ0 hγ1 σ = optimalValue M γ hM hγ0 hγ1 := by
  -- One Bellman step from a nondecreasing function.
  have hQ : ∀ V : S → ℝ, Monotone V →
      (∀ a, Monotone fun s => qValue M γ V s a) ∧
      (∀ s s' a a', s ≤ s' → a ≤ a' →
        qValue M γ V s' a - qValue M γ V s a ≤ qValue M γ V s' a' - qValue M γ V s a') := by
    intro V hV
    obtain ⟨h1, h2⟩ := expect_props hM hq hq2 hq4 hV
    refine ⟨fun a s s' hs => ?_, fun s s' a a' hs ha => ?_⟩
    · simp only [qValue]
      exact add_le_add (hr1 a hs) (mul_le_mul_of_nonneg_left (h1 a s s' hs) hγ0)
    · simp only [qValue]
      have := mul_le_mul_of_nonneg_left (h2 s s' a a' hs ha) hγ0
      linarith [hr3 s s' a a' hs ha]
  have hT : ∀ V : S → ℝ, Monotone V → Monotone (bellman M γ V) := by
    intro V hV s s' hs
    exact sup'_le _ _ fun a _ => ((hQ V hV).1 a hs).trans (le_sup' _ (mem_univ a))
  have hiter : ∀ V : S → ℝ, Monotone V → ∀ n, Monotone (valueIteration M γ n V) := by
    intro V hV n
    induction n with
    | zero => simpa [valueIteration] using hV
    | succ n ih =>
      simp only [valueIteration, Function.iterate_succ_apply'] at ih ⊢
      exact hT _ ih
  have hgreedy : ∀ V : S → ℝ, Monotone V → ∀ σ : S → A,
      (∀ s b, qValue M γ V s b ≤ qValue M γ V s (σ s)) →
      ((∀ s b, (∀ b', qValue M γ V s b' ≤ qValue M γ V s b) → b ≤ σ s) ∨
        (∀ s b, (∀ b', qValue M γ V s b' ≤ qValue M γ V s b) → σ s ≤ b)) → Monotone σ := by
    intro V hV σ hσ hext
    have hT1 := monotone_maximizers (f := fun s a => qValue M γ V s a) (hQ V hV).2
    rcases hext with h | h
    · exact hT1.2.1 σ hσ h
    · exact hT1.2.2 σ hσ h
  -- The optimal value is the limit of value iteration from zero.
  have hVs : Monotone (optimalValue M γ hM hγ0 hγ1) := by
    intro s s' hs
    have hlim := tendsto_valueIteration hM hγ0 hγ1 (0 : S → ℝ)
    have h1 := tendsto_pi_nhds.1 hlim s
    have h2 := tendsto_pi_nhds.1 hlim s'
    exact le_of_tendsto_of_tendsto' h1 h2 fun n => hiter 0 (fun _ _ _ => le_rfl) n hs
  refine ⟨fun V hV => ⟨(hQ V hV).1, (hQ V hV).2, hiter V hV, hgreedy V hV⟩,
    ⟨hVs, (hQ _ hVs).2⟩, fun σ hσ hext => ⟨hgreedy _ hVs σ hσ hext,
      policyValue_eq_of_greedy hM hγ0 hγ1 hσ⟩, ?_⟩
  -- The largest greedy policy.
  classical
  set Qs := qValue M γ (optimalValue M γ hM hγ0 hγ1) with hQs
  have hne : ∀ s, (univ.filter fun b => ∀ b', Qs s b' ≤ Qs s b).Nonempty := fun s => by
    obtain ⟨b, -, hb⟩ := exists_max_image univ (Qs s) univ_nonempty
    exact ⟨b, mem_filter.2 ⟨mem_univ b, fun b' => hb b' (mem_univ b')⟩⟩
  set σ : S → A := fun s => (univ.filter fun b => ∀ b', Qs s b' ≤ Qs s b).max' (hne s) with hσ
  have hσmax : ∀ s b, Qs s b ≤ Qs s (σ s) := fun s b =>
    (mem_filter.1 (max'_mem _ (hne s))).2 b
  have hσlarge : ∀ s b, (∀ b', Qs s b' ≤ Qs s b) → b ≤ σ s := fun s b hb =>
    le_max' _ _ (mem_filter.2 ⟨mem_univ b, hb⟩)
  exact ⟨σ, hgreedy _ hVs σ hσmax (Or.inl hσlarge), policyValue_eq_of_greedy hM hγ0 hγ1 hσmax⟩

end Cslib.Algorithms.Lean.MarkovDecision
