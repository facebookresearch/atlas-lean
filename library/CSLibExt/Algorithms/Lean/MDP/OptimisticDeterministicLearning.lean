/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.TabularEpisodicMDP

/-!
# Optimistic learning in deterministic episodic decision processes

In an episodic decision process with deterministic transitions `f h s a` and rewards `r h s a`
that the learner does not know, the learner keeps a table of action values `Q h s a`, larger than
the optimal ones, plays greedily for it, and after each episode copies into the visited entries
what it observed: the reward plus the largest entry of the next stage at the observed next state.
No exploration bonus and no model are used. The table stays optimistic, an episode that leaves
the table unchanged is optimal, and the total loss over all episodes, the sum of the optimal
value minus the collected reward, is at most the initial overestimate `∑ (Q⁰ - Q⋆)`, whatever the
number of episodes (`optimistic_deterministic_learning_regret`). For tabular episodic processes
(`CountableEpisodicMDP`) with deterministic transitions, rewards in `[0, 1]` and the initial table
`H - h`, this bound is `|S| |A| H (H + 1) / 2` (`optimistic_deterministic_learning_episodicMDP`).

## References

* [S. Koenig and R. G. Simmons, *The Effect of Representation and Knowledge on Goal-Directed
  Exploration with Reinforcement-Learning Algorithms*, Machine Learning 22, 227–250,
  1996][koenig1996effect] (read: Section 6.1.1, Lemmas 1 and 2 and Theorem 2).
* [Z. Wen and B. Van Roy, *Efficient Exploration and Value Function Generalization in
  Deterministic Systems*, Advances in Neural Information Processing Systems 26,
  2013][wen2013efficient] (read: Sections 2, 3 and 4.2).
* [E. Even-Dar and Y. Mansour, *Convergence of Optimistic and Incremental Q-Learning*, Advances
  in Neural Information Processing Systems 14, 2001][evendar2001convergence] (read: Section 4).
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {H : ℕ}

-- Telescoping over the stages.
omit [Fintype S] [Fintype A] [Nonempty A] in
private theorem sum_castSucc_sub_succ : ∀ {n : ℕ} (g : Fin (n + 1) → ℝ),
    ∑ h : Fin n, (g h.castSucc - g h.succ) = g 0 - g (Fin.last n)
  | 0, g => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_castSucc_sub_succ (fun i => g i.castSucc)
    simp only [Fin.succ_castSucc] at ih ⊢
    rw [ih, Fin.succ_last]
    simp

omit [Fintype S] in
-- The largest entry of a row is the entry of a maximizing action.
private theorem sup'_eq_of_greedy {q : A → ℝ} {a : A} (h : ∀ b, q b ≤ q a) :
    univ.sup' univ_nonempty q = q a :=
  le_antisymm (sup'_le _ _ fun b _ => h b) (le_sup' _ (mem_univ a))

omit [Fintype S] in
private theorem sup'_mono {q q' : A → ℝ} (h : ∀ b, q b ≤ q' b) :
    univ.sup' univ_nonempty q ≤ univ.sup' univ_nonempty q' :=
  sup'_le _ _ fun b _ => (h b).trans (le_sup' _ (mem_univ b))

/-- **Optimistic learning in a deterministic episodic process.** Let $S$ be a finite set of
states, $A$ a finite nonempty set of actions and $H \ge 0$ a horizon. At stage
$h \in \{0, \dots, H - 1\}$, the action $a$ in the state $s$ gives the real reward $r_h(s, a)$ and
leads to the state $f_h(s, a)$. Let $Q^*$ be the optimal action values: $Q^*_H = 0$ and
$Q^*_h(s, a) = r_h(s, a) + \max_b Q^*_{h+1}(f_h(s, a), b)$, so that
$V^*_0(s) = \max_a Q^*_0(s, a)$ is the largest total reward of an episode started in $s$. A
learner that knows neither $f$ nor $r$ keeps a table $Q^k$ with $Q^k_H = 0$ and $Q^0 \ge Q^*$. In
episode $k = 0, 1, \dots$ it starts in any state $x_{k,0}$, takes at each stage $h$ an action
$a_{k,h}$ that maximizes $Q^k_h(x_{k,h}, \cdot)$, and observes the reward
$r_h(x_{k,h}, a_{k,h})$ and the next state $x_{k,h+1} = f_h(x_{k,h}, a_{k,h})$. After the episode
it sets $Q^{k+1}_h(x_{k,h}, a_{k,h}) = r_h(x_{k,h}, a_{k,h}) + \max_b Q^k_{h+1}(x_{k,h+1}, b)$ for
every stage $h < H$ and keeps all the other entries. Write
$\ell_k = V^*_0(x_{k,0}) - \sum_{h<H} r_h(x_{k,h}, a_{k,h})$ for the loss of episode $k$. Then:

1. $Q^k \ge Q^*$ for every $k$;
2. $\ell_k \ge 0$, and $\ell_k = 0$ if the episode leaves the table unchanged, $Q^{k+1} = Q^k$;
3. for every number $K$ of episodes,
   $$\sum_{k<K} \ell_k \le \sum_{h<H} \sum_{s, a} \bigl(Q^0_h(s, a) - Q^*_h(s, a)\bigr);$$
4. if the rewards are integers, the number of episodes $k < K$ with $\ell_k \ne 0$ is at most the
   same sum.

Source: derived here, by the argument of Lemma 1 (p. 12) of [S. Koenig and R. G. Simmons, *The
Effect of Representation and Knowledge on Goal-Directed Exploration with Reinforcement-Learning
Algorithms*, Machine Learning 22, 227–250, 1996][koenig1996effect] (read in the authors' copy),
the decrease of the sum of the table. There it is for reaching a goal state in a deterministic
state space with a penalty of one per action, and for tables that never increase: either
consistent initial values and the plain copy, or initial values that never underestimate and the
smaller of the old entry and the copy. Here the table is only optimistic, the update is the plain
copy, an entry may go up, the horizon is finite and the rewards are any real numbers. Background:
Section 4.2 of [Z. Wen and B. Van Roy, *Efficient Exploration and Value Function Generalization in
Deterministic Systems*, Advances in Neural Information Processing Systems 26,
2013][wen2013efficient] (read), where optimistic constraint propagation, an algorithm that keeps
the action values consistent with all past observations, is suboptimal in at most $|S| |A| H$
episodes when it knows nothing about the values; and Section 4 of [E. Even-Dar and Y. Mansour,
*Convergence of Optimistic and Incremental Q-Learning*, Advances in Neural Information Processing
Systems 14, 2001][evendar2001convergence] (read), where optimistic Q-learning with random
transitions and discounting, from large enough initial values, becomes nearly optimal in the limit
(Theorem 4.6). -/
theorem optimistic_deterministic_learning_regret [DecidableEq S] [DecidableEq A]
    (f : Fin H → S → A → S) (r : Fin H → S → A → ℝ)
    (Qs : Fin (H + 1) → S → A → ℝ) (hQs_last : ∀ s b, Qs (Fin.last H) s b = 0)
    (hQs : ∀ h s b, Qs h.castSucc s b = r h s b + univ.sup' univ_nonempty (Qs h.succ (f h s b)))
    (Q : ℕ → Fin (H + 1) → S → A → ℝ) (x : ℕ → Fin (H + 1) → S) (a : ℕ → Fin H → A)
    (hQ0 : ∀ h s b, Qs h s b ≤ Q 0 h s b) (hlast : ∀ k s b, Q k (Fin.last H) s b = 0)
    (hx : ∀ k h, x k h.succ = f h (x k h.castSucc) (a k h))
    (hgreedy : ∀ k h b,
      Q k h.castSucc (x k h.castSucc) b ≤ Q k h.castSucc (x k h.castSucc) (a k h))
    (hupd : ∀ k h s b, Q (k + 1) h.castSucc s b =
      if s = x k h.castSucc ∧ b = a k h then
        r h s b + univ.sup' univ_nonempty (Q k h.succ (x k h.succ))
      else Q k h.castSucc s b) :
    (∀ k h s b, Qs h s b ≤ Q k h s b) ∧
    (∀ k, 0 ≤ univ.sup' univ_nonempty (Qs 0 (x k 0)) - ∑ h, r h (x k h.castSucc) (a k h)) ∧
    (∀ k, Q (k + 1) = Q k →
      univ.sup' univ_nonempty (Qs 0 (x k 0)) = ∑ h, r h (x k h.castSucc) (a k h)) ∧
    (∀ K, ∑ k ∈ range K,
      (univ.sup' univ_nonempty (Qs 0 (x k 0)) - ∑ h, r h (x k h.castSucc) (a k h)) ≤
        ∑ h : Fin H, ∑ s, ∑ b, (Q 0 h.castSucc s b - Qs h.castSucc s b)) ∧
    ((∀ h s b, ∃ n : ℤ, r h s b = n) → ∀ K,
      (((range K).filter fun k => univ.sup' univ_nonempty (Qs 0 (x k 0)) ≠
        ∑ h, r h (x k h.castSucc) (a k h)).card : ℝ) ≤
        ∑ h : Fin H, ∑ s, ∑ b, (Q 0 h.castSucc s b - Qs h.castSucc s b)) := by
  -- the table stays optimistic
  have hopt : ∀ k h s b, Qs h s b ≤ Q k h s b := by
    intro k
    induction k with
    | zero => exact hQ0
    | succ k ih =>
      intro h s b
      induction h using Fin.lastCases with
      | last => rw [hQs_last, hlast]
      | cast h =>
        rw [hupd]
        split_ifs with hv
        · obtain ⟨rfl, rfl⟩ := hv
          rw [hQs, hx]
          exact add_le_add le_rfl (sup'_mono fun b => ih _ _ b)
        · exact ih _ _ _
  -- the largest entry at the last stage is `0`
  have hzero : ∀ (q : Fin (H + 1) → S → A → ℝ), (∀ s b, q (Fin.last H) s b = 0) → ∀ y,
      univ.sup' univ_nonempty (q (Fin.last H) y) = 0 := fun q hq y => by
    simp only [hq, sup'_const]
  set loss : ℕ → ℝ := fun k =>
    univ.sup' univ_nonempty (Qs 0 (x k 0)) - ∑ h, r h (x k h.castSucc) (a k h)
  -- the decrease of the visited entries in episode `k`
  set D : ℕ → Fin H → ℝ := fun k h =>
    Q k h.castSucc (x k h.castSucc) (a k h) - Q (k + 1) h.castSucc (x k h.castSucc) (a k h)
  -- the greedy value at the start is the sum of the decreases and of the rewards
  have hsum : ∀ k, univ.sup' univ_nonempty (Q k 0 (x k 0)) =
      ∑ h, (D k h + r h (x k h.castSucc) (a k h)) := fun k => by
    have e := sum_castSucc_sub_succ fun i => univ.sup' univ_nonempty (Q k i (x k i))
    rw [hzero _ (hlast k), sub_zero] at e
    rw [← e]
    refine sum_congr rfl fun h _ => ?_
    rw [sup'_eq_of_greedy (hgreedy k h)]
    simp only [D, hupd, and_self, ite_true]
    ring
  -- the sum of the decreases is the decrease of the overestimate
  set Φ : ℕ → ℝ := fun k => ∑ h : Fin H, ∑ s, ∑ b, (Q k h.castSucc s b - Qs h.castSucc s b)
  have hΦ : ∀ k, ∑ h, D k h = Φ k - Φ (k + 1) := fun k => by
    simp only [Φ, ← sum_sub_distrib]
    refine sum_congr rfl fun h _ => ?_
    have e : ∀ s b, Q k h.castSucc s b - Qs h.castSucc s b -
        (Q (k + 1) h.castSucc s b - Qs h.castSucc s b) =
        if s = x k h.castSucc then (if b = a k h then D k h else 0) else 0 := fun s b => by
      by_cases hs : s = x k h.castSucc
      · by_cases hb : b = a k h
        · subst hs hb
          simp only [D, ite_true]
          ring
        · rw [hupd]
          simp [hs, hb]
      · rw [hupd]
        simp [hs]
    rw [Fintype.sum_eq_single (x k h.castSucc) fun s hs => by simp [e, hs],
      Fintype.sum_eq_single (a k h) fun b hb => by simp [e, hb]]
    simp [e]
  have hΦ0 : ∀ k, 0 ≤ Φ k := fun k =>
    sum_nonneg fun h _ => sum_nonneg fun s _ => sum_nonneg fun b _ =>
      sub_nonneg.2 (hopt k _ s b)
  -- the collected reward is at most the optimal value
  have hloss0 : ∀ k, 0 ≤ loss k := fun k => by
    have e := sum_castSucc_sub_succ fun i => univ.sup' univ_nonempty (Qs i (x k i))
    rw [hzero _ hQs_last, sub_zero] at e
    simp only [loss, sub_nonneg, ← e]
    refine sum_le_sum fun h _ => ?_
    have := le_sup' (Qs h.castSucc (x k h.castSucc)) (mem_univ (a k h))
    rw [hQs, ← hx] at this
    linarith
  -- the loss is at most the decrease of the overestimate
  have hlossΦ : ∀ k, loss k ≤ Φ k - Φ (k + 1) := fun k => by
    have := sup'_mono fun b => hopt k 0 (x k 0) b
    have e := hsum k
    rw [sum_add_distrib, hΦ k] at e
    simp only [loss]
    linarith
  have htotal : ∀ K, ∑ k ∈ range K, loss k ≤ Φ 0 := fun K => by
    have := sum_le_sum fun k (_ : k ∈ range K) => hlossΦ k
    rw [sum_range_sub' Φ K] at this
    linarith [hΦ0 K]
  refine ⟨hopt, hloss0, fun k hk => ?_, htotal, fun hint K => ?_⟩
  · -- an episode that leaves the table unchanged is optimal
    have hD : ∀ h, D k h = 0 := fun h => by simp only [D, hk, sub_self]
    have e := hsum k
    simp only [hD, zero_add] at e
    have := sup'_mono fun b => hopt k 0 (x k 0) b
    have h0 := hloss0 k
    simp only [loss] at h0
    linarith
  · -- with integer rewards, every loss is an integer
    choose n hn using hint
    have hQint : ∀ i s b, ∃ m : ℤ, Qs i s b = m := by
      intro i
      induction i using Fin.reverseInduction with
      | last => exact fun s b => ⟨0, by rw [hQs_last, Int.cast_zero]⟩
      | cast h ih =>
        intro s b
        obtain ⟨b', -, hb'⟩ := exists_mem_eq_sup' univ_nonempty (Qs h.succ (f h s b))
        obtain ⟨m, hm⟩ := ih (f h s b) b'
        exact ⟨n h s b + m, by rw [hQs, hb', hm, hn]; push_cast; ring⟩
    have hlint : ∀ k, ∃ m : ℤ, loss k = m := fun k => by
      obtain ⟨b', -, hb'⟩ := exists_mem_eq_sup' univ_nonempty (Qs 0 (x k 0))
      obtain ⟨m, hm⟩ := hQint 0 (x k 0) b'
      refine ⟨m - ∑ h, n h (x k h.castSucc) (a k h), ?_⟩
      simp only [loss, hb', hm, hn]
      push_cast
      ring
    have hge : ∀ k, loss k ≠ 0 → 1 ≤ loss k := fun k hk => by
      obtain ⟨m, hm⟩ := hlint k
      have h0 := hloss0 k
      rw [hm] at hk h0 ⊢
      have : (0 : ℤ) ≤ m := by exact_mod_cast h0
      have : m ≠ 0 := fun h => hk (by rw [h, Int.cast_zero])
      exact_mod_cast (show (1 : ℤ) ≤ m by omega)
    set P : ℕ → Prop := fun k =>
      univ.sup' univ_nonempty (Qs 0 (x k 0)) ≠ ∑ h, r h (x k h.castSucc) (a k h)
    have hcount : (((range K).filter P).card : ℝ) ≤ Φ 0 := calc
      (((range K).filter P).card : ℝ) = ∑ k ∈ (range K).filter P, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ (range K).filter P, loss k :=
            sum_le_sum fun k hk => hge k (sub_ne_zero.2 (mem_filter.1 hk).2)
        _ ≤ ∑ k ∈ range K, loss k :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => hloss0 k
        _ ≤ Φ 0 := htotal K
    exact hcount

omit [Fintype S] [Fintype A] [Nonempty A] in
-- `∑_{h < H} (H - h) = H (H + 1) / 2`.
private theorem sum_range_sub_eq (H : ℕ) : ∑ i ∈ range H, ((H : ℝ) - i) = H * (H + 1) / 2 := by
  induction H with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have e : ∀ i ∈ range n, ((n + 1 : ℕ) : ℝ) - i = ((n : ℝ) - i) + 1 := fun i _ => by
      push_cast
      ring
    rw [sum_congr rfl e, sum_add_distrib, ih, sum_const, card_range]
    push_cast
    ring

/-- **Optimistic learning in a tabular episodic process with deterministic transitions.** Let $M$
be an episodic Markov decision process on a finite set of states $S$ and a finite nonempty set of
actions $A$ with horizon $H$, with rewards $r_h(s, a) \in [0, 1]$ and deterministic transitions:
the action $a$ in the state $s$ at stage $h$ leads to the state $f_h(s, a)$. Let $Q^*_h$ and
$V^*_h$ be its optimal action values and optimal values. A learner that knows neither $f$ nor $r$
starts from the table $Q^0_h(s, a) = H - h$, plays in each episode $k$ from any state $x_{k,0}$ an
action $a_{k,h}$ that maximizes $Q^k_h(x_{k,h}, \cdot)$, observes the reward and the next state
$x_{k,h+1} = f_h(x_{k,h}, a_{k,h})$, and after the episode sets
$Q^{k+1}_h(x_{k,h}, a_{k,h}) = r_h(x_{k,h}, a_{k,h}) + \max_b Q^k_{h+1}(x_{k,h+1}, b)$ for
$h < H$, keeping the other entries and $Q^k_H = 0$. Then $Q^k_h \ge Q^*_h$ for every $k$, and for
every number $K$ of episodes
$$\sum_{k<K} \Bigl(V^*_0(x_{k,0}) - \sum_{h<H} r_h(x_{k,h}, a_{k,h})\Bigr) \le
\frac{|S| |A| H (H + 1)}{2}.$$
If moreover every reward is $0$ or $1$, at most $|S| |A| H (H + 1) / 2$ episodes $k < K$ collect
less than $V^*_0(x_{k,0})$.

Source: derived here. Background: Section 4.2 of [Z. Wen and B. Van Roy, *Efficient Exploration
and Value Function Generalization in Deterministic Systems*, Advances in Neural Information
Processing Systems 26, 2013][wen2013efficient] (read), where optimistic constraint propagation
without prior knowledge of the values is suboptimal in at most $|S| |A| H$ episodes and has
regret at most $2 R |S| |A| H^2$ for rewards bounded by $R$ in absolute value. -/
theorem optimistic_deterministic_learning_episodicMDP [DecidableEq S] [DecidableEq A]
    (M : CountableEpisodicMDP S A H) (f : Fin H → S → A → S)
    (hf : ∀ h s b, M.trans h s b = PMF.pure (f h s b))
    (Q : ℕ → Fin (H + 1) → S → A → ℝ) (x : ℕ → Fin (H + 1) → S) (a : ℕ → Fin H → A)
    (hQ0 : ∀ h s b, Q 0 h s b = H - h) (hlast : ∀ k s b, Q k (Fin.last H) s b = 0)
    (hx : ∀ k h, x k h.succ = f h (x k h.castSucc) (a k h))
    (hgreedy : ∀ k h b,
      Q k h.castSucc (x k h.castSucc) b ≤ Q k h.castSucc (x k h.castSucc) (a k h))
    (hupd : ∀ k h s b, Q (k + 1) h.castSucc s b =
      if s = x k h.castSucc ∧ b = a k h then
        M.reward h s b + univ.sup' univ_nonempty (Q k h.succ (x k h.succ))
      else Q k h.castSucc s b) :
    (∀ k h s b, M.optimalActionValue h s b ≤ Q k h.castSucc s b) ∧
    (∀ K, ∑ k ∈ range K,
      (M.optimalValue 0 (x k 0) - ∑ h, M.reward h (x k h.castSucc) (a k h)) ≤
        Fintype.card S * Fintype.card A * H * (H + 1) / 2) ∧
    ((∀ h s b, M.reward h s b = 0 ∨ M.reward h s b = 1) → ∀ K,
      (((range K).filter fun k => M.optimalValue 0 (x k 0) ≠
        ∑ h, M.reward h (x k h.castSucc) (a k h)).card : ℝ) ≤
        Fintype.card S * Fintype.card A * H * (H + 1) / 2) := by
  -- with deterministic transitions, the expectation of the next stage is its value at `f`
  have hpure : ∀ h s b (V : S → ℝ), ∑ y, (M.trans h s b y).toReal * V y = V (f h s b) :=
    fun h s b V => by
      rw [hf, sum_eq_single (f h s b) (fun y _ hy => by simp [PMF.pure_apply_of_ne _ _ hy])
        (fun h' => absurd (mem_univ _) h')]
      simp
  -- the optimal action values, with `0` at the last stage
  set Qs : Fin (H + 1) → S → A → ℝ := fun i s b =>
    Fin.lastCases (motive := fun _ => ℝ) 0 (fun h => M.optimalActionValue h s b) i
  have hQs_last : ∀ s b, Qs (Fin.last H) s b = 0 := fun s b => by simp [Qs]
  have hQs_cs : ∀ h s b, Qs h.castSucc s b = M.optimalActionValue h s b := fun h s b => by
    simp [Qs]
  have hV : ∀ i y, M.optimalValue i y = univ.sup' univ_nonempty (Qs i y) := by
    intro i y
    induction i using Fin.lastCases with
    | last => simp [CountableEpisodicMDP.optimalValue_last, hQs_last]
    | cast h =>
      rw [CountableEpisodicMDP.optimalValue_castSucc, sup'_univ_eq_ciSup]
      simp [hQs_cs]
  have hQs : ∀ h s b,
      Qs h.castSucc s b = M.reward h s b + univ.sup' univ_nonempty (Qs h.succ (f h s b)) :=
    fun h s b => by rw [hQs_cs, CountableEpisodicMDP.optimalActionValue_eq, hpure, hV]
  -- `0 ≤ Q⋆_h ≤ H - h`
  have hact : ∀ (π : Fin H → S → A) (h : Fin H) (s : S) (b : A),
      M.actionValue π h s b ∈ Set.Icc (0 : ℝ) (H - (h : ℕ)) := fun π h s b => by
    rw [CountableEpisodicMDP.actionValue_eq, hpure]
    have hr := M.reward_mem_Icc h s b
    have hv := CountableEpisodicMDP.value_mem_Icc π h.succ (f h s b) (M := M)
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, Set.mem_Icc] at hr hv ⊢
    constructor <;> linarith
  have hQs_le : ∀ (h : Fin H) (s : S) (b : A), M.optimalActionValue h s b ≤ H - (h : ℕ) :=
    fun h s b =>
    ciSup_le fun π => (hact π h s b).2
  have hQs_nonneg : ∀ h s b, 0 ≤ M.optimalActionValue h s b := fun h s b =>
    (hact (fun _ _ => b) h s b).1.trans
      (le_ciSup (f := fun π => M.actionValue π h s b) (Finite.bddAbove_range _) _)
  have hQ0' : ∀ h s b, Qs h s b ≤ Q 0 h s b := by
    intro h s b
    rw [hQ0]
    induction h using Fin.lastCases with
    | last => simp [hQs_last]
    | cast h => rw [hQs_cs, Fin.val_castSucc]; exact hQs_le h s b
  obtain ⟨hopt, -, -, htot, hcnt⟩ :=
    optimistic_deterministic_learning_regret f M.reward Qs hQs_last hQs Q x a hQ0' hlast hx
      hgreedy hupd
  -- the initial overestimate is at most `|S| |A| H (H + 1) / 2`
  have hΦ : ∑ h : Fin H, ∑ s, ∑ b, (Q 0 h.castSucc s b - Qs h.castSucc s b) ≤
      Fintype.card S * Fintype.card A * H * (H + 1) / 2 := by
    calc ∑ h : Fin H, ∑ s, ∑ b, (Q 0 h.castSucc s b - Qs h.castSucc s b)
        ≤ ∑ h : Fin H, ∑ _s : S, ∑ _b : A, ((H : ℝ) - h) := by
          refine sum_le_sum fun h _ => sum_le_sum fun s _ => sum_le_sum fun b _ => ?_
          rw [hQ0, hQs_cs, Fin.val_castSucc]
          linarith [hQs_nonneg h s b]
      _ = Fintype.card S * Fintype.card A * ∑ i ∈ range H, ((H : ℝ) - i) := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          rw [← Fin.sum_univ_eq_sum_range (fun i => (H : ℝ) - i) H, mul_sum]
          exact sum_congr rfl fun i _ => by ring
      _ = Fintype.card S * Fintype.card A * H * (H + 1) / 2 := by
          rw [sum_range_sub_eq]
          ring
  refine ⟨fun k h s b => hQs_cs h s b ▸ hopt k h.castSucc s b, fun K => ?_, fun h01 K => ?_⟩
  · simp only [hV]
    exact (htot K).trans hΦ
  · simp only [hV]
    refine (hcnt (fun h s b => ?_) K).trans hΦ
    rcases h01 h s b with h0 | h1
    · exact ⟨0, by rw [h0, Int.cast_zero]⟩
    · exact ⟨1, by rw [h1, Int.cast_one]⟩

end Cslib.Algorithms.Lean.MarkovDecision
