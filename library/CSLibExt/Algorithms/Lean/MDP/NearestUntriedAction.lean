/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Register.EffectiveSynthesisExplore
import Cslib.Foundations.Relation.RelatesInSteps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Going to the nearest state with an untried action

An agent does not know a deterministic world. It always walks, along transitions that it has seen,
to the nearest state that still has an action never tried there, and tries it. How long until
everything has been tried?

The world has $n$ states, $m$ actions and a transition function $f$. The tried pairs $(s, a)$ are
the known transitions. A phase walks along known transitions to the nearest state with an untried
action and tries one; it costs the length of the walk plus one step.

* `IsNearestPhase`, `IsNearestUntriedRun`: a phase, and a run of phases from a start state.
* `untried_within_reach`: every state reachable by known transitions is reachable in at most $n - 1$
  of them; if none of these states has an untried action they are closed under every action; so when
  every state can be reached from every state and some pair is untried, a state with an untried
  action can be reached in at most $n - 1$ known steps.
* `nearest_untried_run`: in every run, each phase walks at most $n - 1$ steps, the first one none,
  and tries a new pair; so a run of $nm \ge 1$ phases tries every pair in at most
  $nm + (nm - 1)(n - 1) \le n^2 m$ steps.
* `exists_nearest_untried_run`: when every state can be reached from every state and there is at
  least one action, a run of $nm$ phases exists from every state.
* `chain_lower_bound`: on a chain where one action moves one step to the right and the other goes
  back to the first state, every way of trying the second action at all $n$ states takes at least
  $n(n + 1)/2$ steps from the first state.

**Reading.** In a deterministic world with at least one action where every state can be reached from
every state, this strategy tries every pair of a state and an action within $n^2 m$ steps. On the
chain with $m = 2$ actions every strategy that starts at the first state needs at least $n(n + 1)/2$
steps. When some state cannot be reached from some other, a run can stop before every pair is tried.
Nothing is claimed on rewards, stochastic transitions or function approximation.

## References

* M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in Polynomial Time*, Machine Learning
  49 (2002), 209–232 (not read; unverified), on exploration in polynomial time.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.NearestUntriedAction

open Finset Cslib.Automata.Register.EffectiveSynthesis

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- **States reached in one known step.** Let $S$ be a set of states, $A$ a finite set of actions,
$f : S \to A \to S$ a transition function and $K$ a finite set of tried pairs $(s, a)$. The states
reached from $u$ in one known step are the states $f(u, a)$ with $(u, a) \in K$.

Source: introduced here. -/
def knownNext (f : S → A → S) (K : Finset (S × A)) (u : S) : Finset S :=
  (univ.filter fun a => (u, a) ∈ K).image (f u)

/-- **Phase of the nearest untried action.** Let $S$ be a finite set of states, $A$ a finite set of
actions, $f : S \to A \to S$ a transition function and $K$ a set of pairs $(s, a)$, the tried pairs.
A known step goes from $u$ to $f(u, a)$ for a pair $(u, a) \in K$, and $R_d(s)$ is the set of states
reached from $s$ in at most $d$ known steps. A phase from the state $s$ tries the pair $(t, a)$
after a walk of $d$ known steps when

1. $(t, a) \notin K$;
2. $t \in R_d(s)$;
3. for every $d' < d$, every state of $R_{d'}(s)$ has all its actions in $K$.

So $d$ is the least number of known steps to a state with an untried action.

Source: introduced here. -/
def IsNearestPhase (f : S → A → S) (K : Finset (S × A)) (s t : S) (a : A) (d : ℕ) : Prop :=
  (t, a) ∉ K ∧ t ∈ explore (knownNext f K) {s} d ∧
    ∀ d' < d, ∀ t' a', (t', a') ∈ K ∨ t' ∉ explore (knownNext f K) {s} d'

/-- **Run of the nearest untried action.** Let $S$ be a finite set of states, $A$ a finite set of
actions, $f : S \to A \to S$ a transition function, $s_0$ a state and $N$ a natural number. A run of
$N$ phases from $s_0$ consists of positions $p_k$, sets $K_k$ of tried pairs, tried pairs
$q_k = (t_k, a_k)$ and walk lengths $d_k$ such that $p_0 = s_0$, $K_0 = \emptyset$ and, for every
$k < N$,

1. the passage from $p_k$ with the tried pairs $K_k$ is a phase that tries $q_k$ after a walk of
   $d_k$ known steps;
2. $p_{k+1} = f(t_k, a_k)$;
3. $K_{k+1} = K_k \cup \{q_k\}$.

The phase $k$ costs $d_k + 1$ steps.

Source: introduced here. -/
def IsNearestUntriedRun (f : S → A → S) (s₀ : S) (N : ℕ) (pos : ℕ → S)
    (known : ℕ → Finset (S × A)) (target : ℕ → S × A) (len : ℕ → ℕ) : Prop :=
  pos 0 = s₀ ∧ known 0 = ∅ ∧ ∀ k < N,
    IsNearestPhase f (known k) (pos k) (target k).1 (target k).2 (len k) ∧
    pos (k + 1) = f (target k).1 (target k).2 ∧ known (k + 1) = insert (target k) (known k)

/-! ### An untried action within reach -/

omit [Fintype S] in
-- A state reached in `d` steps is reached in `d` rounds.
private lemma mem_explore_of_relatesInSteps (succ : S → Finset S) {s t : S} {d : ℕ}
    (h : Relation.RelatesInSteps (fun u v => v ∈ succ u) s t d) : t ∈ explore succ {s} d := by
  induction h with
  | refl => exact Finset.mem_singleton_self _
  | tail u v d _ hv ih =>
    rw [explore_succ]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, ih, hv⟩)

-- Every state reached in some number of rounds is reached in `|S| - 1` rounds.
private lemma mem_explore_card (succ : S → Finset S) (s : S) {d : ℕ} {t : S}
    (h : t ∈ explore succ {s} d) : t ∈ explore succ {s} (Fintype.card S - 1) := by
  obtain ⟨u, hu, hr⟩ := reach_of_mem_explore succ {s} h
  rw [Finset.mem_singleton] at hu
  subst hu
  obtain ⟨k, hk, hlt⟩ := hr.relatesInSteps_lt_encard
  have hk' : k < Fintype.card S := by
    have h1 := hlt.trans_le (Set.encard_le_encard (Set.subset_univ _))
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card] at h1
    exact_mod_cast h1
  exact explore_mono succ {u} (by omega) (mem_explore_of_relatesInSteps succ hk)

/-- **Every state reachable by known transitions is reachable in at most $n - 1$ of them; if no
state so reachable has an untried action, these states are closed under every action; and if every
state can be reached from every state and some pair is untried, some state with an untried action is
reachable in at most $n - 1$ known steps.** Let $S$ be a finite set of $n$ states, $A$ a finite set
of $m$ actions and $f : S \to A \to S$ a deterministic transition function. For a set $K$ of tried
pairs $(s, a)$, a known step goes from $u$ to $f(u, a)$ for a pair $(u, a) \in K$, and $R_d(s)$ is
the set of states reached from $s$ in at most $d$ known steps. Then for every set $K$ and every
state $s$:

1. $R_d(s) \subseteq R_{n-1}(s)$ for every $d$;
2. if every state of $R_{n-1}(s)$ has all its actions in $K$, then $f(t, a) \in R_{n-1}(s)$ for
   every $t \in R_{n-1}(s)$ and every action $a$;
3. if every state can be reached from every state by steps $u \mapsto f(u, a)$, and some pair is not
   in $K$, then some $t \in R_{n-1}(s)$ and some action $a$ have $(t, a) \notin K$.

Source: derived here. Exploration in polynomial time, by moving to the states whose actions are not
yet known, is the subject of M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in
Polynomial Time*, Machine Learning 49 (2002), 209–232 (not read; unverified). -/
theorem untried_within_reach (f : S → A → S) (K : Finset (S × A)) (s : S) :
    (∀ d t, t ∈ explore (knownNext f K) {s} d →
      t ∈ explore (knownNext f K) {s} (Fintype.card S - 1)) ∧
    ((∀ t ∈ explore (knownNext f K) {s} (Fintype.card S - 1), ∀ a, (t, a) ∈ K) →
      ∀ t ∈ explore (knownNext f K) {s} (Fintype.card S - 1), ∀ a,
        f t a ∈ explore (knownNext f K) {s} (Fintype.card S - 1)) ∧
    ((∀ s t, Relation.ReflTransGen (fun u v => ∃ a, f u a = v) s t) → (∃ p, p ∉ K) →
      ∃ t a, (t, a) ∉ K ∧ t ∈ explore (knownNext f K) {s} (Fintype.card S - 1)) := by
  set R := explore (knownNext f K) {s} (Fintype.card S - 1) with hR
  have h1 : ∀ d t, t ∈ explore (knownNext f K) {s} d → t ∈ R :=
    fun d t h => mem_explore_card _ s h
  have h2 : (∀ t ∈ R, ∀ a, (t, a) ∈ K) → ∀ t ∈ R, ∀ a, f t a ∈ R := by
    intro hall t ht a
    refine h1 (Fintype.card S - 1 + 1) _ ?_
    rw [explore_succ]
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, ht, ?_⟩)
    simp only [knownNext, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a, hall t ht a, rfl⟩
  refine ⟨h1, h2, fun hconn hK => ?_⟩
  by_contra hno
  push Not at hno
  have hall : ∀ t ∈ R, ∀ a, (t, a) ∈ K := fun t ht a => by
    by_contra h
    exact hno t a h ht
  have hclosed := h2 hall
  -- every state is reached from `s`, hence lies in `R`
  have hmem : ∀ t, t ∈ R := by
    intro t
    induction hconn s t with
    | refl => exact h1 0 s (by simp [explore])
    | tail _ hstep ih =>
      obtain ⟨a, rfl⟩ := hstep
      exact hclosed _ ih a
  obtain ⟨⟨t, a⟩, hp⟩ := hK
  exact hp (hall t (hmem t) a)

/-! ### The cost and the coverage of a run -/

/-- **In every run of $N$ phases of the nearest untried action, each phase tries a new pair and
walks at most $n - 1$ steps, the first one none, so $N \ge 1$ phases cost at most
$N + (N - 1)(n - 1)$ steps; with $N = nm$ every pair is tried, in at most $n^2 m$ steps.** Let $S$
be a finite set of $n$ states, $A$ a finite set of $m$ actions and $f : S \to A \to S$ a
deterministic transition function. For a set $K$ of tried pairs $(s, a)$, a known step goes from $u$
to $f(u, a)$ for a pair $(u, a) \in K$, and $R_d(s)$ is the set of states reached from $s$ in at
most $d$ known steps. A phase from the state $s$ with the tried pairs $K$ tries a pair
$(t, a) \notin K$ with $t \in R_d(s)$, where $d$ is the least number such that some state of
$R_d(s)$ has an untried action; it walks $d$ known steps to $t$, tries $a$, and costs $d + 1$ steps.
A run from $s_0$ starts with no tried pair and chains such phases: after the phase from $s$ that
tries $(t, a)$, the agent is at $f(t, a)$ and $(t, a)$ is tried. Let $d_k$ be the length of the walk
of the phase $k$ and $K_k$ the tried pairs before it, in a run of $N$ phases. Then:

1. $K_k$ has $k$ elements for every $k \le N$;
2. $d_k \le n - 1$ for every $k < N$;
3. if $N \ge 1$, then $d_0 = 0$;
4. if $N \ge 1$, then $\sum_{k < N} (d_k + 1) \le N + (N - 1)(n - 1)$;
5. if $N = nm$, then every pair is in $K_N$, and $N + (N - 1)(n - 1) \le n^2 m$.

Source: derived here. Exploration in polynomial time, by moving to the states whose actions are not
yet known, is the subject of M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in
Polynomial Time*, Machine Learning 49 (2002), 209–232 (not read; unverified). -/
theorem nearest_untried_run (f : S → A → S) {s₀ : S} {N : ℕ} {pos : ℕ → S}
    {known : ℕ → Finset (S × A)} {target : ℕ → S × A} {len : ℕ → ℕ}
    (h : IsNearestUntriedRun f s₀ N pos known target len) :
    (∀ k ≤ N, (known k).card = k) ∧
    (∀ k < N, len k ≤ Fintype.card S - 1) ∧
    (0 < N → len 0 = 0) ∧
    ∑ k ∈ range N, (len k + 1) ≤ N + (N - 1) * (Fintype.card S - 1) ∧
    (N = Fintype.card S * Fintype.card A →
      known N = univ ∧
        N + (N - 1) * (Fintype.card S - 1) ≤ Fintype.card S ^ 2 * Fintype.card A) := by
  obtain ⟨hpos0, hknown0, hstep⟩ := h
  -- each phase tries a new pair
  have hcard : ∀ k ≤ N, (known k).card = k := by
    intro k hk
    induction k with
    | zero => simp [hknown0]
    | succ k ih =>
      obtain ⟨⟨hnew, -, -⟩, -, hins⟩ := hstep k (by omega)
      rw [hins, Finset.card_insert_of_notMem (by simpa using hnew), ih (by omega)]
  -- each walk has at most `|S| - 1` steps
  have hlen : ∀ k < N, len k ≤ Fintype.card S - 1 := by
    intro k hk
    obtain ⟨⟨hnew, hreach, hmin⟩, -, -⟩ := hstep k hk
    by_contra hlt
    push Not at hlt
    rcases hmin _ hlt _ _ with h' | h'
    · exact hnew h'
    · exact h' ((untried_within_reach f _ _).1 _ _ hreach)
  -- the first walk is empty
  have hlen0 : 0 < N → len 0 = 0 := by
    intro hN
    obtain ⟨⟨-, -, hmin⟩, -, -⟩ := hstep 0 hN
    by_contra hne
    rcases hmin 0 (Nat.pos_of_ne_zero hne) s₀ (target 0).2 with h' | h'
    · simp [hknown0] at h'
    · exact h' (by simp [explore, hpos0])
  have hsum : ∑ k ∈ range N, (len k + 1) ≤ N + (N - 1) * (Fintype.card S - 1) := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, add_comm]
    refine Nat.add_le_add_left ?_ N
    rcases Nat.eq_zero_or_pos N with hN | hN
    · simp [hN]
    · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_lt hN
      rw [zero_add, sum_range_succ', hlen0 hN, add_zero, Nat.add_sub_cancel]
      calc ∑ k ∈ range M, len (k + 1) ≤ ∑ _k ∈ range M, (Fintype.card S - 1) :=
            sum_le_sum fun k hk => hlen _ (by simp at hk; omega)
        _ = M * (Fintype.card S - 1) := by rw [sum_const, card_range, smul_eq_mul]
  refine ⟨hcard, hlen, hlen0, hsum, fun hN => ⟨?_, ?_⟩⟩
  · apply Finset.eq_univ_of_card
    rw [hcard N le_rfl, hN, Fintype.card_prod]
  · rcases Nat.eq_zero_or_pos (Fintype.card S) with h0 | h0
    · simp [hN, h0]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt h0
      rw [zero_add] at hn
      have e : Fintype.card S - 1 = n := by omega
      rw [e]
      calc N + (N - 1) * n ≤ N + N * n := Nat.add_le_add_left (Nat.mul_le_mul_right n
            (Nat.sub_le N 1)) N
        _ = Fintype.card S ^ 2 * Fintype.card A := by rw [hN, hn]; ring

/-! ### Such runs exist -/

-- A phase exists as long as some pair is untried, when the world is strongly connected.
private lemma exists_phase (f : S → A → S)
    (hconn : ∀ s t, Relation.ReflTransGen (fun u v => ∃ a, f u a = v) s t)
    (K : Finset (S × A)) (hK : ∃ p, p ∉ K) (s : S) :
    ∃ q : (S × A) × ℕ, IsNearestPhase f K s q.1.1 q.1.2 q.2 ∧ q.2 ≤ Fintype.card S - 1 := by
  classical
  have hex : ∃ d, ∃ t a, (t, a) ∉ K ∧ t ∈ explore (knownNext f K) {s} d := by
    obtain ⟨t, a, h1, h2⟩ := (untried_within_reach f K s).2.2 hconn hK
    exact ⟨_, t, a, h1, h2⟩
  obtain ⟨t, a, h1, h2⟩ := Nat.find_spec hex
  refine ⟨((t, a), Nat.find hex), ⟨h1, h2, fun d' hd' t' a' => ?_⟩, ?_⟩
  swap
  · obtain ⟨t₁, a₁, h₁, h₂⟩ := (untried_within_reach f K s).2.2 hconn hK
    exact Nat.find_min' hex ⟨t₁, a₁, h₁, h₂⟩
  have := Nat.find_min hex hd'
  push Not at this
  by_cases h : (t', a') ∈ K
  · exact Or.inl h
  · exact Or.inr (this t' a' h)

/-- **If every state can be reached from every state and there is at least one action, a run of $nm$
phases of the nearest untried action exists from every state.** Let $S$ be a finite set of $n$
states, $A$ a finite set of $m$ actions and $f : S \to A \to S$ a deterministic transition function.
For a set $K$ of tried pairs $(s, a)$, a known step goes from $u$ to $f(u, a)$ for a pair
$(u, a) \in K$, and $R_d(s)$ is the set of states reached from $s$ in at most $d$ known steps. A
phase from the state $s$ with the tried pairs $K$ tries a pair $(t, a) \notin K$ with
$t \in R_d(s)$, where $d$ is the least number such that some state of $R_d(s)$ has an untried
action; it walks $d$ known steps to $t$, tries $a$, and costs $d + 1$ steps. A run from $s_0$ starts
with no tried pair and chains such phases: after the phase from $s$ that tries $(t, a)$, the agent
is at $f(t, a)$ and $(t, a)$ is tried. Assume that $A$ is nonempty and that every state can be
reached from every state by steps $u \mapsto f(u, a)$. Then for every state $s_0$ there is a run of
$nm$ phases from $s_0$.

Source: derived here. Exploration in polynomial time, by moving to the states whose actions are not
yet known, is the subject of M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in
Polynomial Time*, Machine Learning 49 (2002), 209–232 (not read; unverified). -/
theorem exists_nearest_untried_run [Nonempty A] (f : S → A → S)
    (hconn : ∀ s t, Relation.ReflTransGen (fun u v => ∃ a, f u a = v) s t) (s₀ : S) :
    ∃ pos known target len,
      IsNearestUntriedRun f s₀ (Fintype.card S * Fintype.card A) pos known target len := by
  classical
  have : Nonempty S := ⟨s₀⟩
  -- the chosen phase from a state and a set of tried pairs
  let P : S × Finset (S × A) → (S × A) × ℕ → Prop := fun x q =>
    IsNearestPhase f x.2 x.1 q.1.1 q.1.2 q.2
  let choice : S × Finset (S × A) → (S × A) × ℕ := fun x => Classical.epsilon (P x)
  let go : ℕ → S × Finset (S × A) := fun k => Nat.rec (s₀, ∅)
    (fun _ x => (f (choice x).1.1 (choice x).1.2, insert (choice x).1 x.2)) k
  have hgo : ∀ k, go (k + 1) = (f (choice (go k)).1.1 (choice (go k)).1.2,
      insert (choice (go k)).1 (go k).2) := fun k => rfl
  set N := Fintype.card S * Fintype.card A with hN
  have hcard : ∀ k ≤ N, ((go k).2).card = k ∧ ∀ j < k, P (go j) (choice (go j)) := by
    intro k hk
    induction k with
    | zero => exact ⟨by simp [go], fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ k ih =>
      obtain ⟨hc, hP⟩ := ih (by omega)
      have hK : ∃ p, p ∉ (go k).2 := by
        by_contra hall
        push Not at hall
        have : (go k).2 = univ := Finset.eq_univ_of_forall hall
        rw [this, card_univ, Fintype.card_prod] at hc
        omega
      have hspec : P (go k) (choice (go k)) :=
        Classical.epsilon_spec (p := P (go k))
          (let ⟨q, hq, _⟩ := exists_phase f hconn _ hK (go k).1; ⟨q, hq⟩)
      refine ⟨?_, fun j hj => ?_⟩
      · rw [hgo, Finset.card_insert_of_notMem (by simpa using hspec.1), hc]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hP j hj
        · exact hspec
  refine ⟨fun k => (go k).1, fun k => (go k).2, fun k => (choice (go k)).1,
    fun k => (choice (go k)).2, rfl, rfl, fun k hk => ⟨?_, ?_, ?_⟩⟩
  · exact (hcard (k + 1) hk).2 k (Nat.lt_succ_self k)
  · simp only [hgo]
  · simp only [hgo]

/-! ### On a chain, quadratically many steps are needed from the first state -/

/-- **Chain with a reset action.** For $n \ge 1$ states $0, \dots, n - 1$ and the actions $0$ and
$1$, the action $0$ goes from $i$ to $i + 1$ for $i < n - 1$ and from $n - 1$ to itself, and the
action $1$ goes to the state $0$.

Source: introduced here. -/
def chain (n : ℕ) [NeZero n] (i : Fin n) (b : Fin 2) : Fin n :=
  if b = 1 then 0 else if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else i

-- The chain is strongly connected.
private theorem chain_connected (n : ℕ) [NeZero n] (s t : Fin n) :
    Relation.ReflTransGen (fun u v => ∃ a, chain n u a = v) s t := by
  have h0 : Relation.ReflTransGen (fun u v => ∃ a, chain n u a = v) s 0 :=
    Relation.ReflTransGen.single ⟨1, by simp [chain]⟩
  have hup : ∀ j (hj : j < n),
      Relation.ReflTransGen (fun u v => ∃ a, chain n u a = v) 0 ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ j ih =>
      intro hj
      refine (ih (by omega)).tail ⟨0, ?_⟩
      simp [chain, hj]
  exact h0.trans (hup t.val t.isLt)

/-- **On a chain of $n$ states where the action $0$ moves one step to the right and the action $1$
goes back to the first state, every sequence of actions from the first state that tries the action
$1$ at every state takes at least $n(n + 1)/2$ steps.** Let $n \ge 1$, take the states
$0, \dots, n - 1$ and the actions $0$ and $1$; the action $0$ goes from $i$ to $i + 1$, and from
$n - 1$ to itself; the action $1$ goes to $0$. Let $b_0, b_1, \dots$ be actions and $x_0 = 0$,
$x_{t+1}$ the state reached from $x_t$ with the action $b_t$, and let $I_T$ be the set of states
$x_t$ with $t < T$ and $b_t = 1$. Then:

1. $\sum_{i \in I_T} (i + 1) + x_T \le T$ for every $T$;
2. if $I_T$ contains every state, then $T \ge n(n + 1)/2$.

Source: derived here. Exploration in polynomial time, by moving to the states whose actions are not
yet known, is the subject of M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in
Polynomial Time*, Machine Learning 49 (2002), 209–232 (not read; unverified). -/
theorem chain_lower_bound (n : ℕ) [NeZero n] (x : ℕ → Fin n) (b : ℕ → Fin 2) (hx0 : x 0 = 0)
    (hx : ∀ t, x (t + 1) = chain n (x t) (b t)) :
    (∀ T, ∑ j ∈ ((range T).filter fun t => b t = 1).image x, (j.val + 1) + (x T).val ≤ T) ∧
    ∀ T, (∀ j, ∃ t < T, x t = j ∧ b t = 1) → n * (n + 1) / 2 ≤ T := by
  have hinv : ∀ T, ∑ j ∈ ((range T).filter fun t => b t = 1).image x, (j.val + 1) +
      (x T).val ≤ T := by
    intro T
    induction T with
    | zero => simp [hx0]
    | succ T ih =>
      rw [range_add_one, filter_insert]
      by_cases hb : b T = 1
      · have hxT : x (T + 1) = 0 := by rw [hx]; simp [chain, hb]
        simp only [hb, ↓reduceIte]
        rw [image_insert, hxT]
        by_cases hm : x T ∈ ((range T).filter fun t => b t = 1).image x
        · rw [insert_eq_of_mem hm]
          simp only [Fin.val_zero, add_zero]
          omega
        · rw [sum_insert hm]
          simp only [Fin.val_zero, add_zero]
          omega
      · simp only [hb, ↓reduceIte]
        have hstep : (x (T + 1)).val ≤ (x T).val + 1 := by
          rw [hx]
          simp only [chain, hb, ↓reduceIte]
          split_ifs <;> simp
        omega
  refine ⟨hinv, fun T hT => ?_⟩
  have huniv : ((range T).filter fun t => b t = 1).image x = univ := by
    refine Finset.eq_univ_of_forall fun i => ?_
    obtain ⟨t, ht, hxt, hbt⟩ := hT i
    exact mem_image.2 ⟨t, mem_filter.2 ⟨mem_range.2 ht, hbt⟩, hxt⟩
  have h := hinv T
  rw [huniv] at h
  have hgauss : ∑ i : Fin n, (i.val + 1) = n * (n + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) n]
    have e : ∑ i ∈ range n, (i + 1) = ∑ i ∈ range (n + 1), i := by
      rw [sum_range_succ']
      simp
    rw [e, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  omega

end Cslib.Algorithms.Lean.MarkovDecision.NearestUntriedAction
