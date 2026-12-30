/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary

/-!
# A first choice that cannot be undone

A learner must try things to find out which is good. Suppose that the first choice cannot be undone:
one of $K$ doors leads to a good room, the others to a bad one, and nothing before the choice tells
which. How much must every learner lose? What helps: a safe door, a way back? Here $K$ processes
with the rooms start, good and bad differ only in which door leads from the start to the good room,
and the good and the bad room keep the learner for ever. A learner is a history-dependent random
policy that acts in all $K$ processes without knowing which one it is in; before its first choice
its history is the start in every process, so the law $q$ of its first door is the same in all of
them. Its loss, an expected loss, is the best total $n$ over the stages $0, \dots, n$, reached by a
learner that knows the right door, minus its expected total.

* `Room`: the rooms start, good and bad.
* `doorNext`, `doorMDP`: the process in which door $k$ is right.
* `backNext`, `backMDP`: the process with a way back: door $k$ leads to the good room, a wrong door
  leads $B$ steps away from the start, and from each place $i \ge 1$ steps away every action brings
  the learner one step closer to the start.
* `stochastic_doorMDP_backMDP`: the transition probabilities of both processes sum to one.
* `doorTotal`: the expected total reward of a learner over the stages $0, \dots, n$ when door $k$ is
  right.
* `doorTotal_eq`: this total is $n q_k$, with $q_k$ the probability that the first door is $k$.
* `uniformPolicy`: the learner that chooses every door with probability $1/K$ after every history.
* `door_loss`: the mean of the losses over the $K$ processes is $(1 - 1/K) n$ for every learner, so
  for every learner some process costs it at least this much, and the uniform learner loses exactly
  this much in every process.
* `max_loss`: when a wrong first choice costs $D_k > 0$ in environment $k$, every law $q$ of the
  first choice loses at least $v = (K - 1)/\sum_k 1/D_k$ in some environment, all losses are at most
  $v$ exactly for $q_k = 1 - v/D_k$, this is a probability law when $v \le D_k$ for every $k$, and
  no probability law reaches $v$ when $v > D_k$ for some $k$.
* `safe_door`: with one more choice of cost $S$ in every environment, every law loses at least
  $\min(S, v)$ in some environment, and this is reached when $v \le D_k$ for every $k$.
* `tryInOrder`: the learner that at time $t$ takes door $\lfloor t/(B + 1) \rfloor$, capped at
  $K - 1$: a policy that depends on the time only.
* `backTotal`: its expected total reward over the stages $0, \dots, n$ when door $k$ is right.
* `way_back_loss`: with a way back of $B$ steps it loses $\min(n, k(B + 1)) \le (K - 1)(B + 1)$ when
  door $k$ is right, whatever $n$, and the mean of these losses over the $K$ processes is
  $(K - 1)(B + 1)/2$ when $n \ge (K - 1)(B + 1)$.

**Reading.** When the first choice is final and a learner sees nothing before it, its first choice
has the same law in all environments. With $K \ge 2$ doors and reward $1$ per stage in the good
room, the largest of its expected losses over the $K$ environments is then at least $(1 - 1/K) n$
over the stages $0, \dots, n$: it grows linearly in $n$, whatever the learner. When a wrong first
choice costs $D_k > 0$ in environment $k$ and $v = (K - 1)/\sum_k 1/D_k \le D_k$ for every $k$, the
least largest expected loss over the laws of the first choice is $v$; for $K = 2$ this is
$D_1 D_2/(D_1 + D_2)$. Under the same condition a safe choice of cost $S \ge 0$ makes the least
largest expected loss $\min(S, v)$, so it helps exactly when $S < v$. When a wrong door leads back
to the start in $B + 1$ steps, a learner that tries the doors in turn finds itself at the start
again after a wrong door, and its loss is at most $(K - 1)(B + 1)$ for every $n$: bounded instead of
linear.

**Not claimed:** long processes in which some errors can be repaired and others not, learning from
what others did, or how a learner could know which actions are final.

## References

* S. Arora and B. Barak, *Computational Complexity*, web draft of 2007-01-08, Section 11.6 (not
  read; unverified).
* Haolin Liu, open preprint arXiv:2012.01269v1, 2 December 2020, §4, Theorem 1, p. 3, part (2) of
  the value and strategy statements (strict same-sign case) (not read; unverified).
* A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, working draft of June 27, 2026, Sections 1.1 and 1.1.1 (pp. 3–4) (not read;
  unverified), for the history-dependent policies.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset

/-! ### Laws of histories in a process with deterministic moves -/

section Deterministic

variable {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] {available : S → Set A}

-- The mean of a function of the state after `t` transitions.
private noncomputable def stateMean (M : MDP S A ℝ) (hM : M.Stochastic)
    (π : HistoryPolicy available) (s₀ : S) (t : ℕ) (g : S → ℝ) : ℝ :=
  ∑ x : History S A t, (HistoryPolicy.law M hM π s₀ t x).toReal * g (History.last t x)

-- At time zero the history is the initial state.
private theorem sum_law_zero (M : MDP S A ℝ) (hM : M.Stochastic) (π : HistoryPolicy available)
    (s₀ : S) (G : S → ℝ) :
    ∑ x : History S A 0, (HistoryPolicy.law M hM π s₀ 0 x).toReal * G x = G s₀ := by
  change ∑ x : S, (HistoryPolicy.law M hM π s₀ 0 x).toReal * G x = G s₀
  have hw : ∀ x : S, (HistoryPolicy.law M hM π s₀ 0 x).toReal = if x = s₀ then 1 else 0 := by
    intro x
    rw [HistoryPolicy.law_toReal_apply]
    by_cases hx : x = s₀ <;>
      simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, hx]
  simp only [hw, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

-- At time zero the state is the initial state.
private theorem stateMean_zero (M : MDP S A ℝ) (hM : M.Stochastic) (π : HistoryPolicy available)
    (s₀ : S) (g : S → ℝ) : stateMean M hM π s₀ 0 g = g s₀ := by
  exact sum_law_zero M hM π s₀ g

-- One more step of a process whose moves are given by a function `f`.
private theorem stateMean_succ (M : MDP S A ℝ) (hM : M.Stochastic) (π : HistoryPolicy available)
    (s₀ : S) (f : S → A → S) (hf : ∀ s a s', M.prob s a s' = if s' = f s a then 1 else 0)
    (t : ℕ) (g : S → ℝ) :
    stateMean M hM π s₀ (t + 1) g = ∑ x : History S A t,
      (HistoryPolicy.law M hM π s₀ t x).toReal *
        ∑ a, (π.actionLaw t x a).toReal * g (f (History.last t x) a) := by
  unfold stateMean
  have h := HistoryPolicy.sum_law_succ_mul M hM π s₀ t (fun _ _ s ↦ g s)
  change ∑ p : History S A t × (A × S), (HistoryPolicy.law M hM π s₀ (t + 1) p).toReal *
    g p.2.2 = _
  rw [h]
  refine sum_congr rfl fun x _ ↦ ?_
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  congr 1
  simp only [hf, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

-- The expected reward at time `t` when the reward depends on the state only.
private theorem expectedReward_eq_stateMean (M : MDP S A ℝ) (hM : M.Stochastic)
    (π : HistoryPolicy available) (s₀ : S) (r : S → ℝ) (hr : ∀ s a, M.reward s a = r s)
    (t : ℕ) : π.expectedReward M hM s₀ t = stateMean M hM π s₀ t r := by
  unfold HistoryPolicy.expectedReward stateMean
  have h := HistoryPolicy.sum_law_succ_mul M hM π s₀ t (fun x a _ ↦ M.reward (History.last t x) a)
  rw [h]
  refine sum_congr rfl fun x _ ↦ ?_
  congr 1
  have hrow : ∑ a, (π.actionLaw t x a).toReal = 1 :=
    (isRowStochastic_ofPMF (fun _ : Unit ↦ π.actionLaw t x)).2 ()
  simp only [hr, ← sum_mul, hM.2]
  rw [hrow, one_mul, one_mul]

-- The path of the states when the action at time `t` is `d t`.
private def detPath (f : S → A → S) (d : ℕ → A) (s₀ : S) : ℕ → S
  | 0 => s₀
  | t + 1 => f (detPath f d s₀ t) (d t)

-- A policy whose action at time `t` is `d t` follows the path `detPath` with probability one.
private theorem stateMean_pure (M : MDP S A ℝ) (hM : M.Stochastic) (π : HistoryPolicy available)
    (s₀ : S) (f : S → A → S) (hf : ∀ s a s', M.prob s a s' = if s' = f s a then 1 else 0)
    (d : ℕ → A) (hd : ∀ t x, π.actionLaw t x = PMF.pure (d t)) (t : ℕ) (g : S → ℝ) :
    stateMean M hM π s₀ t g = g (detPath f d s₀ t) := by
  classical
  induction t generalizing g with
  | zero => exact stateMean_zero M hM π s₀ g
  | succ t ih =>
    rw [stateMean_succ M hM π s₀ f hf]
    have h : ∀ x : History S A t, ∑ a, (π.actionLaw t x a).toReal * g (f (History.last t x) a) =
        g (f (History.last t x) (d t)) := by
      intro x
      have hp : ∀ a, (π.actionLaw t x a).toReal = if a = d t then 1 else 0 := fun a ↦ by
        rw [hd, PMF.pure_apply]; split_ifs <;> simp
      simp only [hp, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    simp only [h]
    exact ih (fun s ↦ g (f s (d t)))

end Deterministic

/-! ### One irreversible choice -/

/-- **Rooms of the door processes.** The start, where the doors are chosen, the good room and the
bad room.

Source: introduced here. -/
inductive Room
  | start
  | good
  | bad
  deriving DecidableEq

-- The three rooms form a finite type.
instance : Fintype Room :=
  ⟨{.start, .good, .bad}, fun x ↦ by cases x <;> simp⟩

/-- **Moves of the process in which door $k$ is right.** For $K \ge 0$ and a door $k$ among $K$,
door $a$ leads from the start to the good room if $a = k$ and to the bad room otherwise, and every
action keeps the learner in the good or in the bad room.

Source: introduced here. -/
def doorNext {K : ℕ} (k : Fin K) : Room → Fin K → Room
  | .start, a => if a = k then .good else .bad
  | .good, _ => .good
  | .bad, _ => .bad

/-- **Process in which door $k$ is right.** For $K \ge 0$ and a door $k$ among $K$, the Markov
decision process on the rooms start, good and bad with the doors as actions. From the start, door
$k$ leads to the good room and every other door to the bad room; every action keeps the learner in
the good and in the bad room. These moves have probability $1$, and the reward is $1$ in the good
room and $0$ elsewhere.

Source: introduced here. -/
noncomputable def doorMDP (K : ℕ) (k : Fin K) : MDP Room (Fin K) ℝ where
  reward s _ := if s = .good then 1 else 0
  prob s a s' := if s' = doorNext k s a then 1 else 0

/-- **Moves of the process with a way back.** For $K, B \ge 0$ and a door $k$ among $K$, the states
are the good room and the places $i \in \{0, \dots, B\}$ steps away from the start, the start being
$i = 0$. From the start, door $k$ leads to the good room and every other door to the place $B$ steps
away (the start itself when $B = 0$); from the place $i + 1$ steps away every action leads to the
place $i$ steps away; the good room keeps the learner.

Source: introduced here. -/
def backNext {K : ℕ} (k : Fin K) (B : ℕ) : Option (Fin (B + 1)) → Fin K → Option (Fin (B + 1))
  | none, _ => none
  | some i, a => if (i : ℕ) = 0 then (if a = k then none else some (Fin.last B))
      else some ⟨i - 1, by omega⟩

/-- **Process with a way back.** For $K, B \ge 0$ and a door $k$ among $K$, the Markov decision
process on the good room and the places $0, \dots, B$ steps away from the start, with the doors as
actions. From the start, door $k$ leads to the good room and every other door to the place $B$ steps
away (the start itself when $B = 0$); from a place $i \ge 1$ steps away every action leads to the
place $i - 1$ steps away; the good room keeps the learner. These moves have probability $1$, and the
reward is $1$ in the good room and $0$ elsewhere.

Source: introduced here. -/
noncomputable def backMDP (K B : ℕ) (k : Fin K) : MDP (Option (Fin (B + 1))) (Fin K) ℝ where
  reward s _ := if s = none then 1 else 0
  prob s a s' := if s' = backNext k B s a then 1 else 0

/-- **The transition probabilities of the door processes are nonnegative and sum to one.** For all
$K, B \ge 0$ and every door $k$ among $K$, the process in which door $k$ is right and the process
with a way back of $B$ steps have nonnegative transition probabilities that sum to $1$ over the next
state, for every state and action.

Source: derived here. -/
theorem stochastic_doorMDP_backMDP :
    (∀ (K : ℕ) (k : Fin K), (doorMDP K k).Stochastic) ∧
      ∀ (K B : ℕ) (k : Fin K), (backMDP K B k).Stochastic := by
  refine ⟨fun K k ↦ ⟨fun s a s' ↦ ?_, fun s a ↦ ?_⟩, fun K B k ↦ ⟨fun s a s' ↦ ?_, fun s a ↦ ?_⟩⟩
  · simp only [doorMDP]; split_ifs <;> norm_num
  · simp [doorMDP]
  · simp only [backMDP]; split_ifs <;> norm_num
  · simp [backMDP]

/-- **Total reward of a learner in the process in which door $k$ is right.** For $K \ge 0$, a
history-dependent random policy $\pi$ with every door available, a door $k$ and $n \ge 0$, the sum
of the expected rewards of $\pi$ at the stages $0, \dots, n$, started at the start of the process in
which door $k$ is right.

Source: introduced here. -/
noncomputable def doorTotal {K : ℕ} (π : HistoryPolicy (fun _ : Room ↦ (Set.univ : Set (Fin K))))
    (k : Fin K) (n : ℕ) : ℝ :=
  ∑ t ∈ range (n + 1), π.expectedReward (doorMDP K k) (stochastic_doorMDP_backMDP.1 K k) .start t

/-- **For every history-dependent random policy and every $n \ge 0$, the total reward over the
stages $0, \dots, n$ in the process in which door $k$ is right is $n q_k$, where $q_k$ is the
probability that the first door is $k$, the same in all $K$ processes.** Let $K \ge 1$ and let the
process $M_k$, for a door $k \in \{0, \dots, K - 1\}$, have the rooms start, good and bad and the
doors as actions: from the start, door $a$ leads to the good room if $a = k$ and to the bad room
otherwise; the good and the bad room keep every action in place; the reward is $1$ in the good room
and $0$ elsewhere. A learner is a history-dependent random policy $\pi$, the same in all $K$
processes, started at the start: it does not know $k$. Its total in $M_k$ is the sum of its expected
rewards at the stages $0, 1, \dots, n$, and $q_k$ is the probability that its first action is door
$k$; the first history is the start in every process, so $q$ is the same for all $k$. A learner that
knows $k$ takes door $k$ and has the total $n$; the loss in $M_k$ is $n$ minus the total. Then for
every door $k$ and every $n \ge 0$ the total of $\pi$ in $M_k$ is $n\, q_k$, and its loss is
$n(1 - q_k)$.

Source: derived here. -/
theorem doorTotal_eq {K : ℕ} (π : HistoryPolicy (fun _ : Room ↦ (Set.univ : Set (Fin K))))
    (k : Fin K) (n : ℕ) : doorTotal π k n = n * (π.actionLaw 0 .start k).toReal := by
  set M := doorMDP K k
  set hM := stochastic_doorMDP_backMDP.1 K k
  have hf : ∀ s a s', M.prob s a s' = if s' = doorNext k s a then 1 else 0 := fun _ _ _ ↦ rfl
  set q := (π.actionLaw 0 .start k).toReal
  set G : Room → ℝ := fun s ↦ if s = .good then 1 else 0 with hG
  set I : Room → ℝ := fun s ↦ if s = .start then 1 else 0 with hI
  -- after the first step the state is never the start
  have hstart : ∀ t, stateMean M hM π .start (t + 1) I = 0 := by
    intro t
    rw [stateMean_succ M hM π .start (doorNext k) hf]
    refine sum_eq_zero fun x _ ↦ ?_
    have : ∀ a, I (doorNext k (History.last t x) a) = 0 := by
      intro a
      have hne : doorNext k (History.last t x) a ≠ .start := by
        cases History.last t x
        · simp only [doorNext]; split_ifs <;> simp
        · simp [doorNext]
        · simp [doorNext]
      simp [hI, hne]
    simp [this]
  have hnn : ∀ t (x : History Room (Fin K) t), 0 ≤ (HistoryPolicy.law M hM π .start t x).toReal :=
    fun _ _ ↦ ENNReal.toReal_nonneg
  have hzero : ∀ t (x : History Room (Fin K) (t + 1)), History.last (t + 1) x = .start →
      (HistoryPolicy.law M hM π .start (t + 1) x).toReal = 0 := by
    intro t x hx
    have h0 := hstart t
    unfold stateMean at h0
    have := (sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_nonneg (hnn (t + 1) y)
      (by simp only [hI]; split_ifs <;> norm_num)).1 h0 x (mem_univ x)
    simpa [hI, hx] using this
  -- one step for the reward of the good room
  have hstep : ∀ t, stateMean M hM π .start (t + 1) G = ∑ x : History Room (Fin K) t,
      (HistoryPolicy.law M hM π .start t x).toReal *
        (if History.last t x = .start then (π.actionLaw t x k).toReal
          else G (History.last t x)) := by
    intro t
    rw [stateMean_succ M hM π .start (doorNext k) hf]
    refine sum_congr rfl fun x _ ↦ ?_
    congr 1
    have hrow : ∑ a, (π.actionLaw t x a).toReal = 1 :=
      (isRowStochastic_ofPMF (fun _ : Unit ↦ π.actionLaw t x)).2 ()
    cases hx : History.last t x
    · simp [doorNext, hG]
    · simp [doorNext, hG, hrow]
    · simp [doorNext, hG]
  have hgood : ∀ t, stateMean M hM π .start (t + 1) G = q := by
    intro t
    induction t with
    | zero =>
      rw [hstep 0]
      have := sum_law_zero M hM π .start
        (fun x ↦ if x = .start then (π.actionLaw 0 x k).toReal else G x)
      simp only [ite_true] at this
      exact this
    | succ t ih =>
      rw [hstep (t + 1), ← ih]
      unfold stateMean
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : History.last (t + 1) x = .start
      · rw [hzero t x hx, zero_mul, zero_mul]
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hx)]
  have hr : ∀ t, π.expectedReward M hM .start t = stateMean M hM π .start t G :=
    expectedReward_eq_stateMean M hM π .start G (fun _ _ ↦ rfl)
  have hpos : ∀ t, π.expectedReward (doorMDP K k) (stochastic_doorMDP_backMDP.1 K k) .start
      (t + 1) = q :=
    fun t ↦ (hr (t + 1)).trans (hgood t)
  have h0 : π.expectedReward (doorMDP K k) (stochastic_doorMDP_backMDP.1 K k) .start 0 = 0 := by
    rw [show π.expectedReward (doorMDP K k) (stochastic_doorMDP_backMDP.1 K k) .start 0 =
      stateMean M hM π .start 0 G from hr 0, stateMean_zero]
    simp [hG]
  unfold doorTotal
  rw [sum_range_succ', h0, add_zero]
  simp only [hpos, sum_const, card_range, nsmul_eq_mul]

/-- **Uniform learner.** For $K \ge 1$, the history-dependent policy on the rooms that chooses every
door among $K$ with probability $1/K$ after every history.

Source: introduced here. -/
noncomputable def uniformPolicy (K : ℕ) [NeZero K] :
    HistoryPolicy (fun _ : Room ↦ (Set.univ : Set (Fin K))) where
  actionLaw _ _ := PMF.ofFintype (fun _ ↦ (K : ENNReal)⁻¹) (by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne K) (ENNReal.natCast_ne_top K))
  available_mass _ _ _ h := absurd (Set.mem_univ _) h

-- The probabilities of the first action sum to one.
private theorem sum_firstAction {K : ℕ}
    (π : HistoryPolicy (fun _ : Room ↦ (Set.univ : Set (Fin K)))) :
    ∑ k, (π.actionLaw 0 .start k).toReal = 1 :=
  (isRowStochastic_ofPMF (fun _ : Unit ↦ π.actionLaw 0 .start)).2 ()

/-- **For $K \ge 1$ doors and every $n \ge 0$, the mean of the losses of every history-dependent
random policy over the $K$ processes is $(1 - 1/K) n$, so for every such policy some process costs
it at least $(1 - 1/K) n$, and the uniform policy loses exactly $(1 - 1/K) n$ in every process.**
Let $K \ge 1$ and let the process $M_k$, for a door $k \in \{0, \dots, K - 1\}$, have the rooms
start, good and bad and the doors as actions: from the start, door $a$ leads to the good room if
$a = k$ and to the bad room otherwise; the good and the bad room keep every action in place; the
reward is $1$ in the good room and $0$ elsewhere. A learner is a history-dependent random policy
$\pi$, the same in all $K$ processes, started at the start: it does not know $k$. Its total in $M_k$
is the sum of its expected rewards at the stages $0, 1, \dots, n$, and $q_k$ is the probability that
its first action is door $k$; the first history is the start in every process, so $q$ is the same
for all $k$. A learner that knows $k$ takes door $k$ and has the total $n$; the loss in $M_k$ is $n$
minus the total. Then:

1. for every learner $\pi$,
   $\frac1K \sum_k (n - \text{total of } \pi \text{ in } M_k) = (1 - 1/K)\, n$;
2. for every learner $\pi$ there is a door $k$ with loss at least $(1 - 1/K)\, n$ in $M_k$;
3. the learner that chooses every door with probability $1/K$ after every history loses exactly
   $(1 - 1/K)\, n$ in every $M_k$.

Source: derived here, except that item 2 is a case of the lower-bound form of Yao's principle, with
the first doors as deterministic algorithms, the right door as the input, the uniform law on the
inputs and the cost $n$ for a wrong first door: S. Arora and B. Barak, *Computational Complexity*,
web draft of 2007-01-08, Section 11.6 (not read; unverified); and that for $n > 0$ items 2 and 3 for
laws of the first door also follow, after subtracting the common cost $n$, from the value and the
optimal strategies of a matrix game with a constant negative diagonal: Haolin Liu, open preprint
arXiv:2012.01269v1, 2 December 2020, §4, Theorem 1, p. 3, part (2) of the value and strategy
statements (strict same-sign case) (not read; unverified). The reduction from history-dependent
policies to the law of their first action and the mean of the losses are derived here. -/
theorem door_loss {K : ℕ} [NeZero K] (n : ℕ) :
    (∀ π : HistoryPolicy (fun _ : Room ↦ (Set.univ : Set (Fin K))),
      (∑ k, (n - doorTotal π k n)) / K = (1 - 1 / K) * n ∧
        ∃ k, (1 - 1 / K) * n ≤ n - doorTotal π k n) ∧
    ∀ k, n - doorTotal (uniformPolicy K) k n = (1 - 1 / K) * n := by
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  refine ⟨fun π ↦ ?_, fun k ↦ ?_⟩
  · have hsum : ∑ k, ((n : ℝ) - doorTotal π k n) = (K - 1) * n := by
      simp only [doorTotal_eq, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum, sum_firstAction]
      ring
    refine ⟨by rw [hsum]; field_simp, ?_⟩
    obtain ⟨k, -, hk⟩ := exists_le_of_sum_le (univ_nonempty (α := Fin K))
      (f := fun _ ↦ (1 - 1 / (K : ℝ)) * n) (g := fun k ↦ (n : ℝ) - doorTotal π k n) (by
        rw [hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        rfl)
    exact ⟨k, hk⟩
  · rw [doorTotal_eq]
    simp only [uniformPolicy, PMF.ofFintype_apply]
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    field_simp

/-! ### Different stakes and a safe choice -/

-- The law `q_k = 1 - v / D_k` when `v ≤ D_k` for every `k`.
private theorem max_loss_attained {ι : Type*} [Fintype ι] [Nonempty ι] {D : ι → ℝ}
    (hD : ∀ k, 0 < D k) :
    let v := (Fintype.card ι - 1) / ∑ k, 1 / D k
    (∀ k, v ≤ D k) → (∀ k, 0 ≤ 1 - v / D k) ∧ ∑ k, (1 - v / D k) = 1 ∧
      ∀ k, (1 - (1 - v / D k)) * D k = v := by
  intro v hvD
  have hW : 0 < ∑ k, 1 / D k := sum_pos (fun k _ ↦ one_div_pos.2 (hD k)) univ_nonempty
  refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_⟩
  · rw [sub_nonneg, div_le_one (hD k)]; exact hvD k
  · have : ∑ k, v / D k = v * ∑ k, 1 / D k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, this]
    simp only [v]
    field_simp
    ring
  · field_simp [(hD k).ne']
    ring

/-- **For a law $q$ of the first choice, the same in all environments, and costs $D_k > 0$ of a
wrong first choice, some environment has loss $(1 - q_k) D_k \ge v = (K - 1)/\sum_k 1/D_k$; all
losses are at most $v$ exactly when $q_k = 1 - v/D_k$ for every $k$, which is a probability law when
$v \le D_k$ for every $k$; and when $v > D_k$ for some $k$ no probability law has all losses at most
$v$.** Let $\iota$ be a finite nonempty set of $K$ first choices, one right in each of $K$
environments, let $q_k$ be real numbers with $\sum_k q_k = 1$, and let $D_k > 0$ be the cost of a
wrong first choice in environment $k$. When $q_k \ge 0$ for every $k$, these numbers are the law of
the first choice, the same in all environments because nothing is seen before it, and
$L_k = (1 - q_k) D_k$ is its expected loss in environment $k$; items 1 and 2 hold for numbers of any
sign. Let $v = (K - 1)/\sum_k 1/D_k$. Then:

1. there is an environment $k$ with $v \le L_k$;
2. $L_k \le v$ for every $k$ if and only if $q_k = 1 - v/D_k$ for every $k$;
3. if $v \le D_k$ for every $k$, the numbers $1 - v/D_k$ are nonnegative, sum to $1$, and give the
   loss $v$ in every environment;
4. if $D_j < v$ for some $j$ and $q_k \ge 0$ for every $k$, then $v < L_k$ for some $k$.

Source: derived here, except that item 1 for $q_k \ge 0$ is a case of the lower-bound form of Yao's
principle, with the first choices as deterministic algorithms, the cost $D_k$ for a wrong first
choice in environment $k$ and the probabilities $(1/D_k)/\sum_j 1/D_j$ on the environments: S. Arora
and B. Barak, *Computational Complexity*, web draft of 2007-01-08, Section 11.6 (not read;
unverified). -/
theorem max_loss {ι : Type*} [Fintype ι] [Nonempty ι] {q D : ι → ℝ} (hq1 : ∑ k, q k = 1)
    (hD : ∀ k, 0 < D k) :
    let v := (Fintype.card ι - 1) / ∑ k, 1 / D k
    (∃ k, v ≤ (1 - q k) * D k) ∧ ((∀ k, (1 - q k) * D k ≤ v) ↔ ∀ k, q k = 1 - v / D k) ∧
    ((∀ k, v ≤ D k) → (∀ k, 0 ≤ 1 - v / D k) ∧ ∑ k, (1 - v / D k) = 1 ∧
      ∀ k, (1 - (1 - v / D k)) * D k = v) ∧
    ((∃ k, D k < v) → (∀ k, 0 ≤ q k) → ∃ k, v < (1 - q k) * D k) := by
  intro v
  suffices h : (∃ k, v ≤ (1 - q k) * D k) ∧
      ((∀ k, (1 - q k) * D k ≤ v) ↔ ∀ k, q k = 1 - v / D k) by
    refine ⟨h.1, h.2, max_loss_attained hD, fun ⟨j, hj⟩ hq ↦ ?_⟩
    by_contra hall
    push Not at hall
    have hqj := (h.2.1 hall) j
    have : q j < 0 := by
      rw [hqj, sub_neg, one_lt_div (hD j)]; exact hj
    linarith [hq j]
  have hW : 0 < ∑ k, 1 / D k := sum_pos (fun k _ ↦ one_div_pos.2 (hD k)) univ_nonempty
  -- the weighted sum of the losses, with weights `1 / D_k`
  have hsum : ∑ k, 1 / D k * ((1 - q k) * D k) = ∑ k, 1 / D k * v := by
    have h1 : ∀ k, 1 / D k * ((1 - q k) * D k) = 1 - q k := fun k ↦ by
      field_simp [(hD k).ne']
    simp only [h1, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, hq1, ← sum_mul]
    simp only [v]
    field_simp
  refine ⟨?_, ⟨fun hle ↦ ?_, fun hq k ↦ ?_⟩⟩
  · obtain ⟨k, -, hk⟩ := exists_le_of_sum_le univ_nonempty hsum.ge
    exact ⟨k, le_of_mul_le_mul_left hk (one_div_pos.2 (hD k))⟩
  · have hz : ∑ k, 1 / D k * (v - (1 - q k) * D k) = 0 := by
      simp only [mul_sub, sum_sub_distrib, hsum, sub_self]
    have hz' := (sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (one_div_pos.2 (hD k)).le
      (sub_nonneg.2 (hle k))).1 hz
    intro k
    have := hz' k (mem_univ k)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (one_div_pos.2 (hD k)).ne'
    · field_simp [(hD k).ne']
      linarith
  · rw [hq k]
    field_simp [(hD k).ne']
    linarith

/-- **With one more choice of cost $S$ in every environment, every law of the first choice, the same
in all environments, has loss at least $\min(S, v)$ in some environment, $v = (K - 1)/\sum_k 1/D_k$;
when $v \le D_k$ for every $k$, some law has loss exactly $\min(S, v)$ in every environment.** Let
$\iota$ be a finite nonempty set of $K$ first choices, one right in each of $K$ environments, let a
wrong one cost $D_k > 0$ in environment $k$, and let one more choice, the safe one, cost $S$ in
every environment. A law of the first choice, the same in all environments because nothing is seen
before it, is given by $q_s \ge 0$ for the safe choice and $q_k \ge 0$ for the others, with
$q_s + \sum_k q_k = 1$; the loss in environment $k$ is $L_k = q_s S + (1 - q_s - q_k) D_k$. Let
$v = (K - 1)/\sum_k 1/D_k$. Then:

1. there is an environment $k$ with $\min(S, v) \le L_k$;
2. if $v \le D_k$ for every $k$, there is such a law with $L_k = \min(S, v)$ in every environment:
   the safe choice if $S \le v$, and $q_k = 1 - v/D_k$ otherwise.

Source: derived here, except that item 1 is a case of the lower-bound form of Yao's principle, with
the first choices and the safe choice as deterministic algorithms, the cost $D_k$ for a wrong first
choice in environment $k$, the cost $S$ for the safe choice and the probabilities
$(1/D_k)/\sum_j 1/D_j$ on the environments: S. Arora and B. Barak, *Computational Complexity*, web
draft of 2007-01-08, Section 11.6 (not read; unverified). -/
theorem safe_door {ι : Type*} [Fintype ι] [Nonempty ι] {q D : ι → ℝ} {qs S : ℝ} (hqs : 0 ≤ qs)
    (hq : ∀ k, 0 ≤ q k) (hq1 : qs + ∑ k, q k = 1) (hD : ∀ k, 0 < D k) :
    let v := (Fintype.card ι - 1) / ∑ k, 1 / D k
    (∃ k, min S v ≤ qs * S + (1 - qs - q k) * D k) ∧
    ((∀ k, v ≤ D k) → ∃ (qs' : ℝ) (q' : ι → ℝ), 0 ≤ qs' ∧ (∀ k, 0 ≤ q' k) ∧
      qs' + ∑ k, q' k = 1 ∧ ∀ k, qs' * S + (1 - qs' - q' k) * D k = min S v) := by
  intro v
  have hW : 0 < ∑ k, 1 / D k := sum_pos (fun k _ ↦ one_div_pos.2 (hD k)) univ_nonempty
  refine ⟨?_, fun hvD ↦ ?_⟩
  · have hqs1 : qs ≤ 1 := by linarith [sum_nonneg fun k (_ : k ∈ univ) ↦ hq k]
    have hmix : min S v ≤ qs * S + (1 - qs) * v := by
      have h1 := min_le_left S v
      have h2 := min_le_right S v
      nlinarith
    have hsum : ∑ k, 1 / D k * (qs * S + (1 - qs - q k) * D k) =
        ∑ k, 1 / D k * (qs * S + (1 - qs) * v) := by
      have h1 : ∀ k, 1 / D k * (qs * S + (1 - qs - q k) * D k) =
          qs * S * (1 / D k) + (1 - qs - q k) := fun k ↦ by field_simp [(hD k).ne']
      simp only [h1, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        mul_one, ← mul_sum, ← sum_mul]
      have hqsum : ∑ k, q k = 1 - qs := by linarith
      rw [hqsum]
      simp only [v]
      field_simp
    obtain ⟨k, -, hk⟩ := exists_le_of_sum_le univ_nonempty
      (f := fun k ↦ 1 / D k * min S v) (g := fun k ↦ 1 / D k * (qs * S + (1 - qs - q k) * D k))
      (by rw [hsum]; exact sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left hmix (one_div_pos.2 (hD k)).le)
    exact ⟨k, le_of_mul_le_mul_left hk (one_div_pos.2 (hD k))⟩
  · obtain ⟨h0, h1, h2⟩ := max_loss_attained hD hvD
    rcases le_total S v with h | h
    · refine ⟨1, fun _ ↦ 0, zero_le_one, fun _ ↦ le_rfl, by simp, fun k ↦ ?_⟩
      rw [min_eq_left h]; ring
    · refine ⟨0, fun k ↦ 1 - v / D k, le_rfl, h0, by rw [zero_add]; exact h1, fun k ↦ ?_⟩
      rw [min_eq_right h, zero_mul, zero_add, sub_zero]
      exact h2 k

/-! ### A way back -/

-- Out of the start: door `k` leads to the good room, every other door into the corridor.
private theorem backNext_start {K : ℕ} (k : Fin K) (B : ℕ) (a : Fin K) :
    backNext k B (some 0) a = if a = k then none else some (Fin.last B) := by
  simp [backNext]

-- Out of the corridor: one step closer to the start.
private theorem backNext_succ {K : ℕ} (k : Fin K) (B i : ℕ) (h : i + 1 < B + 1) (a : Fin K) :
    backNext k B (some ⟨i + 1, h⟩) a = some ⟨i, by omega⟩ := by
  simp [backNext]

-- The good room keeps the learner.
private theorem backNext_none {K : ℕ} (k : Fin K) (B : ℕ) (a : Fin K) :
    backNext k B none a = none := rfl


/-- **Learner that tries the doors in turn.** For $K \ge 1$ and $B \ge 0$, the history-dependent
policy on the process with a way back of $B$ steps that at time $t$ takes door
$\min(\lfloor t/(B + 1) \rfloor, K - 1)$ with probability $1$: it depends on the time only.

Source: introduced here. -/
noncomputable def tryInOrder (K B : ℕ) [NeZero K] :
    HistoryPolicy (fun _ : Option (Fin (B + 1)) ↦ (Set.univ : Set (Fin K))) where
  actionLaw t _ := PMF.pure ⟨min (t / (B + 1)) (K - 1), by
    have := Nat.pos_of_ne_zero (NeZero.ne K); omega⟩
  available_mass _ _ _ h := absurd (Set.mem_univ _) h

/-- **Total reward of the learner that tries the doors in turn.** For $K \ge 1$, $B \ge 0$, a door
$k$ and $n \ge 0$, the sum of the expected rewards at the stages $0, \dots, n$ of the learner that
at time $t$ takes door $\min(\lfloor t/(B + 1) \rfloor, K - 1)$, started at the start of the process
with a way back of $B$ steps in which door $k$ is right.

Source: introduced here. -/
noncomputable def backTotal (K B : ℕ) [NeZero K] (k : Fin K) (n : ℕ) : ℝ :=
  ∑ t ∈ range (n + 1),
    (tryInOrder K B).expectedReward (backMDP K B k) (stochastic_doorMDP_backMDP.2 K B k) (some 0) t

-- The rooms visited by `tryInOrder` in environment `k`: the good room exactly from the time
-- `k (B + 1) + 1` on.
private theorem detPath_back {K B : ℕ} [NeZero K] (k : Fin K) (t : ℕ) :
    detPath (backNext k B) (fun t ↦ (⟨min (t / (B + 1)) (K - 1), by
      have := Nat.pos_of_ne_zero (NeZero.ne K); omega⟩ : Fin K)) (some 0) t = none ↔
      (k : ℕ) * (B + 1) + 1 ≤ t := by
  set d : ℕ → Fin K := fun t ↦ ⟨min (t / (B + 1)) (K - 1), by
    have := Nat.pos_of_ne_zero (NeZero.ne K); omega⟩ with hd
  set P := detPath (backNext k B) d (some 0) with hP
  have hk : (k : ℕ) ≤ K - 1 := by omega
  have hdiv : ∀ j, j * (B + 1) / (B + 1) = j := fun j ↦ Nat.mul_div_cancel j (by omega)
  -- a wrong try: from the start, `B + 1` steps through the corridor back to the start
  have hblock : ∀ j : ℕ, j < (k : ℕ) → P (j * (B + 1)) = some 0 →
      ∀ r ≤ B, P (j * (B + 1) + 1 + r) = some ⟨B - r, by omega⟩ := by
    intro j hj hs r hr
    induction r with
    | zero =>
      change backNext k B (P (j * (B + 1))) (d (j * (B + 1))) = _
      rw [hs]
      have hne : d (j * (B + 1)) ≠ k := by
        intro h
        have := congrArg Fin.val h
        simp only [hd, hdiv] at this
        omega
      simp only [backNext_start, hne, ite_false]
      exact congrArg some (Fin.ext (by simp))
    | succ r ih =>
      change backNext k B (P (j * (B + 1) + 1 + r)) (d (j * (B + 1) + 1 + r)) = _
      rw [ih (by omega)]
      have e : (⟨B - r, by omega⟩ : Fin (B + 1)) = ⟨(B - (r + 1)) + 1, by omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [e, backNext_succ]
  have hstart : ∀ j : ℕ, j ≤ (k : ℕ) → P (j * (B + 1)) = some 0 := by
    intro j hj
    induction j with
    | zero => rw [zero_mul]; rfl
    | succ j ih =>
      have h := hblock j (by omega) (ih (by omega)) B le_rfl
      rw [show (j + 1) * (B + 1) = j * (B + 1) + 1 + B by ring, h]
      simp
  have hafter : ∀ m, P ((k : ℕ) * (B + 1) + 1 + m) = none := by
    intro m
    induction m with
    | zero =>
      change backNext k B (P ((k : ℕ) * (B + 1))) (d ((k : ℕ) * (B + 1))) = _
      rw [hstart k le_rfl]
      have heq : d ((k : ℕ) * (B + 1)) = k := by
        ext; simp only [hd, hdiv]; omega
      simp only [backNext_start, heq, ite_true]
    | succ m ih =>
      change backNext k B (P ((k : ℕ) * (B + 1) + 1 + m)) _ = _
      rw [ih, backNext_none]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hj : t / (B + 1) * (B + 1) + t % (B + 1) = t := Nat.div_add_mod' t (B + 1)
    have hr : t % (B + 1) < B + 1 := Nat.mod_lt _ (by omega)
    by_cases h0 : t % (B + 1) = 0
    · have hjk : t / (B + 1) ≤ k := by
        by_contra hc; push Not at hc
        have : (k + 1) * (B + 1) ≤ t / (B + 1) * (B + 1) := Nat.mul_le_mul_right _ hc
        nlinarith
      have := hstart (t / (B + 1)) hjk
      rw [h0, add_zero] at hj
      rw [hj] at this
      rw [this] at h
      exact absurd h (by simp)
    · have hjk : t / (B + 1) < k := by
        by_contra hc; push Not at hc
        have : (k : ℕ) * (B + 1) ≤ t / (B + 1) * (B + 1) := Nat.mul_le_mul_right _ hc
        omega
      have := hblock (t / (B + 1)) hjk (hstart _ hjk.le) (t % (B + 1) - 1) (by omega)
      rw [show t / (B + 1) * (B + 1) + 1 + (t % (B + 1) - 1) = t by omega] at this
      rw [this] at h
      exact absurd h (by simp)
  · intro h
    have := hafter (t - ((k : ℕ) * (B + 1) + 1))
    rwa [show (k : ℕ) * (B + 1) + 1 + (t - ((k : ℕ) * (B + 1) + 1)) = t by omega] at this

-- The total reward of `tryInOrder` in environment `k`.
private theorem backTotal_eq {K B : ℕ} [NeZero K] (k : Fin K) (n : ℕ) :
    backTotal K B k n = ((n - (k : ℕ) * (B + 1) : ℕ) : ℝ) := by
  set M := backMDP K B k
  set hM := stochastic_doorMDP_backMDP.2 K B k
  have hf : ∀ s a s', M.prob s a s' = if s' = backNext k B s a then 1 else 0 := fun _ _ _ ↦ rfl
  have hr : ∀ t, (tryInOrder K B).expectedReward M hM (some 0) t =
      if (k : ℕ) * (B + 1) + 1 ≤ t then 1 else 0 := by
    intro t
    rw [expectedReward_eq_stateMean M hM (tryInOrder K B) (some 0)
      (fun s ↦ if s = none then 1 else 0) (fun _ _ ↦ rfl),
      stateMean_pure M hM (tryInOrder K B) (some 0) (backNext k B) hf _ (fun _ _ ↦ rfl)]
    exact if_congr (detPath_back k t) rfl rfl
  unfold backTotal
  change ∑ t ∈ range (n + 1), (tryInOrder K B).expectedReward M hM (some 0) t = _
  simp only [hr]
  rw [sum_boole]
  congr 1
  have : (range (n + 1)).filter (fun t ↦ (k : ℕ) * (B + 1) + 1 ≤ t) =
      Ico ((k : ℕ) * (B + 1) + 1) (n + 1) := by
    ext t; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]
  omega

/-- **With a way back of $B$ steps, the learner that tries the doors in turn loses
$\min(n, k(B + 1)) \le (K - 1)(B + 1)$ in the process in which door $k$ is right, for every
$n \ge 0$, and the mean of its losses over the $K$ processes is $(K - 1)(B + 1)/2$ when
$n \ge (K - 1)(B + 1)$.** Let $K \ge 1$, $B \ge 0$, and let the process with a way back have the
good room and the places $0, \dots, B$ steps away from the start: from the start, door $k$ leads to
the good room and every other door to the place $B$ steps away, from a place $i \ge 1$ steps away
every action leads to the place $i - 1$ steps away, and the good room keeps the learner; the reward
is $1$ in the good room and $0$ elsewhere. The learner takes door
$\min(\lfloor t/(B + 1) \rfloor, K - 1)$ at time $t$; after a wrong door it stands at the start
again $B + 1$ steps later. Its loss is $n$, the total of a learner that knows $k$, minus its total
over the stages $0, \dots, n$. Then:

1. for every door $k$ the loss is $\min(n, k(B + 1))$;
2. for every door $k$, $\min(n, k(B + 1)) \le (K - 1)(B + 1)$;
3. if $n \ge (K - 1)(B + 1)$, the mean of the losses over the $K$ doors is $(K - 1)(B + 1)/2$.

Source: derived here. -/
theorem way_back_loss {K : ℕ} [NeZero K] (B : ℕ) (n : ℕ) :
    (∀ k : Fin K, (n : ℝ) - backTotal K B k n = min (n : ℝ) ((k : ℕ) * (B + 1))) ∧
    (∀ k : Fin K, min (n : ℝ) ((k : ℕ) * (B + 1)) ≤ (K - 1) * (B + 1)) ∧
    ((K - 1) * (B + 1) ≤ (n : ℝ) →
      (∑ k : Fin K, ((n : ℝ) - backTotal K B k n)) / K = (K - 1) * (B + 1) / 2) := by
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hloss : ∀ k : Fin K, (n : ℝ) - backTotal K B k n = min (n : ℝ) ((k : ℕ) * (B + 1)) := by
    intro k
    rw [backTotal_eq]
    rcases le_total ((k : ℕ) * (B + 1)) n with h | h
    · rw [Nat.cast_sub h, min_eq_right (by exact_mod_cast h)]
      push_cast; ring
    · rw [Nat.sub_eq_zero_of_le h, min_eq_left (by exact_mod_cast h)]
      simp
  have hkK : ∀ k : Fin K, ((k : ℕ) : ℝ) ≤ K - 1 := by
    intro k
    have := k.isLt
    have : ((k : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast this
    linarith
  refine ⟨hloss, fun k ↦ ?_, fun hn ↦ ?_⟩
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (hkK k) (by positivity))
  · have hmin : ∀ k : Fin K, min (n : ℝ) ((k : ℕ) * (B + 1)) = (k : ℕ) * (B + 1) := fun k ↦
      min_eq_right ((mul_le_mul_of_nonneg_right (hkK k) (by positivity)).trans hn)
    simp only [hloss, hmin, ← sum_mul]
    have hgauss : ∑ k : Fin K, ((k : ℕ) : ℝ) = K * (K - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℝ))]
      have h := Finset.sum_range_id_mul_two K
      have h' : ((∑ i ∈ range K, i : ℕ) : ℝ) * 2 = K * (K - 1 : ℕ) := by exact_mod_cast h
      rw [Nat.cast_sub hK1, Nat.cast_one] at h'
      push_cast at h'
      linarith
    rw [hgauss]
    have hK : (0 : ℝ) < K := by exact_mod_cast hK1
    field_simp

end Cslib.Algorithms.Lean.MarkovDecision
