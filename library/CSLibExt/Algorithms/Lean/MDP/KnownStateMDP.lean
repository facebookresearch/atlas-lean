/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.EpsilonHorizon
public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary

/-!
# The known-state MDP

For a Markov decision process `M` with finitely many states `X` and a set `S` of states, the
induced MDP `M.inducedOn S` (written `M_S` below) has the states `Option S`: `some i` for a state
`i ∈ S`, and `none` for one new state `s₀`. It keeps the rewards of `M` at the states of `S` and
pays `0` at `s₀`; it keeps the transition probabilities of `M` between states of `S`, gives the
transition from `i ∈ S` to `s₀` the total probability of the transitions of `M` from `i` to the
states outside `S`, and makes `s₀` absorbing (Kearns and Singh, Definition 9). If `M` is
stochastic, so is `M_S` (`MDP.Stochastic.inducedOn`).

In the E3 algorithm, `S` is the set of known states `knownStates n m`: the states from which every
action has been executed at least `m` times, where `n i a` counts the executions of action `a`
from state `i` (Kearns and Singh, Definition 8). The visit threshold `m` is a parameter here; E3
takes it large enough for the empirical estimates at the known states to meet, with high
probability, the accuracy of the source's Lemma 5.

## Main definitions

* `MDP.inducedOn M S`: the induced MDP `M_S` on `S` and one absorbing state `s₀`.
* `knownStates n m`: the states from which every action has been executed at least `m` times.

## Main results

* `MDP.Stochastic.inducedOn`: if `M` is stochastic, so is `M_S`.
* `HistoryPolicy.inducedOn_return_le` (Kearns and Singh, Lemma 7): let `M` be stochastic with
  nonnegative rewards, `π` a history-dependent randomized policy of `M`, and `π'` one of `M_S`
  that, after every history that stays in `S`, chooses its action with the law that `π` uses
  after the same history. Then from every state of `S`, for every horizon `T` and every discount
  `γ ≥ 0`, the `T`-step discounted return of `π'` in `M_S` is at most that of `π` in `M`, and so
  is the `T`-step average return, the undiscounted one divided by `T` (with `0 / 0` read as `0`).

## Policies that agree on `S`

In `HistoryPolicy.inducedOn_return_le`, `π'` is any policy of `M_S` that agrees with `π` after the
histories that stay in `S`. Every policy `π` of `M` has such policies: `π.comap f`, which plays
after a history of `M_S` what `π` plays after its image under a map `f` of states with
`f (some i) = i` (`HistoryPolicy.comap_agrees`). Such a map needs a state of `M` to assign to
`s₀`; in every application of `HistoryPolicy.inducedOn_return_le` the starting state, which lies
in `S`, supplies one. Conversely, every policy `π'` of `M_S` is such a
policy for `π'.comap g`, a policy of `M`, when `g i = some i` for every `i ∈ S`
(`HistoryPolicy.agrees_comap`). For stationary deterministic policies, as in the source, `σ'` of
`M_S` and `σ` of `M` qualify when `σ' (some i) = σ i` for every `i ∈ S`
(`HistoryPolicy.ofStationary_agrees`).

## Proof outline

The proof of `HistoryPolicy.inducedOn_return_le` compares the expected rewards at each step.
Since `s₀` pays nothing and is absorbing, only the histories of `M_S` that stay in `S` contribute
to them, and these are the histories of `M` that stay in `S`, with the same probabilities and
rewards in both. The histories of `M` that leave `S` add nonnegative rewards.

## References

* M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine
  Learning* 49 (2002), 209–232: Definitions 3, 4, 8 and 9, Lemma 5 and Lemma 7 (Sections 2,
  5.2 and 5.3).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

/-! ## The induced MDP -/

section Induced

variable {X A K : Type*} [Fintype X] [DecidableEq X]

/-- **Induced MDP on a set of states.** Let $M$ be a Markov decision process with a finite set
$X$ of states, actions $a$, and rewards $r(x, a)$ and transition values $P(x, a, y)$ in a
commutative additive monoid $K$ with a one, such as $\mathbb{R}$, and let $S \subseteq X$. The
induced MDP $M_S$ has the states of $S$ and one new state $s_0$, and the actions of $M$. For
$i, j \in S$ and every action $a$:

* its rewards are $r_S(i, a) = r(i, a)$ and $r_S(s_0, a) = 0$;
* its transition values are $P_S(i, a, j) = P(i, a, j)$,
  $P_S(i, a, s_0) = \sum_{y \in X \setminus S} P(i, a, y)$, $P_S(s_0, a, s_0) = 1$ and
  $P_S(s_0, a, j) = 0$.

So $M_S$ keeps the transitions of $M$ between states of $S$, sends every other transition from
$S$ to $s_0$, and $s_0$ is absorbing. No condition is imposed on $r$ and $P$. The sets $X$ and $S$
may be empty, when $M_S$ has the one state $s_0$, and the set of actions may be empty or
infinite.

Source: M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine
Learning* 49 (2002), 209–232, Definition 9 (p. 222). Kearns and Singh define $M_S$ for a Markov
decision process on states $1, \dots, N$ with a finite list of actions $a_1, \dots, a_k$, real
transition probabilities $P^a_M(ij) \ge 0$ that sum to $1$ over $j$, and payoffs attached to states,
whose means satisfy $0 \le R_M(i) \le R_{\max}$ (their Definition 1): their $R_M(i)$, the mean of a
possibly random payoff, is $r(i, a)$ for every action $a$, and the payoff of $M_S$ at $i \in S$ is
deterministic, equal to $R_M(i)$. The construction here does not need finitely many actions. -/
def MDP.inducedOn [AddCommMonoidWithOne K] (M : MDP X A K) (S : Finset X) :
    MDP (Option S) A K where
  reward o a := match o with
    | some i => M.reward i a
    | none => 0
  prob o a o' := match o, o' with
    | some i, some j => M.prob i a j
    | some i, none => ∑ y ∈ Sᶜ, M.prob i a y
    | none, some _ => 0
    | none, none => 1

namespace MDP

-- The rewards and transition values of `M_S`, entry by entry.
section Values

variable [AddCommMonoidWithOne K] {M : MDP X A K} {S : Finset X} {i j : S} {a : A}

@[simp]
theorem inducedOn_reward_some : (M.inducedOn S).reward (some i) a = M.reward i a :=
  rfl

@[simp]
theorem inducedOn_reward_none : (M.inducedOn S).reward none a = 0 :=
  rfl

@[simp]
theorem inducedOn_prob_some_some : (M.inducedOn S).prob (some i) a (some j) = M.prob i a j :=
  rfl

@[simp]
theorem inducedOn_prob_some_none :
    (M.inducedOn S).prob (some i) a none = ∑ y ∈ Sᶜ, M.prob i a y :=
  rfl

@[simp]
theorem inducedOn_prob_none_some : (M.inducedOn S).prob none a (some j) = 0 :=
  rfl

@[simp]
theorem inducedOn_prob_none_none : (M.inducedOn S).prob none a none = 1 :=
  rfl

end Values

/-- **The induced MDP is stochastic.** Let $M$ be a Markov decision process with a finite set $X$
of states and transition probabilities $P(x, a, y)$ in an ordered field, and let $S \subseteq X$.
If every $P(x, a, y)$ is nonnegative and $\sum_y P(x, a, y) = 1$ for every state $x$ and action
$a$, then the induced MDP $M_S$ on $S$ and the absorbing state $s_0$ has the same two
properties: its rows are probability distributions on $S \cup \{s_0\}$.

Source: M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time",
*Machine Learning* 49 (2002), 209–232, Definitions 1 and 9, which define $M_S$ as a Markov
decision process, with a finite list of actions $a_1, \dots, a_k$ and real transition
probabilities; the source leaves the row sums unchecked. The statement here needs no finiteness of
the actions. -/
theorem Stochastic.inducedOn [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : MDP X A K}
    (hM : M.Stochastic) (S : Finset X) : (M.inducedOn S).Stochastic := by
  refine ⟨?_, ?_⟩
  · rintro (_ | i) a (_ | j)
    · simp
    · simp
    · exact Finset.sum_nonneg fun y _ => hM.1 i a y
    · exact hM.1 i a j
  · rintro (_ | i) a
    · simp [Fintype.sum_option]
    · rw [Fintype.sum_option, inducedOn_prob_some_none]
      simp only [inducedOn_prob_some_some]
      rw [Finset.sum_coe_sort S (fun y => M.prob i a y), add_comm, Finset.sum_add_sum_compl,
        hM.2 i a]

end MDP

end Induced

/-! ## Known states -/

section Known

variable {X A : Type*} [Fintype X] [Fintype A]

/-- **Known states of a Markov decision process.** Let a Markov decision process have finitely
many states and actions, either of which may be empty. Let $n(i, a)$ be a natural number for
every state $i$ and action $a$, the number of times action $a$ has been executed from state $i$,
and let $m$ be a natural number, the visit threshold. A state $i$ is known when $n(i, a) \ge m$
for every action $a$; this is the finite set of known states. With no actions every state is
known, whatever the threshold; with no states the set is empty.

Source: M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time",
*Machine Learning* 49 (2002), 209–232, Definition 8 (p. 222), which takes the one threshold
$m_{\mathrm{known}}$ of their Eq. (35). -/
def knownStates (n : X → A → ℕ) (m : ℕ) : Finset X :=
  Finset.univ.filter fun i => ∀ a, m ≤ n i a

variable {n n' : X → A → ℕ} {m m' : ℕ} {i : X}

-- A state is known exactly when every action has been executed from it at least `m` times.
@[simp]
theorem mem_knownStates : i ∈ knownStates n m ↔ ∀ a, m ≤ n i a := by
  simp [knownStates]

-- More executions keep a known state known, and a lower threshold too.
theorem knownStates_mono (hm : m' ≤ m) (hn : n ≤ n') : knownStates n m ⊆ knownStates n' m' :=
  fun i hi => mem_knownStates.2 fun a => hm.trans ((mem_knownStates.1 hi a).trans (hn i a))

-- With threshold `0` every state is known.
@[simp]
theorem knownStates_zero : knownStates n 0 = Finset.univ := by
  ext i
  simp

end Known

/-! ## Histories and policies relabelled along a map of states -/

namespace History

variable {X Y Z A : Type u}

-- The history with the same actions and with each state `x` replaced by `f x`.
def mapStates (f : X → Y) : (t : ℕ) → History X A t → History Y A t
  | 0, x => f x
  | t + 1, h => (mapStates f t h.1, h.2.1, f h.2.2)

-- Relabelling the states of a history relabels its first and its last state.
@[simp]
theorem origin_mapStates (f : X → Y) : ∀ (t : ℕ) (h : History X A t),
    origin t (mapStates f t h) = f (origin t h)
  | 0, _ => rfl
  | t + 1, h => origin_mapStates f t h.1

@[simp]
theorem last_mapStates (f : X → Y) : ∀ (t : ℕ) (h : History X A t),
    last t (mapStates f t h) = f (last t h)
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem mapStates_mapStates (g : Y → Z) (f : X → Y) : ∀ (t : ℕ) (h : History X A t),
    mapStates g t (mapStates f t h) = mapStates (g ∘ f) t h
  | 0, _ => rfl
  | t + 1, h => by
    change (mapStates g t (mapStates f t h.1), h.2.1, g (f h.2.2)) =
      (mapStates (g ∘ f) t h.1, h.2.1, (g ∘ f) h.2.2)
    rw [mapStates_mapStates g f t h.1]
    rfl

-- An injective relabelling of states is injective on histories.
theorem mapStates_injective {f : X → Y} (hf : Function.Injective f) :
    ∀ t : ℕ, Function.Injective (mapStates (A := A) f t)
  | 0 => hf
  | t + 1 => fun h h' hh => by
    change (mapStates f t h.1, h.2.1, f h.2.2) = (mapStates f t h'.1, h'.2.1, f h'.2.2) at hh
    simp only [Prod.mk.injEq] at hh
    exact Prod.ext (mapStates_injective hf t hh.1) (Prod.ext hh.2.1 (hf hh.2.2))

end History

namespace HistoryPolicy

variable {X Y A : Type u}

-- The policy that, after a history, chooses its action with the law that `π` uses after the
-- history with each state `y` replaced by `f y`.
def comap {available : X → Set A} (π : HistoryPolicy available) (f : Y → X) :
    HistoryPolicy fun y => available (f y) where
  actionLaw t h := π.actionLaw t (History.mapStates f t h)
  available_mass t h a ha := π.available_mass t _ a (by rwa [History.last_mapStates])

@[simp]
theorem comap_actionLaw {available : X → Set A} (π : HistoryPolicy available) (f : Y → X)
    (t : ℕ) (h : History Y A t) :
    (π.comap f).actionLaw t h = π.actionLaw t (History.mapStates f t h) :=
  rfl

-- Relabelling `π` along a map that sends `some i` to `i` gives a policy of `M_S` that agrees
-- with `π` after every history that stays in `S`.
theorem comap_agrees {S : Finset X} {available : X → Set A}
    (π : HistoryPolicy available) {f : Option S → X} (hf : ∀ i : S, f (some i) = i) (t : ℕ)
    (h : History S A t) :
    (π.comap f).actionLaw t (History.mapStates some t h) =
      π.actionLaw t (History.mapStates Subtype.val t h) := by
  rw [comap_actionLaw, History.mapStates_mapStates]
  congr 2
  funext i
  exact hf i

-- Conversely, relabelling a policy `π'` of `M_S` along a map that sends each `i ∈ S` to `some i`
-- gives a policy of `M` with which `π'` agrees after every history that stays in `S`.
theorem agrees_comap {S : Finset X} {available' : Option S → Set A}
    (π' : HistoryPolicy available') {g : X → Option S} (hg : ∀ i : S, g i = some i) (t : ℕ)
    (h : History S A t) :
    π'.actionLaw t (History.mapStates some t h) =
      (π'.comap g).actionLaw t (History.mapStates Subtype.val t h) := by
  rw [comap_actionLaw, History.mapStates_mapStates]
  congr 2
  funext i
  exact (hg i).symm

-- The stationary deterministic policies `σ'` of `M_S` and `σ` of `M` agree after every history
-- that stays in `S` when `σ' (some i) = σ i` for every `i ∈ S`.
theorem ofStationary_agrees {S : Finset X} {σ : X → A} {σ' : Option S → A}
    (hσ : ∀ i : S, σ' (some i) = σ i) (t : ℕ) (h : History S A t) :
    (ofStationary σ').actionLaw t (History.mapStates some t h) =
      (ofStationary σ).actionLaw t (History.mapStates Subtype.val t h) := by
  simp only [ofStationary_actionLaw, History.last_mapStates, hσ]

/-! ## Returns in the induced MDP -/

variable [Fintype X] [Fintype A] [DecidableEq X] {available : X → Set A}

/-- **The expected reward of a policy at a step is the mean, over the histories before that step,
of the mean reward of the action that the policy chooses.** Let a Markov decision process have
finitely many states and actions, rewards $r(x, a)$ and transition probabilities $P(x, a, x')$,
nonnegative and summing to $1$ over $x'$, let a policy choose the law $\pi_t(\cdot \mid h)$ of the
action from the history $h$ of the first $t$ transitions, and let $\Pr_t(h)$ be the probability of
that history from the initial state $x_0$. Then the expected reward at step $t$ is
$\sum_h \Pr_t(h) \sum_a \pi_t(a \mid h)\, r(x_h, a)$, where $x_h$ is the last state of $h$.

Source: derived here. -/
theorem expectedReward_eq_sum (M : MDP X A ℝ) (hM : M.Stochastic)
    (π : HistoryPolicy available) (x₀ : X) (t : ℕ) :
    expectedReward M hM π x₀ t = ∑ h : History X A t, (law M hM π x₀ t h).toReal *
      ∑ a, (π.actionLaw t h a).toReal * M.reward (History.last t h) a := by
  rw [expectedReward, sum_law_succ_mul M hM π x₀ t fun h a _ => M.reward (History.last t h) a]
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, hM.2, one_mul]

variable (M : MDP X A ℝ) (hM : M.Stochastic) (S : Finset X)
  {available' : Option S → Set A} (π : HistoryPolicy available) (π' : HistoryPolicy available')

-- From any starting state and under any policy, a history of `M_S` that ends in a state of `S`
-- and has positive probability stays in `S`.
private theorem exists_mapStates_eq (o : Option S) : ∀ (t : ℕ) (h : History (Option S) A t)
    (j : S), History.last t h = some j →
      (law (M.inducedOn S) (hM.inducedOn S) π' o t h).toReal ≠ 0 →
      ∃ h' : History S A t, History.mapStates some t h' = h
  | 0, _, j, hh, _ => ⟨j, hh.symm⟩
  | t + 1, h, j, hh, hne => by
    change h.2.2 = some j at hh
    have hne' := hne
    change (law (M.inducedOn S) (hM.inducedOn S) π' o (t + 1) (h.1, h.2.1, h.2.2)).toReal ≠ 0
      at hne'
    rw [law_toReal_apply_succ, hh] at hne'
    cases hl : History.last t h.1 with
    | none =>
      rw [hl, MDP.inducedOn_prob_none_some, mul_zero] at hne'
      exact (hne' rfl).elim
    | some k =>
      obtain ⟨h₁, hh₁⟩ := exists_mapStates_eq o t h.1 k hl (left_ne_zero_of_mul
        (left_ne_zero_of_mul hne'))
      refine ⟨(h₁, h.2.1, j), ?_⟩
      change (History.mapStates some t h₁, h.2.1, some j) = h
      rw [hh₁, ← hh]

variable {M hM S π π'}

-- Starting from the same state in `S`, a history of `M` that stays in `S` has the same
-- probability in `M_S`, when `π'` agrees with `π` after the histories that stay in `S`.
private theorem law_inducedOn_mapStates
    (hπ : ∀ (t : ℕ) (h : History S A t), π'.actionLaw t (History.mapStates some t h) =
      π.actionLaw t (History.mapStates Subtype.val t h)) (i : S) :
    ∀ (t : ℕ) (h : History S A t),
      (law (M.inducedOn S) (hM.inducedOn S) π' (some i) t (History.mapStates some t h)).toReal =
        (law M hM π i t (History.mapStates Subtype.val t h)).toReal
  | 0, h => by
    rw [law_toReal_apply, law_toReal_apply]
    simp only [weight, factors, List.prod_nil, mul_one, History.origin, History.mapStates,
      Option.some.injEq, Subtype.val_inj]
  | t + 1, h => by
    change (law (M.inducedOn S) (hM.inducedOn S) π' (some i) (t + 1)
        (History.mapStates some t h.1, h.2.1, some h.2.2)).toReal =
      (law M hM π i (t + 1) (History.mapStates Subtype.val t h.1, h.2.1, h.2.2.1)).toReal
    rw [law_toReal_apply_succ, law_toReal_apply_succ, law_inducedOn_mapStates hπ i t h.1,
      hπ t h.1, History.last_mapStates, History.last_mapStates, MDP.inducedOn_prob_some_some]

-- Starting from the same state in `S`, if rewards are nonnegative and the policies agree after
-- every history in `S`, the induced process's expected reward at each step is at most the
-- original's.
private theorem expectedReward_inducedOn_le (hr : ∀ x a, 0 ≤ M.reward x a)
    (hπ : ∀ (t : ℕ) (h : History S A t), π'.actionLaw t (History.mapStates some t h) =
      π.actionLaw t (History.mapStates Subtype.val t h)) (i : S) (t : ℕ) :
    expectedReward (M.inducedOn S) (hM.inducedOn S) π' (some i) t ≤
      expectedReward M hM π i t := by
  classical
  set F : History X A t → ℝ := fun h => (law M hM π i t h).toReal *
    ∑ a, (π.actionLaw t h a).toReal * M.reward (History.last t h) a with hF
  have hF0 (h : History X A t) : 0 ≤ F h :=
    mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (hr _ _))
  rw [expectedReward_eq_sum, expectedReward_eq_sum]
  calc _ = ∑ h : History S A t, F (History.mapStates Subtype.val t h) := by
        refine (Fintype.sum_of_injective (History.mapStates some t)
          (History.mapStates_injective (Option.some_injective _) t) _ _ ?_ ?_).symm
        · intro h hh
          cases hl : History.last t h with
          | none => simp
          | some j =>
            by_contra hne
            obtain ⟨h', rfl⟩ := exists_mapStates_eq M hM S π' (some i) t h j hl
              (left_ne_zero_of_mul hne)
            exact hh ⟨h', rfl⟩
        · intro h
          simp only [hF, law_inducedOn_mapStates (hM := hM) hπ i t h, History.last_mapStates,
            MDP.inducedOn_reward_some, hπ t h]
    _ = ∑ h ∈ Finset.univ.image (History.mapStates Subtype.val t), F h :=
        (Finset.sum_image fun h _ h' _ hh =>
          History.mapStates_injective Subtype.val_injective t hh).symm
    _ ≤ ∑ h, F h := Finset.sum_le_univ_sum_of_nonneg hF0

/-- **Returns in the known-state MDP are at most the true returns.** Let $M$ be a Markov decision
process with finitely many states $X$ and actions, nonnegative rewards $r(x, a)$, and transition
probabilities $P(x, a, y) \ge 0$ with $\sum_y P(x, a, y) = 1$. Let $S \subseteq X$ and let $M_S$ be
the induced MDP on $S$ and an absorbing state $s_0$. Let $\pi$ be a history-dependent randomized
policy of $M$, and $\pi'$ one of $M_S$ that, after every history $(i_0, a_0, i_1, \dots, i_t)$
with all states in $S$, chooses its action with the law that $\pi$ uses after that history.

For a policy $\rho$ of a Markov decision process $N$ with rewards $r_N$, a state $i$, a real
number $\gamma$ and $T \in \mathbb{N}$, let $V^\rho_N(i, T)$ be the expectation of
$\sum_{k=0}^{T-1} \gamma^k r_N(i_k, a_k)$ over the histories $(i_0, a_0, i_1, \dots, a_{T-1}, i_T)$
with $i_0 = i$, drawn with the product of the action probabilities of $\rho$ and the transition
probabilities along them; and let $U^\rho_N(i, T)$ be $V^\rho_N(i, T) / T$ for $\gamma = 1$, the
$T$-step average return, with $0 / 0$ read as $0$. Then for every $i \in S$, every
$T \in \mathbb{N}$ and every $\gamma \ge 0$, $V^{\pi'}_{M_S}(i, T) \le V^\pi_M(i, T)$ and
$U^{\pi'}_{M_S}(i, T) \le U^\pi_M(i, T)$.

Source: M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time",
*Machine Learning* 49 (2002), 209–232, Lemma 7, with the returns of their Definition 4. Kearns
and Singh state it for stationary deterministic policies, payoffs attached to states with means
in $[0, R_{\max}]$, discount factors $0 \le \gamma < 1$ and $S$ the set of currently known
states. -/
theorem inducedOn_return_le (hM : M.Stochastic) (hr : ∀ x a, 0 ≤ M.reward x a)
    (hπ : ∀ (t : ℕ) (h : History S A t), π'.actionLaw t (History.mapStates some t h) =
      π.actionLaw t (History.mapStates Subtype.val t h)) (i : S) (T : ℕ) :
    (∀ γ : ℝ, 0 ≤ γ →
      truncatedDiscountedValue (M.inducedOn S) (hM.inducedOn S) π' (some i) γ T ≤
        truncatedDiscountedValue M hM π i γ T) ∧
      truncatedDiscountedValue (M.inducedOn S) (hM.inducedOn S) π' (some i) 1 T / T ≤
        truncatedDiscountedValue M hM π i 1 T / T := by
  have hV (γ : ℝ) (hγ : 0 ≤ γ) :
      truncatedDiscountedValue (M.inducedOn S) (hM.inducedOn S) π' (some i) γ T ≤
        truncatedDiscountedValue M hM π i γ T := by
    rw [truncatedDiscountedValue_eq_sum, truncatedDiscountedValue_eq_sum]
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (expectedReward_inducedOn_le hr hπ i t) (pow_nonneg hγ t)
  exact ⟨hV, div_le_div_of_nonneg_right (hV 1 zero_le_one) (Nat.cast_nonneg T)⟩

end HistoryPolicy

end Cslib.Algorithms.Lean.MarkovDecision
