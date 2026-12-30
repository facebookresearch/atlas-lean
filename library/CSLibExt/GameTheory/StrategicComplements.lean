/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Iterate
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CSLibExt.Algorithms.Lean.MDP.MonotoneOptimalPolicy
import Mathlib.Tactic

/-!
# Best responses in games with strategic complements: from the extreme profiles to the equilibria

In a game with finitely many players, each choosing an action in a finite linearly ordered set with
a least and a greatest element, suppose that the payoffs have increasing differences: raising one's
own action gains more against larger actions of the others. Then the smallest and the largest best
responses rise with the others' actions. Simultaneous smallest best responses from the lowest
profile rise to the smallest pure Nash equilibrium, and simultaneous largest best responses from the
highest profile fall to the largest, both within $N = \sum_i (|S_i| - 1)$ rounds, $|S_i|$ being the
number of actions of player $i$. Every pure Nash equilibrium lies between the two, every sequence of
simultaneous best responses lies between them from round $N$ on, whatever its start and its choices
among the best responses, and it reaches the equilibrium within $N$ rounds when there is only one.

* `lowBR`, `highBR`: the smallest and the largest best responses; `lowBR_highBR`: every best
  response lies between them.
* `le_of_isBestResponse`: with increasing differences, the extreme best responses rise with the
  profile.
* `lowPath_highPath`: the two paths of simultaneous extreme best responses reach the smallest and
  the largest pure Nash equilibria within $N$ rounds.
* `le_path_le`: every sequence of simultaneous best responses lies between them from round $N$ on.
* `path_eq_of_unique`: with a unique pure Nash equilibrium, every such sequence reaches it within
  $N$ rounds.

**Reading.** In the minimum-effort game, where each of two players gets twice the smaller effort
minus their own, every common effort is a Nash equilibrium, and the efforts
$(2, 0), (0, 2), (2, 0), \dots$ form a sequence of simultaneous best responses that changes at every
round (tests).

## References

* D. M. Topkis, *Equilibrium points in nonzero-sum n-person submodular games*, SIAM Journal on
  Control and Optimization 17 (1979), 773–787.
* P. Milgrom and J. Roberts, *Rationalizability, learning, and equilibrium in games with strategic
  complementarities*, Econometrica 58 (1990), 1255–1277.
-/

@[expose] public section

namespace Cslib.GameTheory.StrategicComplements

open MathlibExt.GameTheory Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, LinearOrder (S i)]
  [∀ i, Fintype (S i)] [∀ i, OrderBot (S i)] [∀ i, OrderTop (S i)]

omit [Fintype ι] [∀ i, OrderTop (S i)] in
-- Every player has a best response, by finiteness.
private lemma exists_isBestResponse (G : StrategicGame ι S) (i : ι) (σ : ∀ j, S j) :
    ∃ s, G.IsBestResponse i σ s := by
  obtain ⟨s, -, hs⟩ := Finset.exists_max_image Finset.univ
    (fun s => G.payoff i (update σ i s)) ⟨⊥, Finset.mem_univ _⟩
  exact ⟨s, fun t => hs t (Finset.mem_univ _)⟩

omit [Fintype ι] [∀ i, OrderTop (S i)] in
open scoped Classical in
-- The best responses form a nonempty finite set.
private lemma filter_nonempty (G : StrategicGame ι S) (i : ι) (σ : ∀ j, S j) :
    (Finset.univ.filter fun s => G.IsBestResponse i σ s).Nonempty := by
  obtain ⟨s, hs⟩ := exists_isBestResponse G i σ
  exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩⟩

open scoped Classical in
/-- **The smallest best response of a player to a profile.** A game has finitely many players;
player $i$ chooses an action in a finite linearly ordered set $S_i$ with a least and a greatest
element and receives the real payoff $u_i$ at each profile. Profiles are compared player by player,
and $u_i(\sigma; s)$ is the payoff of $i$ when the others play as in the profile $\sigma$ and $i$
plays $s$. For a player $i$ and a profile $\sigma$, the smallest action $s$ of $i$ that maximizes
$u_i(\sigma; s)$.

Source: in substance, the extreme best responses of D. M. Topkis, *Equilibrium points in nonzero-sum
n-person submodular games*, SIAM Journal on Control and Optimization 17 (1979), 773–787. -/
noncomputable def lowBR (G : StrategicGame ι S) (i : ι) (σ : ∀ j, S j) : S i :=
  (Finset.univ.filter fun s => G.IsBestResponse i σ s).min' (by
    obtain ⟨s, -, hs⟩ := Finset.exists_max_image Finset.univ
      (fun s => G.payoff i (update σ i s)) ⟨⊥, Finset.mem_univ _⟩
    exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun t => hs t (Finset.mem_univ _)⟩⟩)

open scoped Classical in
/-- **The largest best response of a player to a profile.** A game has finitely many players;
player $i$ chooses an action in a finite linearly ordered set $S_i$ with a least and a greatest
element and receives the real payoff $u_i$ at each profile. Profiles are compared player by player,
and $u_i(\sigma; s)$ is the payoff of $i$ when the others play as in the profile $\sigma$ and $i$
plays $s$. For a player $i$ and a profile $\sigma$, the largest action $s$ of $i$ that maximizes
$u_i(\sigma; s)$.

Source: in substance, the extreme best responses of D. M. Topkis, *Equilibrium points in nonzero-sum
n-person submodular games*, SIAM Journal on Control and Optimization 17 (1979), 773–787. -/
noncomputable def highBR (G : StrategicGame ι S) (i : ι) (σ : ∀ j, S j) : S i :=
  (Finset.univ.filter fun s => G.IsBestResponse i σ s).max' (by
    obtain ⟨s, -, hs⟩ := Finset.exists_max_image Finset.univ
      (fun s => G.payoff i (update σ i s)) ⟨⊥, Finset.mem_univ _⟩
    exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun t => hs t (Finset.mem_univ _)⟩⟩)

omit [Fintype ι] [∀ i, OrderTop (S i)] in
open scoped Classical in
/-- **The smallest and the largest best responses are best responses, and every best response lies
between them.** A game has finitely many players; player $i$ chooses an action in a finite linearly
ordered set $S_i$ with a least and a greatest element and receives the real payoff $u_i$ at each
profile. Profiles are compared player by player, and $u_i(\sigma; s)$ is the payoff of $i$ when the
others play as in the profile $\sigma$ and $i$ plays $s$. For every player $i$ and every profile
$\sigma$, the smallest and the largest best responses of $i$ to $\sigma$ are best responses to
$\sigma$, and every best response $s$ of $i$ to $\sigma$ lies between them.

Source: derived here. -/
theorem lowBR_highBR (G : StrategicGame ι S) (i : ι) (σ : ∀ j, S j) :
    G.IsBestResponse i σ (lowBR G i σ) ∧ G.IsBestResponse i σ (highBR G i σ) ∧
      ∀ s, G.IsBestResponse i σ s → lowBR G i σ ≤ s ∧ s ≤ highBR G i σ := by
  refine ⟨?_, ?_, fun s hs => ⟨?_, ?_⟩⟩
  · exact (Finset.mem_filter.1 (Finset.min'_mem _ (filter_nonempty G i σ))).2
  · exact (Finset.mem_filter.1 (Finset.max'_mem _ (filter_nonempty G i σ))).2
  · exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
  · exact Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)

omit [Fintype ι] [∀ i, Fintype (S i)] [∀ i, OrderBot (S i)] [∀ i, OrderTop (S i)] in
-- Topkis's step on two profiles, from the lemma on chains applied to the chain of the two
-- profiles: the smaller of two best responses answers the smaller profile and the larger one
-- answers the larger profile.
private lemma min_max_isBestResponse (G : StrategicGame ι S)
    (hG : ∀ i (σ τ : ∀ j, S j) (s t : S i), σ ≤ τ → s ≤ t →
      G.payoff i (update σ i t) - G.payoff i (update σ i s) ≤
        G.payoff i (update τ i t) - G.payoff i (update τ i s))
    {i : ι} {σ τ : ∀ j, S j} (hστ : σ ≤ τ) {x y : S i} (hx : G.IsBestResponse i σ x)
    (hy : G.IsBestResponse i τ y) :
    G.IsBestResponse i σ (min x y) ∧ G.IsBestResponse i τ (max x y) := by
  have h := (Cslib.Algorithms.Lean.MarkovDecision.monotone_maximizers
    (f := fun (b : Bool) z => G.payoff i (update (if b then τ else σ) i z)) ?_).1
    false true x y (Bool.false_le _) hx hy
  · exact ⟨h.2, h.1⟩
  · intro b b' z z' hb hz
    cases b <;> cases b'
    · simp
    · have := hG i σ τ z z' hστ hz
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    · exact absurd hb (by decide)
    · simp

omit [Fintype ι] [∀ i, OrderTop (S i)] in
/-- **With increasing differences, a larger profile has a larger smallest best response and a
larger largest best response.** A game has finitely many players; player $i$ chooses an action in a
finite linearly ordered set $S_i$ with a least and a greatest element and receives the real payoff
$u_i$ at each profile. Profiles are compared player by player, and $u_i(\sigma; s)$ is the payoff of
$i$ when the others play as in the profile $\sigma$ and $i$ plays $s$. The payoffs have increasing
differences: $u_i(\sigma; t) - u_i(\sigma; s) \le u_i(\tau; t) - u_i(\tau; s)$ for every player $i$,
all profiles $\sigma \le \tau$ and all actions $s \le t$ of $i$. For profiles $\sigma \le \tau$ and
an action $s$ of player $i$: if $s$ is a best response to $\tau$, the smallest best response to
$\sigma$ is at most $s$; if $s$ is a best response to $\sigma$, then $s$ is at most the largest best
response to $\tau$.

Source: in substance, D. M. Topkis, *Equilibrium points in nonzero-sum n-person submodular games*,
SIAM Journal on Control and Optimization 17 (1979), 773–787; derived here: this statement. -/
theorem le_of_isBestResponse (G : StrategicGame ι S)
    (hG : ∀ i (σ τ : ∀ j, S j) (s t : S i), σ ≤ τ → s ≤ t →
      G.payoff i (update σ i t) - G.payoff i (update σ i s) ≤
        G.payoff i (update τ i t) - G.payoff i (update τ i s))
    {i : ι} {σ τ : ∀ j, S j} (hστ : σ ≤ τ) (s : S i) :
    (G.IsBestResponse i τ s → lowBR G i σ ≤ s) ∧ (G.IsBestResponse i σ s → s ≤ highBR G i τ) := by
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have h := (min_max_isBestResponse G hG hστ (lowBR_highBR G i σ).1 hs).1
    exact ((lowBR_highBR G i σ).2.2 _ h).1.trans (min_le_right _ _)
  · have h := (min_max_isBestResponse G hG hστ hs (lowBR_highBR G i τ).2.1).2
    exact (le_max_left _ _).trans ((lowBR_highBR G i τ).2.2 _ h).2

-- The rank of a profile: the number of actions below each action, summed over the players.
private def rank (σ : ∀ j, S j) : ℕ := ∑ i, (Finset.univ.filter fun y => y < σ i).card

omit [DecidableEq ι] [∀ i, OrderBot (S i)] [∀ i, OrderTop (S i)] in
-- A strictly larger profile has a strictly larger rank.
private lemma rank_lt_rank {σ τ : ∀ j, S j} (h : σ < τ) : rank σ < rank τ := by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
  refine Finset.sum_lt_sum (fun j _ => Finset.card_le_card ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.trans_le (hle j)
  · refine Finset.card_lt_card ⟨fun y hy => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy.trans hi
    · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      simp at this

omit [DecidableEq ι] [∀ i, OrderBot (S i)] [∀ i, OrderTop (S i)] in
-- The rank is at most the sum of the numbers of actions minus one.
private lemma rank_le (σ : ∀ j, S j) : rank σ ≤ ∑ i, (Fintype.card (S i) - 1) := by
  refine Finset.sum_le_sum fun i _ => ?_
  have : (Finset.univ.filter fun y => y < σ i) ⊆ Finset.univ.erase (σ i) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact Finset.mem_erase.2 ⟨hy.ne, Finset.mem_univ _⟩
  refine (Finset.card_le_card this).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

omit [DecidableEq ι] [∀ i, OrderBot (S i)] [∀ i, OrderTop (S i)] in
-- A monotone or antitone sequence of profiles that stays where it stops once is constant from
-- the sum of the numbers of actions minus one on.
private lemma eventually_const (a : ℕ → ∀ j, S j) (ha : Monotone a ∨ Antitone a)
    (hfix : ∀ t, a (t + 1) = a t → a (t + 2) = a (t + 1)) :
    ∀ t ≥ ∑ i, (Fintype.card (S i) - 1), a t = a (∑ i, (Fintype.card (S i) - 1)) := by
  set N := ∑ i, (Fintype.card (S i) - 1)
  have hstop : ∃ t ≤ N, a (t + 1) = a t := by
    by_contra hne
    push Not at hne
    rcases ha with ha | ha
    · have key : ∀ t ≤ N + 1, t ≤ rank (a t) := by
        intro t
        induction t with
        | zero => intro _; exact Nat.zero_le _
        | succ t ih =>
          intro ht
          have hlt : a t < a (t + 1) := lt_of_le_of_ne (ha (Nat.le_succ t)) (hne t (by omega)).symm
          exact (Nat.succ_le_succ (ih (by omega))).trans (rank_lt_rank hlt)
      have := (key (N + 1) le_rfl).trans (rank_le _)
      omega
    · have key : ∀ t ≤ N + 1, rank (a t) + t ≤ N := by
        intro t
        induction t with
        | zero => intro _; simpa using rank_le (a 0)
        | succ t ih =>
          intro ht
          have hlt : a (t + 1) < a t := lt_of_le_of_ne (ha (Nat.le_succ t)) (hne t (by omega))
          have := rank_lt_rank hlt
          have := ih (by omega)
          omega
      have := key (N + 1) le_rfl
      omega
  obtain ⟨t₀, ht₀, hfix₀⟩ := hstop
  have hstep : ∀ k, a (t₀ + k + 1) = a (t₀ + k) := by
    intro k
    induction k with
    | zero => exact hfix₀
    | succ k ih => exact hfix (t₀ + k) ih
  have hconst : ∀ k, a (t₀ + k) = a t₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← add_assoc, hstep k, ih]
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (ht₀.trans ht)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ht₀
  rw [hconst, hm, hconst]

omit [Fintype ι] [∀ i, OrderTop (S i)] in
-- The two maps of simultaneous extreme best responses are monotone.
private lemma monotone_low_high (G : StrategicGame ι S)
    (hG : ∀ i (σ τ : ∀ j, S j) (s t : S i), σ ≤ τ → s ≤ t →
      G.payoff i (update σ i t) - G.payoff i (update σ i s) ≤
        G.payoff i (update τ i t) - G.payoff i (update τ i s)) :
    Monotone (fun σ i => lowBR G i σ) ∧ Monotone (fun σ i => highBR G i σ) :=
  ⟨fun _ _ h i => (le_of_isBestResponse G hG h _).1 (lowBR_highBR G i _).1,
    fun _ _ h i => (le_of_isBestResponse G hG h _).2 (lowBR_highBR G i _).2.1⟩

/-- **With increasing differences, simultaneous smallest best responses from the lowest profile
rise to the smallest pure Nash equilibrium within $N = \sum_i (|S_i| - 1)$ rounds, and simultaneous
largest best responses from the highest profile fall to the largest.** A game has finitely many
players; player $i$ chooses an action in a finite linearly ordered set $S_i$ with a least and a
greatest element and receives the real payoff $u_i$ at each profile. Profiles are compared player by
player, and $u_i(\sigma; s)$ is the payoff of $i$ when the others play as in the profile $\sigma$
and $i$ plays $s$. The payoffs have increasing differences:
$u_i(\sigma; t) - u_i(\sigma; s) \le u_i(\tau; t) - u_i(\tau; s)$ for every player $i$, all profiles
$\sigma \le \tau$ and all actions $s \le t$ of $i$. Let $L(\sigma)$ be the profile of the smallest
best responses to $\sigma$, $H(\sigma)$ the profile of the largest ones, and
$N = \sum_i (|S_i| - 1)$. The profiles $L^t(\bot)$ rise and the profiles $H^t(\top)$ fall with $t$,
both are constant from $t = N$ on, $L^N(\bot)$ and $H^N(\top)$ are pure Nash equilibria, and every
pure Nash equilibrium $\sigma$ satisfies $L^N(\bot) \le \sigma \le H^N(\top)$.

Source: in substance, D. M. Topkis, *Equilibrium points in nonzero-sum n-person submodular games*,
SIAM Journal on Control and Optimization 17 (1979), 773–787 and P. Milgrom and J. Roberts,
*Rationalizability, learning, and equilibrium in games with strategic complementarities*,
Econometrica 58 (1990), 1255–1277; derived here: the bound $N$ on the number of rounds. -/
theorem lowPath_highPath (G : StrategicGame ι S)
    (hG : ∀ i (σ τ : ∀ j, S j) (s t : S i), σ ≤ τ → s ≤ t →
      G.payoff i (update σ i t) - G.payoff i (update σ i s) ≤
        G.payoff i (update τ i t) - G.payoff i (update τ i s)) :
    Monotone (fun t => (fun σ i => lowBR G i σ)^[t] ⊥) ∧
      Antitone (fun t => (fun σ i => highBR G i σ)^[t] ⊤) ∧
      (∀ t ≥ ∑ i, (Fintype.card (S i) - 1),
        (fun σ i => lowBR G i σ)^[t] ⊥ =
          (fun σ i => lowBR G i σ)^[∑ i, (Fintype.card (S i) - 1)] ⊥ ∧
        (fun σ i => highBR G i σ)^[t] ⊤ =
          (fun σ i => highBR G i σ)^[∑ i, (Fintype.card (S i) - 1)] ⊤) ∧
      G.IsNash ((fun σ i => lowBR G i σ)^[∑ i, (Fintype.card (S i) - 1)] ⊥) ∧
      G.IsNash ((fun σ i => highBR G i σ)^[∑ i, (Fintype.card (S i) - 1)] ⊤) ∧
      ∀ σ, G.IsNash σ → (fun σ i => lowBR G i σ)^[∑ i, (Fintype.card (S i) - 1)] ⊥ ≤ σ ∧
        σ ≤ (fun σ i => highBR G i σ)^[∑ i, (Fintype.card (S i) - 1)] ⊤ := by
  set N := ∑ i, (Fintype.card (S i) - 1)
  set L : (∀ j, S j) → ∀ j, S j := fun σ i => lowBR G i σ with hL
  set H : (∀ j, S j) → ∀ j, S j := fun σ i => highBR G i σ with hH
  obtain ⟨hLm, hHm⟩ := monotone_low_high G hG
  have hLmono : Monotone (fun t => L^[t] ⊥) := hLm.monotone_iterate_of_le_map bot_le
  have hHanti : Antitone (fun t => H^[t] ⊤) := hHm.antitone_iterate_of_map_le le_top
  have hLc := eventually_const (fun t => L^[t] ⊥) (Or.inl hLmono) fun t h => by
    simp only [iterate_succ_apply'] at h ⊢
    rw [h, h]
  have hHc := eventually_const (fun t => H^[t] ⊤) (Or.inr hHanti) fun t h => by
    simp only [iterate_succ_apply'] at h ⊢
    rw [h, h]
  have hLfix : L (L^[N] ⊥) = L^[N] ⊥ := by
    rw [← iterate_succ_apply' L N]; exact hLc (N + 1) (Nat.le_succ N)
  have hHfix : H (H^[N] ⊤) = H^[N] ⊤ := by
    rw [← iterate_succ_apply' H N]; exact hHc (N + 1) (Nat.le_succ N)
  refine ⟨hLmono, hHanti, fun t ht => ⟨hLc t ht, hHc t ht⟩, fun i => ?_, fun i => ?_,
    fun σ hσ => ⟨?_, ?_⟩⟩
  · have h := (lowBR_highBR G i (L^[N] ⊥)).1
    rwa [show lowBR G i (L^[N] ⊥) = (L^[N] ⊥) i from congrFun hLfix i] at h
  · have h := (lowBR_highBR G i (H^[N] ⊤)).2.1
    rwa [show highBR G i (H^[N] ⊤) = (H^[N] ⊤) i from congrFun hHfix i] at h
  · suffices ∀ t, L^[t] ⊥ ≤ σ from this N
    intro t
    induction t with
    | zero => exact bot_le
    | succ t ih =>
      rw [iterate_succ_apply']
      exact fun i => (le_of_isBestResponse G hG ih (σ i)).1 (hσ i)
  · suffices ∀ t, σ ≤ H^[t] ⊤ from this N
    intro t
    induction t with
    | zero => exact le_top
    | succ t ih =>
      rw [iterate_succ_apply']
      exact fun i => (le_of_isBestResponse G hG ih (σ i)).2 (hσ i)

/-- **With increasing differences, every sequence of simultaneous best responses lies between the
smallest and the largest pure Nash equilibria from round $N$ on.** A game has finitely many players;
player $i$ chooses an action in a finite linearly ordered set $S_i$ with a least and a greatest
element and receives the real payoff $u_i$ at each profile. Profiles are compared player by player,
and $u_i(\sigma; s)$ is the payoff of $i$ when the others play as in the profile $\sigma$ and $i$
plays $s$. The payoffs have increasing differences:
$u_i(\sigma; t) - u_i(\sigma; s) \le u_i(\tau; t) - u_i(\tau; s)$ for every player $i$, all profiles
$\sigma \le \tau$ and all actions $s \le t$ of $i$. Let $L(\sigma)$ be the profile of the smallest
best responses to $\sigma$, $H(\sigma)$ the profile of the largest ones, and
$N = \sum_i (|S_i| - 1)$. For every sequence of profiles $a_0, a_1, \dots$ in which $a_{t+1}(i)$ is
a best response of player $i$ to $a_t$ for every $t$ and every $i$, from any start $a_0$ and with
any choice among the best responses, $L^N(\bot) \le a_t \le H^N(\top)$ for every $t \ge N$.

Source: in substance, P. Milgrom and J. Roberts, *Rationalizability, learning, and equilibrium in
games with strategic complementarities*, Econometrica 58 (1990), 1255–1277; derived here: the bound
$N$ on the number of rounds. -/
theorem le_path_le (G : StrategicGame ι S)
    (hG : ∀ i (σ τ : ∀ j, S j) (s t : S i), σ ≤ τ → s ≤ t →
      G.payoff i (update σ i t) - G.payoff i (update σ i s) ≤
        G.payoff i (update τ i t) - G.payoff i (update τ i s))
    (a : ℕ → ∀ j, S j) (ha : ∀ t i, G.IsBestResponse i (a t) (a (t + 1) i)) :
    ∀ t ≥ ∑ i, (Fintype.card (S i) - 1),
      (fun σ i => lowBR G i σ)^[∑ i, (Fintype.card (S i) - 1)] ⊥ ≤ a t ∧
        a t ≤ (fun σ i => highBR G i σ)^[∑ i, (Fintype.card (S i) - 1)] ⊤ := by
  have key : ∀ k t, k ≤ t →
      (fun σ i => lowBR G i σ)^[k] ⊥ ≤ a t ∧ a t ≤ (fun σ i => highBR G i σ)^[k] ⊤ := by
    intro k
    induction k with
    | zero => exact fun t _ => ⟨bot_le, le_top⟩
    | succ k ih =>
      intro t ht
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      obtain ⟨h1, h2⟩ := ih t' (by omega)
      rw [iterate_succ_apply', iterate_succ_apply']
      exact ⟨fun i => (le_of_isBestResponse G hG h1 _).1 (ha t' i),
        fun i => (le_of_isBestResponse G hG h2 _).2 (ha t' i)⟩
  exact fun t ht => key _ t ht

/-- **With increasing differences and a unique pure Nash equilibrium, every sequence of
simultaneous best responses reaches it within $N$ rounds.** A game has finitely many players; player
$i$ chooses an action in a finite linearly ordered set $S_i$ with a least and a greatest element and
receives the real payoff $u_i$ at each profile. Profiles are compared player by player, and
$u_i(\sigma; s)$ is the payoff of $i$ when the others play as in the profile $\sigma$ and $i$ plays
$s$. The payoffs have increasing differences:
$u_i(\sigma; t) - u_i(\sigma; s) \le u_i(\tau; t) - u_i(\tau; s)$ for every player $i$, all profiles
$\sigma \le \tau$ and all actions $s \le t$ of $i$. Let $N = \sum_i (|S_i| - 1)$. If every pure Nash
equilibrium equals the profile $\sigma$, then every sequence of profiles $a_0, a_1, \dots$ in which
$a_{t+1}(i)$ is a best response of player $i$ to $a_t$ for every $t$ and every $i$ satisfies
$a_t = \sigma$ for every $t \ge N$.

Source: in substance, P. Milgrom and J. Roberts, *Rationalizability, learning, and equilibrium in
games with strategic complementarities*, Econometrica 58 (1990), 1255–1277; derived here: the bound
$N$ on the number of rounds. -/
theorem path_eq_of_unique (G : StrategicGame ι S)
    (hG : ∀ i (σ τ : ∀ j, S j) (s t : S i), σ ≤ τ → s ≤ t →
      G.payoff i (update σ i t) - G.payoff i (update σ i s) ≤
        G.payoff i (update τ i t) - G.payoff i (update τ i s))
    {σ : ∀ j, S j} (huniq : ∀ τ, G.IsNash τ → τ = σ)
    (a : ℕ → ∀ j, S j) (ha : ∀ t i, G.IsBestResponse i (a t) (a (t + 1) i)) :
    ∀ t ≥ ∑ i, (Fintype.card (S i) - 1), a t = σ := by
  obtain ⟨-, -, -, hLn, hHn, -⟩ := lowPath_highPath G hG
  intro t ht
  obtain ⟨h1, h2⟩ := le_path_le G hG a ha t ht
  rw [huniq _ hLn] at h1
  rw [huniq _ hHn] at h2
  exact le_antisymm h2 h1

end Cslib.GameTheory.StrategicComplements
