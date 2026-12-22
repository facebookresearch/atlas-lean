/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MixedNashExistence
public import MathlibExt.GameTheory.PotentialGame
import MathlibExt.GameTheory.MixedNashRationalizability

/-!
# Strictly dominated actions in pure and mixed Nash equilibria

A game has players `ι`, a type `S j` of actions for each player `j` and real payoffs `u j s` at the
action profiles `s : ∀ j, S j`; `Function.update s i c` is `s` with player `i`'s action replaced by
`c`. An action `a` of player `i` is strictly dominated by an action `b` of `i` when `b` pays `i`
strictly more than `a` against every profile of the others. No pure Nash equilibrium of the game
with costs `-u j` has player `i` playing such an action. In a finite game, an action `a` of player
`i` that a mixed strategy `q` of `i` strictly dominates (the `q`-weighted payoff of `i` beats the
payoff of `a` against every profile of the others) has probability zero in every mixed Nash
equilibrium. Weak dominance does not exclude an action: in the two-player game in which both
players get `1` at `(T, L)` and `0` at the other three profiles, `(B, R)` is a pure Nash
equilibrium although `B` is weakly dominated by `T` and `R` by `L`.

## Main results

* `dominatedActions_nashEquilibria`: the three statements above.

## Implementation notes

The pure statement is `PotentialGame.IsPureNash.ne_of_strictlyDominated`, in cost form and for
arbitrary action types. The mixed statement is
`MixedNashExistence.IsMixedNash.weights_eq_zero_of_strictlyDominated`: an action played with
positive probability in a mixed Nash equilibrium is a best reply to the joint belief that the
opponents' mixed strategies induce
(`StrategicGame.isBestResponseToBelief_productBelief_of_isMixedNash`), and a strictly dominated
action is a best reply to no belief
(`StrategicGame.not_isBestResponseToBelief_of_isStrictlyDominatedByMixed`).
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Convexity

-- A pure Nash equilibrium for the costs `cost` never has player `i` play an action `a` whose cost
-- is strictly larger than that of another action `b` of `i` against every profile of the others.
theorem PotentialGame.IsPureNash.ne_of_strictlyDominated {ι : Type*} [DecidableEq ι]
    {S : ι → Type*} {cost : ι → (∀ j, S j) → ℝ} {s : ∀ j, S j}
    (hs : PotentialGame.IsPureNash cost s) {i : ι} {a b : S i}
    (hdom : ∀ t : ∀ j, S j, cost i (Function.update t i b) < cost i (Function.update t i a)) :
    s i ≠ a := by
  rintro rfl
  have h := hdom s
  rw [Function.update_eq_self] at h
  exact ((hs i b).trans_lt h).false

-- In a finite game, an action `a` of player `i` whose payoff is strictly below the `q`-weighted
-- payoff of `i` against every profile of the others has probability zero in every mixed Nash
-- equilibrium for the payoffs `u`.
theorem MixedNashExistence.IsMixedNash.weights_eq_zero_of_strictlyDominated {ι : Type*}
    [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ j, Fintype (S j)]
    {u : ι → (∀ j, S j) → ℝ} {σ : ∀ j, StdSimplex ℝ (S j)}
    (hσ : MixedNashExistence.IsMixedNash u σ) {i : ι} {a : S i} (q : StdSimplex ℝ (S i))
    (hdom : ∀ s : ∀ j, S j,
      u i (Function.update s i a) < ∑ b, q.weights b * u i (Function.update s i b)) :
    (σ i).weights a = 0 := by
  by_contra ha
  have hdom' : StrategicGame.IsStrictlyDominatedByMixed ⟨u, fun j ↦ (σ j).nonempty⟩ i a q :=
    fun s _ ↦ by simpa only [mul_neg, Finset.sum_neg_distrib, neg_lt_neg_iff] using hdom s
  exact StrategicGame.not_isBestResponseToBelief_of_isStrictlyDominatedByMixed _ hdom'
    (fun _ _ _ ↦ Set.mem_univ _)
    (StrategicGame.isBestResponseToBelief_productBelief_of_isMixedNash _ hσ ha)

/-- **Dominated actions in pure and mixed Nash equilibria.** Let $I$ be a type of players with
decidable equality, let $S_j$ be the type of actions of player $j \in I$, and let
$u_j(s) \in \mathbb{R}$ be the payoff of player $j$ at the action profile $s = (s_k)_{k \in I}$,
$s_k \in S_k$. For a player $i$, an action $c \in S_i$ and a profile $s$, write $(c, s_{-i})$ for
the profile $s$ with the action of player $i$ replaced by $c$.

1. Let $i \in I$ and $a, b \in S_i$ with $u_i(a, s_{-i}) < u_i(b, s_{-i})$ for every profile $s$.
   Then $s_i \ne a$ for every pure Nash equilibrium $s$ of the game with costs $-u_j$, that is,
   for every profile $s$ with $-u_j(s) \le -u_j(c, s_{-j})$ for every player $j$ and every
   $c \in S_j$. Here $I$ and the $S_j$ may be infinite; when some $S_j$ is empty there is no
   profile, and the statement holds vacuously.
2. Let $I$ and every $S_j$ be finite, let $i \in I$, $a \in S_i$, and let $q$ be a probability
   vector on $S_i$ with $u_i(a, s_{-i}) < \sum_{b \in S_i} q(b)\, u_i(b, s_{-i})$ for every
   profile $s$. Then $\sigma_i(a) = 0$ for every mixed Nash equilibrium $\sigma$, that is, for
   every family of probability vectors $\sigma_j$ on $S_j$ such that no player $j$ raises its
   expected payoff $\sum_{s} \big(\prod_{k \in I} \sigma_k(s_k)\big)\, u_j(s)$, the sum over all
   profiles $s$, by replacing $\sigma_j$ with another probability vector on $S_j$. When some
   $S_j$ is empty there is no such family, and the statement holds vacuously.
3. In the game with the two players $0$ and $1$, each with the two actions $0$ and $1$, in which
   both players get payoff $1$ at the profile $(0, 0)$ and payoff $0$ at the three other
   profiles, the profile $(1, 1)$ is a pure Nash equilibrium of the game with costs $-u_j$, and
   for each player $j$ the action $1$ is weakly dominated by the action $0$:
   $u_j(1, s_{-j}) \le u_j(0, s_{-j})$ for every profile $s$, with strict inequality for at least
   one profile $s$. With $T$ and $B$ for the actions $0$ and $1$ of player $0$ and $L$ and $R$
   for those of player $1$, both players get $1$ at $(T, L)$ and $0$ elsewhere, and $(B, R)$ is a
   pure Nash equilibrium although $B$ and $R$ are weakly dominated.

Source: derived here. -/
theorem dominatedActions_nashEquilibria :
    (∀ {ι : Type*} [DecidableEq ι] {S : ι → Type*} (u : ι → (∀ j, S j) → ℝ) (i : ι) (a b : S i),
      (∀ s : ∀ j, S j, u i (Function.update s i a) < u i (Function.update s i b)) →
      ∀ s : ∀ j, S j, PotentialGame.IsPureNash (fun j t ↦ -u j t) s → s i ≠ a) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ j, Fintype (S j)]
      (u : ι → (∀ j, S j) → ℝ) (i : ι) (a : S i) (q : StdSimplex ℝ (S i)),
      (∀ s : ∀ j, S j,
        u i (Function.update s i a) < ∑ b, q.weights b * u i (Function.update s i b)) →
      ∀ σ : ∀ j, StdSimplex ℝ (S j), MixedNashExistence.IsMixedNash u σ →
        (σ i).weights a = 0) ∧
    (let u : Fin 2 → (Fin 2 → Fin 2) → ℝ := fun _ s ↦ if s 0 = 0 ∧ s 1 = 0 then 1 else 0
     PotentialGame.IsPureNash (fun j s ↦ -u j s) (fun _ ↦ 1) ∧
       ∀ j : Fin 2,
         (∀ s : Fin 2 → Fin 2, u j (Function.update s j 1) ≤ u j (Function.update s j 0)) ∧
           ∃ s : Fin 2 → Fin 2, u j (Function.update s j 1) < u j (Function.update s j 0)) := by
  refine ⟨fun u i a b hdom s hs ↦ hs.ne_of_strictlyDominated fun t ↦ neg_lt_neg (hdom t),
    fun u i a q hdom σ hσ ↦ hσ.weights_eq_zero_of_strictlyDominated q hdom, ?_⟩
  intro u
  refine ⟨fun j c ↦ ?_, fun j ↦ ⟨fun s ↦ ?_, fun _ ↦ 0, ?_⟩⟩
  · fin_cases j <;> fin_cases c <;> simp [u]
  · have h1 : u j (Function.update s j 1) = 0 := by fin_cases j <;> simp [u]
    rw [h1]
    simp only [u]
    positivity
  · fin_cases j <;> simp [u]

end MathlibExt.GameTheory
