/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FiniteRepetition
public import MathlibExt.GameTheory.PrisonersDilemmaStageGame

/-!
# The finitely repeated prisoner's dilemma

The symmetric two-player prisoner's dilemma stage game `EvolutionaryGame.symmetricGame g.stage`
(`MathlibExt.GameTheory.PrisonersDilemmaStageGame`, on `Fin 2` players with actions `true` =
cooperate and `false` = defect) is repeated for `N` rounds with perfect public monitoring
(`MathlibExt.GameTheory.FiniteRepetition`). Assume that defecting pays strictly more against either
action of the opponent (`R < T` and `S < P`), so that mutual defection is the unique pure Nash
equilibrium of the stage game. Then every subgame-perfect equilibrium defects after every
nonterminal history, reached or not, including histories in which both players have cooperated, and
a subgame-perfect equilibrium exists for every `N`. With `N = 0` there is no decision, so every
profile is vacuously subgame perfect; this needs no hypothesis on the payoffs. The concrete payoffs
`(T, R, P, S) = (5, 3, 1, 0)` are `Payoffs.classic`.

## Main results

* `RepeatedPrisonersDilemma.Payoffs.finite_isSubgamePerfect_iff`: if `R < T` and `S < P`, then for
  every horizon `N` a profile is subgame perfect exactly when both players defect after every
  nonterminal history.
* `RepeatedPrisonersDilemma.Payoffs.finite_exists_isSubgamePerfect`: if `R < T` and `S < P`, a
  subgame-perfect equilibrium (always defect) exists for every horizon.
* `RepeatedPrisonersDilemma.Payoffs.finite_subgame_isNash_iff_of_length_succ`: if `R < T` and
  `S < P`, then in the last round, after any history, Nash equilibrium of the subgame means both
  players defect there.
* `RepeatedPrisonersDilemma.Payoffs.finite_isSubgamePerfect_zero`: with horizon zero every profile
  is subgame perfect, for any payoffs.
* `RepeatedPrisonersDilemma.Payoffs.classic_isSubgamePerfect_iff` and
  `RepeatedPrisonersDilemma.Payoffs.classic_exists_isSubgamePerfect`: the characterization and
  existence for `(T, R, P, S) = (5, 3, 1, 0)`, where both hypotheses hold.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Section 8.2 and
  Section 8.10 (finitely repeated games; the finitely repeated prisoner's dilemma).
* M. Yildiz, *14.12 Game Theory*, MIT, Fall 2012, Chapter 12, Section 12.1.
-/

@[expose] public section

namespace MathlibExt.GameTheory.RepeatedPrisonersDilemma

open EvolutionaryGame FiniteRepetition

namespace Payoffs

/-- **Finitely repeated prisoner's dilemma.** If `R < T` and `S < P`, then for every horizon `N`
a profile of the `N`-round repetition of `symmetricGame g.stage` is subgame perfect exactly when
both players defect after every nonterminal history. -/
theorem finite_isSubgamePerfect_iff (g : Payoffs) (hRT : g.reward < g.temptation)
    (hSP : g.sucker < g.punishment) (N : ℕ) (σ : Profile fun _ : Fin 2 => Bool) :
    IsSubgamePerfect (symmetricGame g.stage) N σ ↔
      ∀ h : History (fun _ : Fin 2 => Bool), h.length < N → ∀ i, σ i h = false := by
  have ha : (symmetricGame g.stage).IsNash fun _ => false :=
    (g.symmetricGame_stage_isNash_iff hRT hSP _).2 rfl
  rw [isSubgamePerfect_iff_play_eq_of_unique ha
    (fun b hb => (g.symmetricGame_stage_isNash_iff hRT hSP b).1 hb)]
  constructor
  · intro H h hlen i
    exact congrFun (H h hlen) i
  · intro H h hlen
    funext i
    exact H h hlen i

/-- **Every subgame-perfect equilibrium defects at every nonterminal history**: if `R < T` and
`S < P`, this holds whether or not the history is reached and whatever was played before. -/
theorem finite_defects_of_isSubgamePerfect (g : Payoffs) (hRT : g.reward < g.temptation)
    (hSP : g.sucker < g.punishment) {N : ℕ} {σ : Profile fun _ : Fin 2 => Bool}
    (hσ : IsSubgamePerfect (symmetricGame g.stage) N σ) {h : History (fun _ : Fin 2 => Bool)}
    (hlen : h.length < N) (i : Fin 2) : σ i h = false :=
  (g.finite_isSubgamePerfect_iff hRT hSP N σ).1 hσ h hlen i

/-- **Existence.** If `R < T` and `S < P`, then for every horizon `N`, always defecting is a
subgame-perfect equilibrium of the `N`-round repetition. -/
theorem finite_alwaysDefect_isSubgamePerfect (g : Payoffs) (hRT : g.reward < g.temptation)
    (hSP : g.sucker < g.punishment) (N : ℕ) :
    IsSubgamePerfect (symmetricGame g.stage) N (fun _ _ => false) :=
  (g.finite_isSubgamePerfect_iff hRT hSP N _).2 fun _ _ _ => rfl

/-- **Existence.** If `R < T` and `S < P`, then for every horizon `N`, the `N`-round repetition
has a subgame-perfect equilibrium. -/
theorem finite_exists_isSubgamePerfect (g : Payoffs) (hRT : g.reward < g.temptation)
    (hSP : g.sucker < g.punishment) (N : ℕ) :
    ∃ σ : Profile (fun _ : Fin 2 => Bool), IsSubgamePerfect (symmetricGame g.stage) N σ :=
  ⟨_, g.finite_alwaysDefect_isSubgamePerfect hRT hSP N⟩

/-- **The last round at an arbitrary history.** If `R < T` and `S < P`, then with exactly one round
left after `h`, a profile is a Nash equilibrium of the subgame after `h` exactly when both players
defect at `h`. -/
theorem finite_subgame_isNash_iff_of_length_succ (g : Payoffs) (hRT : g.reward < g.temptation)
    (hSP : g.sucker < g.punishment) {N : ℕ} {h : History (fun _ : Fin 2 => Bool)}
    (hN : h.length + 1 = N) (σ : Profile fun _ : Fin 2 => Bool) :
    (subgame (symmetricGame g.stage) N h).IsNash σ ↔ ∀ i, σ i h = false := by
  rw [subgame_isNash_iff_of_length_succ hN, g.symmetricGame_stage_isNash_iff hRT hSP]
  constructor
  · intro H i
    exact congrFun H i
  · intro H
    funext i
    exact H i

/-- **Zero horizon.** For any payoffs, with no rounds there is no decision, so every profile,
including one that always cooperates, is subgame perfect. -/
theorem finite_isSubgamePerfect_zero (g : Payoffs) (σ : Profile fun _ : Fin 2 => Bool) :
    IsSubgamePerfect (symmetricGame g.stage) 0 σ :=
  isSubgamePerfect_zero σ

/-- **The finitely repeated prisoner's dilemma `(5, 3, 1, 0)`.** For every horizon `N`, a profile
is subgame perfect exactly when both players defect after every nonterminal history. -/
theorem classic_isSubgamePerfect_iff (N : ℕ) (σ : Profile fun _ : Fin 2 => Bool) :
    IsSubgamePerfect (symmetricGame classic.stage) N σ ↔
      ∀ h : History (fun _ : Fin 2 => Bool), h.length < N → ∀ i, σ i h = false :=
  classic.finite_isSubgamePerfect_iff classic_reward_lt_temptation classic_sucker_lt_punishment N σ

/-- For `(5, 3, 1, 0)` and every horizon `N`, a subgame-perfect equilibrium exists. -/
theorem classic_exists_isSubgamePerfect (N : ℕ) :
    ∃ σ : Profile (fun _ : Fin 2 => Bool), IsSubgamePerfect (symmetricGame classic.stage) N σ :=
  classic.finite_exists_isSubgamePerfect classic_reward_lt_temptation
    classic_sucker_lt_punishment N

/-- For `(5, 3, 1, 0)`, every subgame-perfect equilibrium of the `N`-round repetition defects
after every nonterminal history. -/
theorem classic_defects_of_isSubgamePerfect {N : ℕ} {σ : Profile fun _ : Fin 2 => Bool}
    (hσ : IsSubgamePerfect (symmetricGame classic.stage) N σ)
    {h : History (fun _ : Fin 2 => Bool)} (hlen : h.length < N) (i : Fin 2) :
    σ i h = false :=
  (classic_isSubgamePerfect_iff N σ).1 hσ h hlen i

end Payoffs

end MathlibExt.GameTheory.RepeatedPrisonersDilemma
