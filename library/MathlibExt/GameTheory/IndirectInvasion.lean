/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.EvolutionaryGame
public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Logic.Relation

/-!
# Neutral stability and indirect invasions in symmetric games

In a symmetric two-player game with strategy set `X`, write `E a b` for the payoff of the
strategy `a` against the strategy `b`. In a large population playing the resident strategy `s`,
a mutant `t` is unable to invade when `E t s < E s s`, or `E t s = E s s` and `E t t < E s t`;
it is a neutral mutant when `E t s = E s s` and `E t t = E s t`; and it can invade when
`E s s < E t s`, or `E t s = E s s` and `E s t < E t t`. Exactly one of the three holds.

The resident `s` is a Nash equilibrium of the symmetric game when no strategy earns more against
`s` than `s` itself; it is neutrally stable when every mutant is unable to invade or is neutral;
and it is robust against indirect invasions when it is neutrally stable and no strategy can invade
a strategy that a chain of neutral mutants leads to from `s`. An evolutionarily stable strategy
(`EvolutionaryGame.IsEvolutionarilyStable`) is robust against indirect invasions, a robust
strategy is neutrally stable, and a neutrally stable strategy is a Nash equilibrium.

## Definitions

* `EvolutionaryGame.symmetricGame E`: the symmetric two-player strategic game of `E`.
* `EvolutionaryGame.UnableToInvade E s t`, `EvolutionaryGame.IsNeutralMutant E s t`,
  `EvolutionaryGame.CanInvade E s t`: how the mutant `t` fares against the resident `s`.
* `EvolutionaryGame.IsNeutrallyStable E s`: `s` is a neutrally stable strategy.
* `EvolutionaryGame.IsRobustAgainstIndirectInvasions E s`: `s` is robust against indirect
  invasions.

## Main results

* `EvolutionaryGame.symmetricGame_isNash_iff`: `s` played by both players is a Nash equilibrium
  of `symmetricGame E` exactly when `E t s ≤ E s s` for every strategy `t`.
* `EvolutionaryGame.IsEvolutionarilyStable.isRobustAgainstIndirectInvasions`,
  `EvolutionaryGame.IsRobustAgainstIndirectInvasions.isNeutrallyStable`,
  `EvolutionaryGame.IsNeutrallyStable.isNash`: the inclusions among the four notions.

## Implementation notes

`unableToInvade_or_isNeutralMutant_or_canInvade` and the lemmas after it record that exactly one
of the three relations between a resident and a mutant holds. The chains of neutral mutants are
`Relation.ReflTransGen (IsNeutralMutant E)`, so the chain of length zero is allowed: no strategy
can invade a robust strategy itself. `not_isEvolutionarilyStable_of_isNeutralMutant` and
`not_isRobustAgainstIndirectInvasions_of_isNeutralMutant` give the two ways in which a neutral
mutant refutes stability.

## References

* J. García and M. van Veelen, "No Strategy Can Win in the Repeated Prisoner's Dilemma: Linking
  Game Theory and Computer Simulations", Frontiers in Robotics and AI 5 (2018) 102, Section 2.2
  (the Nash equilibrium, ESS, NSS and RAII, and Figure 1), Sections 3.1 and 3.3, Eq. (1) (one
  set of strategies for both players, and the payoff of one strategy against another) and
  Section 5.1 (the sets `SW(P)`, `SE(P)` and `SB(P)` of worse, equal and better performers
  against `P`, and the sequences that make an indirect invasion);
  <https://doi.org/10.3389/frobt.2018.00102>.
-/

@[expose] public section

namespace MathlibExt.GameTheory.EvolutionaryGame

variable {X : Type*}

/-- **Symmetric two-player game of a payoff function.** For a nonempty strategy set `X` and a
payoff function `E`, where `E a b` is the payoff of the strategy `a` against the strategy `b`,
`symmetricGame E` is the two-player strategic game in which both players choose a strategy of
`X`, player `0` receives `E (σ 0) (σ 1)` and player `1` receives `E (σ 1) (σ 0)`.

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 3.1 (the two
players of the repeated game choose from one set of strategies), Section 3.3, Eq. (1), and
Section 5.1 (the payoffs `Π(S, T)` and `U(Q, P)` of one strategy against another); the two-player
strategic game built from such a payoff is standard and derived here. -/
def symmetricGame (E : X → X → ℝ) [Nonempty X] : StrategicGame (Fin 2) fun _ => X where
  payoff i σ := if i = 0 then E (σ 0) (σ 1) else E (σ 1) (σ 0)
  strategy_nonempty _ := inferInstance

/-- **Symmetric Nash equilibria of a symmetric game.** Both players playing `s` is a Nash
equilibrium of `symmetricGame E` exactly when no strategy `t` earns more against `s` than `s`
itself: `E t s ≤ E s s` for every `t`.

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 2.2 (a Nash
equilibrium is a profile from which no unilateral deviation is profitable); the reduction to one
inequality for a symmetric profile is derived here. -/
theorem symmetricGame_isNash_iff [Nonempty X] (E : X → X → ℝ) (s : X) :
    (symmetricGame E).IsNash (fun _ => s) ↔ ∀ t, E t s ≤ E s s := by
  rw [StrategicGame.isNash_iff_update_le, Fin.forall_fin_two]
  simp [symmetricGame]

/-- **Mutant unable to invade in a symmetric game.** In the symmetric two-player game in which
`E a b` is the payoff of the strategy `a` against the strategy `b`, the mutant `t` is unable to
invade the resident `s` when it earns strictly less than `s` against `s`, `E t s < E s s`, or
earns as much as `s` against `s` and strictly less than `s` against `t`, `E t s = E s s` and
`E t t < E s t`.

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 5.1, the set
`SW(s)` of worse performers against `s`. -/
def UnableToInvade (E : X → X → ℝ) (s t : X) : Prop :=
  E t s < E s s ∨ (E t s = E s s ∧ E t t < E s t)

/-- **Neutral mutant in a symmetric game.** In the symmetric two-player game in which `E a b` is
the payoff of the strategy `a` against the strategy `b`, the mutant `t` is a neutral mutant of
the resident `s` when it earns as much as `s` against `s` and as much as `s` against `t`:
`E t s = E s s` and `E t t = E s t`.

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 5.1, the set
`SE(s)` of equal performers against `s`; Section 2.2 calls such strategies neutral mutants. -/
def IsNeutralMutant (E : X → X → ℝ) (s t : X) : Prop :=
  E t s = E s s ∧ E t t = E s t

/-- **Mutant able to invade in a symmetric game.** In the symmetric two-player game in which
`E a b` is the payoff of the strategy `a` against the strategy `b`, the mutant `t` can invade the
resident `s` when it earns strictly more than `s` against `s`, `E s s < E t s`, or earns as much
as `s` against `s` and strictly more than `s` against `t`, `E t s = E s s` and `E s t < E t t`.

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 5.1, the set
`SB(s)` of better performers against `s`. -/
def CanInvade (E : X → X → ℝ) (s t : X) : Prop :=
  E s s < E t s ∨ (E t s = E s s ∧ E s t < E t t)

/-- **Neutrally stable strategy of a symmetric game.** In the symmetric two-player game in which
`E a b` is the payoff of the strategy `a` against the strategy `b`, the strategy `s` is neutrally
stable when every strategy `t` is unable to invade `s` (`UnableToInvade E s t`) or is a neutral
mutant of `s` (`IsNeutralMutant E s t`).

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 2.2 (a
neutrally stable strategy performs at least as well as any mutant that arises in small enough
fractions, after Maynard Smith 1982); its statement through `UnableToInvade` and `IsNeutralMutant`
is derived here. -/
def IsNeutrallyStable (E : X → X → ℝ) (s : X) : Prop :=
  ∀ t, UnableToInvade E s t ∨ IsNeutralMutant E s t

/-- **Robustness against indirect invasions in a symmetric game.** In the symmetric two-player
game in which `E a b` is the payoff of the strategy `a` against the strategy `b`, the strategy `s`
is robust against indirect invasions when it is neutrally stable and no strategy can invade
(`CanInvade`) any strategy `s'` reached from `s` by a finite chain `s = s₀, s₁, …, sₙ = s'`,
`n ≥ 0`, in which each `sᵢ₊₁` is a neutral mutant of `sᵢ` (`IsNeutralMutant`).

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 2.2 (a
neutrally stable strategy that resists indirect invasions, in which neutral mutants open the door to
strategies that could not invade by themselves, is robust against indirect invasions, after
van Veelen 2012) and Section 5.1 (an indirect invasion is a chain of strategies, each in `SE` of the
one before, followed by one in `SB` of the last); chains of length `0` are included here. -/
def IsRobustAgainstIndirectInvasions (E : X → X → ℝ) (s : X) : Prop :=
  IsNeutrallyStable E s ∧
    ∀ s', Relation.ReflTransGen (IsNeutralMutant E) s s' → ∀ t, ¬ CanInvade E s' t

variable {E : X → X → ℝ} {s t : X}

/- Every strategy is a neutral mutant of itself. -/
theorem isNeutralMutant_refl (E : X → X → ℝ) (s : X) : IsNeutralMutant E s s :=
  ⟨rfl, rfl⟩

/- No strategy can invade itself. -/
theorem not_canInvade_self (E : X → X → ℝ) (s : X) : ¬ CanInvade E s s := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

/- A mutant is unable to invade, is neutral, or can invade. -/
theorem unableToInvade_or_isNeutralMutant_or_canInvade (E : X → X → ℝ) (s t : X) :
    UnableToInvade E s t ∨ IsNeutralMutant E s t ∨ CanInvade E s t := by
  rcases lt_trichotomy (E t s) (E s s) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (E t t) (E s t) with h' | h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inl ⟨h, h'⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h, h'⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/- A mutant unable to invade is not neutral. -/
theorem UnableToInvade.not_isNeutralMutant (h : UnableToInvade E s t) :
    ¬ IsNeutralMutant E s t := by
  rintro ⟨h₁, h₂⟩
  rcases h with h | ⟨-, h⟩
  · exact (ne_of_lt h) h₁
  · exact (ne_of_lt h) h₂

/- A mutant unable to invade cannot invade. -/
theorem UnableToInvade.not_canInvade (h : UnableToInvade E s t) : ¬ CanInvade E s t := by
  rintro (h' | ⟨h₁', h₂'⟩)
  · rcases h with h | ⟨h, -⟩
    · exact lt_asymm h h'
    · exact (ne_of_lt h') h.symm
  · rcases h with h | ⟨-, h⟩
    · exact (ne_of_lt h) h₁'
    · exact lt_asymm h h₂'

/- A neutral mutant cannot invade. -/
theorem IsNeutralMutant.not_canInvade (h : IsNeutralMutant E s t) : ¬ CanInvade E s t := by
  rintro (h' | ⟨-, h'⟩)
  · exact (ne_of_lt h') h.1.symm
  · exact (ne_of_lt h') h.2.symm

/- A mutant that cannot invade is unable to invade or neutral. -/
theorem not_canInvade_iff : ¬ CanInvade E s t ↔ UnableToInvade E s t ∨ IsNeutralMutant E s t := by
  refine ⟨fun h => ?_, fun h => h.elim UnableToInvade.not_canInvade IsNeutralMutant.not_canInvade⟩
  rcases unableToInvade_or_isNeutralMutant_or_canInvade E s t with h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr h'
  · exact absurd h' h

/- A strategy is neutrally stable exactly when no strategy can invade it. -/
theorem isNeutrallyStable_iff_forall_not_canInvade :
    IsNeutrallyStable E s ↔ ∀ t, ¬ CanInvade E s t :=
  forall_congr' fun _ => not_canInvade_iff.symm

/- A strategy is evolutionarily stable exactly when every other strategy is unable to invade
it. -/
theorem isEvolutionarilyStable_iff_forall_unableToInvade :
    IsEvolutionarilyStable E s ↔ ∀ t, t ≠ s → UnableToInvade E s t :=
  Iff.rfl

/- A neutral mutant other than the resident shows that the resident is not evolutionarily
stable. -/
theorem not_isEvolutionarilyStable_of_isNeutralMutant (h : IsNeutralMutant E s t) (hts : t ≠ s) :
    ¬ IsEvolutionarilyStable E s := fun hs =>
  (isEvolutionarilyStable_iff_forall_unableToInvade.1 hs t hts).not_isNeutralMutant h

/- A neutral mutant that some strategy can invade shows that the resident is not robust against
indirect invasions. -/
theorem not_isRobustAgainstIndirectInvasions_of_isNeutralMutant {s' : X}
    (h : IsNeutralMutant E s s') (h' : CanInvade E s' t) :
    ¬ IsRobustAgainstIndirectInvasions E s := fun hs =>
  hs.2 s' (Relation.ReflTransGen.single h) t h'

/- Only the resident itself is reached from an evolutionarily stable strategy by a chain of
neutral mutants. -/
theorem IsEvolutionarilyStable.eq_of_reflTransGen (hs : IsEvolutionarilyStable E s) {s' : X}
    (h : Relation.ReflTransGen (IsNeutralMutant E) s s') : s' = s := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    subst ih
    by_contra hne
    exact not_isEvolutionarilyStable_of_isNeutralMutant hbc hne hs

/-- **Evolutionarily stable strategies of a symmetric game resist indirect invasions.** In the
symmetric two-player game in which `E a b` is the payoff of the strategy `a` against the strategy
`b`, an evolutionarily stable strategy `s` (`IsEvolutionarilyStable E s`) is robust against
indirect invasions (`IsRobustAgainstIndirectInvasions E s`).

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 2.2,
Figure 1 (ESS is the tightest of the refinements); the proof is derived here. -/
theorem IsEvolutionarilyStable.isRobustAgainstIndirectInvasions (hs : IsEvolutionarilyStable E s) :
    IsRobustAgainstIndirectInvasions E s := by
  have hnss : IsNeutrallyStable E s := fun t => by
    by_cases hts : t = s
    · subst hts
      exact Or.inr (isNeutralMutant_refl E t)
    · exact Or.inl (hs t hts)
  refine ⟨hnss, fun s' h t => ?_⟩
  rw [hs.eq_of_reflTransGen h]
  exact isNeutrallyStable_iff_forall_not_canInvade.1 hnss t

/-- **Robust strategies of a symmetric game are neutrally stable.** In the symmetric two-player
game in which `E a b` is the payoff of the strategy `a` against the strategy `b`, a strategy `s`
robust against indirect invasions (`IsRobustAgainstIndirectInvasions E s`) is neutrally stable
(`IsNeutrallyStable E s`).

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 2.2 (an RAII
strategy is an NSS that resists indirect invasions) and Figure 1. -/
theorem IsRobustAgainstIndirectInvasions.isNeutrallyStable
    (hs : IsRobustAgainstIndirectInvasions E s) : IsNeutrallyStable E s :=
  hs.1

/-- **Neutrally stable strategies of a symmetric game are Nash equilibria.** In the symmetric
two-player game in which `E a b` is the payoff of the strategy `a` against the strategy `b`, with
a nonempty strategy set, if the strategy `s` is neutrally stable (`IsNeutrallyStable E s`), both
players playing `s` is a Nash equilibrium of `symmetricGame E`.

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 2.2,
Figure 1 (every refinement is contained in the set of Nash equilibria); the proof is derived
here. -/
theorem IsNeutrallyStable.isNash [Nonempty X] (hs : IsNeutrallyStable E s) :
    (symmetricGame E).IsNash fun _ => s := by
  refine (symmetricGame_isNash_iff E s).2 fun t => ?_
  rcases hs t with (h | ⟨h, -⟩) | ⟨h, -⟩
  · exact h.le
  · exact h.le
  · exact h.le

end MathlibExt.GameTheory.EvolutionaryGame
