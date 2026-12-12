/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Two strategies of a symmetric game, and evolutionary stability

In a symmetric two-player game with strategy set `X`, write `E a b` for the payoff of the
strategy `a` against the strategy `b`. In a large population playing two strategies `a` and
`b`, the four payoffs `E a a`, `E a b`, `E b a` and `E b b` decide how the two fare against
each other: one may dominate the other, the two may be bistable, each resisting invasion by
the other, or they may coexist, each invading the other. These are the relations of
Definition 2 of Unakafov et al. (2020). They compare the two strategies with each other only,
so `EvolutionaryGame.Dominates` is not the dominance of one strategy over another against every
opponent, such as `MathlibExt.GameTheory.StrategicGame.IsWeaklyDominant`.

A strategy is evolutionarily stable (Maynard Smith and Price 1973) when every other strategy
either earns strictly less against it than it does itself, or earns as much against it and
strictly less against itself than the stable strategy earns against it.

## Definitions

* `EvolutionaryGame.Dominates E a b`: `E b a ≤ E a a` and `E b b ≤ E a b`.
* `EvolutionaryGame.Bistable E a b`: `E b a < E a a` and `E a b < E b b`.
* `EvolutionaryGame.Coexist E a b`: `E a a < E b a` and `E b b < E a b`.
* `EvolutionaryGame.IsEvolutionarilyStable E s`: `s` is an evolutionarily stable strategy.

## References

* A. M. Unakafov, T. Schultze, A. Gail, S. Moeller, I. Kagan, S. Eule and F. Wolf, "Emergence
  and suppression of cooperation by action visibility in transparent games", PLoS Comput. Biol.
  16(1) (2020) e1007588, Methods, Definition 2, which refers to M. A. Nowak, *Evolutionary
  Dynamics*, Harvard University Press (2006), for these notions;
  <https://doi.org/10.1371/journal.pcbi.1007588>.
* J. Maynard Smith and G. R. Price, "The logic of animal conflict", Nature 246 (1973) 15–18.
* J. Maynard Smith, *Evolution and the Theory of Games*, Cambridge University Press (1982),
  Chapter 2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.EvolutionaryGame

variable {X : Type*}

/-- **Dominance of one strategy over another in a symmetric game.** In a symmetric two-player
game in which `E a b` is the payoff of the strategy `a` against the strategy `b`, `a`
dominates `b` when `E b a ≤ E a a` and `E b b ≤ E a b`: against either of the two strategies,
`a` earns at least as much as `b` (Unakafov et al. 2020, Definition 2, which writes `Eᵢⱼ` for
the payoff of its `i`-th strategy against its `j`-th, here `a` and then `b`: `E₁₁ ≥ E₂₁` and
`E₁₂ ≥ E₂₂`). -/
def Dominates (E : X → X → ℝ) (a b : X) : Prop :=
  E b a ≤ E a a ∧ E b b ≤ E a b

/-- **Bistable pair of strategies of a symmetric game.** In a symmetric two-player game in
which `E a b` is the payoff of the strategy `a` against the strategy `b`, the strategies `a`
and `b` are bistable when `E b a < E a a` and `E a b < E b b`: against either of the two
strategies, that strategy itself earns strictly more than the other one (Unakafov et al. 2020,
Definition 2, with `a` and `b` its first and second strategies: `E₁₁ > E₂₁` and
`E₁₂ < E₂₂`). -/
def Bistable (E : X → X → ℝ) (a b : X) : Prop :=
  E b a < E a a ∧ E a b < E b b

/-- **Coexisting pair of strategies of a symmetric game.** In a symmetric two-player game in
which `E a b` is the payoff of the strategy `a` against the strategy `b`, the strategies `a`
and `b` coexist when `E a a < E b a` and `E b b < E a b`: against either of the two
strategies, the other one earns strictly more than that strategy itself (Unakafov et al. 2020,
Definition 2, with `a` and `b` its first and second strategies: `E₁₁ < E₂₁` and
`E₁₂ > E₂₂`). -/
def Coexist (E : X → X → ℝ) (a b : X) : Prop :=
  E a a < E b a ∧ E b b < E a b

/-- **Evolutionarily stable strategy of a symmetric game.** The strategy `s` is evolutionarily
stable in the symmetric two-player game in which `E a b` is the payoff of the strategy `a`
against the strategy `b` (Maynard Smith and Price 1973): every other strategy `t` either earns
strictly less than `s` against `s`, `E t s < E s s`, or earns as much as `s` against `s` and
strictly less than `s` against `t`, `E t s = E s s` and `E t t < E s t`. -/
def IsEvolutionarilyStable (E : X → X → ℝ) (s : X) : Prop :=
  ∀ t, t ≠ s → E t s < E s s ∨ (E t s = E s s ∧ E t t < E s t)

variable {E : X → X → ℝ} {a b : X}

/- A strategy that earns at least as much as `b` against every strategy dominates `b`. -/

theorem Dominates.of_forall_le (h : ∀ t, E b t ≤ E a t) : Dominates E a b :=
  ⟨h a, h b⟩

/- Bistability and coexistence exclude each other. -/

theorem Bistable.not_coexist (h : Bistable E a b) : ¬ Coexist E a b :=
  fun h' => lt_asymm h.1 h'.1

end MathlibExt.GameTheory.EvolutionaryGame
