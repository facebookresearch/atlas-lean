/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CoalitionalEquilibrium

/-!
# Strong Nash equilibria are Pareto optimal pure Nash equilibria

Every strong Nash equilibrium of a cost-minimization game is a pure Nash equilibrium, since
singleton coalitions may deviate, and it is Pareto optimal, since the coalition of all players
may deviate: no profile weakly lowers every player's cost and strictly lowers some player's cost.

## Main results

* `IsStrongNashEquilibrium.isPureNash_and_paretoOptimal`: both properties.

## Implementation notes

The pure Nash half is `IsStrongNashEquilibrium.isPureNash`. For the Pareto half, a profile `s'`
with `c i s' ≤ c i s` for every player is a deviation of the coalition of all players that weakly
lowers every member's cost, so by `isStrongNashEquilibrium_iff_cost_eq` it changes no player's
cost. When there are no players, no player's cost can drop, and the Pareto half holds trivially.

## References

* Tim Roughgarden, *Twenty Lectures on Algorithmic Game Theory*, Cambridge University Press, 2016,
  Lecture 15, *Best-Case and Strong Nash Equilibria*, pp. 202–215 (not read).
* Tim Roughgarden, *CS364A: Algorithmic Game Theory*, Lecture #15, *Best-Case and Strong Nash
  Equilibria*, Stanford University, 11 November 2013, §3, Definition 3.1 and the remarks after it
  (the version read).
-/

@[expose] public section

namespace MathlibExt.GameTheory

variable {ι : Type*} {S : ι → Type*} [DecidableEq ι] {c : ι → (∀ i, S i) → ℝ} {s : ∀ i, S i}

/-- **Strong Nash equilibria are Pareto optimal pure Nash equilibria.** Every strong Nash
equilibrium $s$ of a cost-minimization game with costs $c_i$ is a pure Nash equilibrium, and it is
Pareto optimal: no profile $s'$ satisfies $c_i(s') \le c_i(s)$ for all players $i$ with strict
inequality for some player.

Here a strong Nash equilibrium is a profile from which no nonempty coalition of players has a
joint deviation under which no member's cost increases and some member's cost strictly
decreases.

Source's version: the notes define strong Nash equilibria (Definition 3.1), remark that every
strong Nash equilibrium is a Nash equilibrium because singleton coalitions may deviate, and
remark that the coalition of all players may deviate too; that this makes every strong Nash
equilibrium Pareto optimal is derived here.

Source: Tim Roughgarden, *Twenty Lectures on Algorithmic Game Theory*, Cambridge University Press,
2016, Lecture 15, "Best-Case and Strong Nash Equilibria", pp. 202–215 (not read); numbering of the
lecture notes "CS364A: Algorithmic Game Theory, Lecture #15: Best-Case and Strong Nash
Equilibria", Stanford University, 11 November 2013, as posted on T. Roughgarden's page at Stanford
University (the version read): §3, Definition 3.1 and the remarks after it. -/
theorem IsStrongNashEquilibrium.isPureNash_and_paretoOptimal (h : IsStrongNashEquilibrium c s) :
    PotentialGame.IsPureNash c s ∧ ¬∃ s' : ∀ i, S i, (∀ i, c i s' ≤ c i s) ∧ ∃ i, c i s' < c i s :=
  ⟨h.isPureNash, fun ⟨s', hle, i, hlt⟩ => hlt.ne <|
    isStrongNashEquilibrium_iff_cost_eq.mp h Set.univ s' (fun j hj => absurd (Set.mem_univ j) hj)
      (fun j _ => hle j) i (Set.mem_univ i)⟩

end MathlibExt.GameTheory
