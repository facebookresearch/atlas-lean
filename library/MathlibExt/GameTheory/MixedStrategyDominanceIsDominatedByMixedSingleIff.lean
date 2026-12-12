/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import MathlibExt.GameTheory.DominantStrategy
public import MathlibExt.GameTheory.StrategicGame
public import MathlibExt.GameTheory.MixedStrategyDominance

/-!
# Pure domination is mixed domination by a point mass

For `q = StdSimplex.single b`, strict, weak and ε-strict domination by a mixed strategy
specialize to the corresponding comparisons with the pure strategy `b`. The expected cost of
the point mass equals the pure cost of `b`, so each domination predicate unfolds to its pure
counterpart, including weak domination's strict witness, relative to arbitrary opponent
restrictions `R`.

## Main results

* `isDominatedByMixed_single_iff`: the three equivalences for strict, weak and ε-strict
  domination by `StdSimplex.single b`.

## References

* Eva Tardos and Vijay V. Vazirani, "Basic Solution Concepts and Computational Issues",
  in Noam Nisan, Tim Roughgarden, Eva Tardos and Vijay V. Vazirani (eds.),
  *Algorithmic Game Theory*, Cambridge University Press, 2007, §§1.3.1 and 1.3.4.
  The uniform margin `ε` and the opponent restrictions `R` are refinements of the
  source's definition, made by the predicates of `MathlibExt.GameTheory.MixedStrategyDominance`.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MixedStrategyDominanceWanted

open Convexity
open scoped BigOperators

/-- The expected value of `f` under the point mass at `b` is `f b`: weighting by
`StdSimplex.single b` picks out the `b`-summand. -/
private theorem single_weights_mul_sum {T : Type*} [Fintype T] (b : T) (f : T → ℝ) :
    (∑ c, (StdSimplex.single (R := ℝ) b).weights c * f c) = f b := by
  rw [← Finsupp.sum_fintype _ (fun c p ↦ p * f c) (fun _ ↦ zero_mul _)]
  simp

/-- **Pure domination is mixed domination by a point mass.** The predicates
`StrategicGame.IsStrictlyDominatedByMixed`, `StrategicGame.IsWeaklyDominatedByMixed` and
`StrategicGame.IsEpsilonStrictlyDominatedByMixed` formalize strict, weak and ε-strict domination in
a finite cost-minimization game. For `q = StdSimplex.single b`, they specialize to the corresponding
comparisons with the pure strategy `b`, including weak domination's strict witness. The same
specialization holds relative to arbitrary opponent restrictions `R`; the unrestricted case takes
every `R j` to be `Set.univ`. Finiteness is explicit, and nonemptiness is supplied by `G`.

Source: Eva Tardos and Vijay V. Vazirani, "Basic Solution Concepts and Computational Issues",
in Noam Nisan, Tim Roughgarden, Eva Tardos and Vijay V. Vazirani (eds.), *Algorithmic Game
Theory*, Cambridge University Press, 2007, §§1.3.1 and 1.3.4. The uniform margin and opponent
restrictions are the refinements of the mixed-domination definition stated here. -/
public theorem isDominatedByMixed_single_iff {ι : Type*} {S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : StrategicGame ι S) (i : ι) (a b : S i) (ε : ℝ)
    (R : ∀ j, Set (S j) := fun _ ↦ Set.univ) :
    (G.IsStrictlyDominatedByMixed i a (StdSimplex.single b) R ↔
      ∀ σ : ∀ j, S j, (∀ j ∈ Finset.univ.erase i, σ j ∈ R j) →
        -G.payoff i (Function.update σ i b) < -G.payoff i (Function.update σ i a)) ∧
    (G.IsWeaklyDominatedByMixed i a (StdSimplex.single b) R ↔
      (∀ σ : ∀ j, S j, (∀ j ∈ Finset.univ.erase i, σ j ∈ R j) →
        -G.payoff i (Function.update σ i b) ≤ -G.payoff i (Function.update σ i a)) ∧
      (∃ σ : ∀ j, S j, (∀ j ∈ Finset.univ.erase i, σ j ∈ R j) ∧
        -G.payoff i (Function.update σ i b) < -G.payoff i (Function.update σ i a))) ∧
    (G.IsEpsilonStrictlyDominatedByMixed i a (StdSimplex.single b) ε R ↔
      ∀ σ : ∀ j, S j, (∀ j ∈ Finset.univ.erase i, σ j ∈ R j) →
        -G.payoff i (Function.update σ i b) + ε ≤ -G.payoff i (Function.update σ i a))
    := by
  simp only [StrategicGame.IsStrictlyDominatedByMixed,
    StrategicGame.IsWeaklyDominatedByMixed,
    StrategicGame.IsEpsilonStrictlyDominatedByMixed,
    single_weights_mul_sum]
  trivial

end MathlibExt.GameTheory.MixedStrategyDominanceWanted
