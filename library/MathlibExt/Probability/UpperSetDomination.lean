/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# First-order stochastic domination

On a type with a preorder and a σ-algebra, we compare measures by their `ENNReal` masses on
measurable upper sets. This gives a reflexive and transitive relation without assuming finite
mass or normalization. For probability mass functions on a discrete measurable space, it
compares the sums of the point masses over all upper sets.

On `StatMech.ConfigSpace E = E → Bool` with its coordinatewise order and product σ-algebra,
this specializes to `StatMech.StochasticallyDominated`: increasing events there are upper sets.

## References

* David A. Levin and Yuval Peres, with contributions by Elizabeth L. Wilmer,
  *Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society, 2017,
  [§22.2.2, p. 307](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf).
  Their increasing-function comparison for probability measures gives the upper-set comparison
  by testing with indicators. Here the upper-set comparison itself defines the relation,
  for preorders and arbitrary measures.
-/

@[expose] public section

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] [Preorder α]

/-- **First-order stochastic domination.** Let $\alpha$ be a preordered set with a
$\sigma$-algebra. A measure $\mu$ on $\alpha$ *stochastically dominates* a measure $\nu$ on
$\alpha$, written $\nu \preceq_{\mathrm{st}} \mu$, if $\nu(U) \le \mu(U)$ for every measurable upper
set $U$ (a set with $x \in U$, $x \le y \Rightarrow y \in U$); the masses are compared in
$[0, \infty]$, and neither measure has to be finite or normalized.

In Lean, $\nu \preceq_{\mathrm{st}} \mu$ is `ν.IsStochasticallyDominated μ`, with the masses in
`ENNReal`. For discrete probability mass functions, apply the relation to their associated
measures with the discrete σ-algebra, so that all upper sets are tested
(`isStochasticallyDominated_toMeasure_iff`).

David A. Levin and Yuval Peres, *Markov Chains and Mixing Times*, 2nd ed., §22.2.2, p. 307, define
the stochastic domination of probability measures on a partially ordered set by the expectations of
increasing functions. This definition compares the masses of measurable upper sets instead, on a
preordered set and for arbitrary measures. -/
def IsStochasticallyDominated (ν μ : Measure α) : Prop :=
  ∀ U : Set α, MeasurableSet U → IsUpperSet U → ν U ≤ μ U

/-- **Reflexivity of stochastic domination.** Every measure on a preordered measurable space
is stochastically dominated by itself. -/
@[refl] theorem IsStochasticallyDominated.refl (μ : Measure α) : μ.IsStochasticallyDominated μ :=
  fun U _ _ => le_refl (μ U)

/-- **Transitivity of stochastic domination.** For measures on a preordered measurable space,
if `ρ` is stochastically dominated by `ν` and `ν` by `μ`, then `ρ` is dominated by `μ`. -/
theorem IsStochasticallyDominated.trans {ρ ν μ : Measure α}
    (hρν : ρ.IsStochasticallyDominated ν) (hνμ : ν.IsStochasticallyDominated μ) :
    ρ.IsStochasticallyDominated μ :=
  fun U hUm hU => (hρν U hUm hU).trans (hνμ U hUm hU)

/-- **Stochastic domination of discrete laws.** For probability mass functions `q` and `p`
on a preordered type with the discrete σ-algebra, the measure of `q` is stochastically
dominated by that of `p` exactly when the sum of the point masses of `q` on each upper set
is at most the corresponding sum for `p`. No finiteness of the type is required. -/
theorem isStochasticallyDominated_toMeasure_iff [DiscreteMeasurableSpace α] (q p : PMF α) :
    q.toMeasure.IsStochasticallyDominated p.toMeasure ↔
      ∀ U : Set α, IsUpperSet U → (∑' x, U.indicator q x) ≤ ∑' x, U.indicator p x := by
  constructor
  · intro h U hU
    have hUm := DiscreteMeasurableSpace.forall_measurableSet U
    simpa only [q.toMeasure_apply hUm, p.toMeasure_apply hUm] using h U hUm hU
  · intro h U hUm hU
    simpa only [q.toMeasure_apply hUm, p.toMeasure_apply hUm] using h U hU

end MeasureTheory.Measure
