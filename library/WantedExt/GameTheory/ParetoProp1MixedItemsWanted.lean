/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.FairDivision.FractionalParetoProp1
public import WantedExt.GameTheory.MixedGoodsChoresWanted
import all WantedExt.GameTheory.MixedGoodsChoresWanted

/-!
# Fractionally Pareto optimal and PROP1 allocations of mixed items

Agents form a finite type `ι` and items a finite type `γ`, with additive utilities
`v : ι → γ → ℝ` of arbitrary sign. For nonempty `ι`, some complete allocation `A : γ → ι` is
fractionally Pareto optimal, hence Pareto optimal, and PROP1
(`exists_isFractionallyParetoOptimal_prop1`). For positive entitlements summing to `1`, some
complete allocation is fractionally Pareto optimal, hence Pareto optimal, and weighted PROP1
(`exists_isFractionallyParetoOptimal_isWeightedPROP1`); such entitlements force `ι` to be
nonempty. The PROP1 of the first statement is the one in the repository's list of fairness
notions for mixed goods and chores (`WantedExt.GameTheory.MixedGoodsChoresWanted`).

The source also computes such an allocation in strongly polynomial time. That claim needs a model
of computation and of input size, and is not stated here.

## References

* [H. Aziz, H. Moulin, F. Sandomirskiy, *A polynomial-time algorithm for computing a Pareto
  optimal and almost proportional allocation*][aziz2020pareto]
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.Indivisible

open MathlibExt.GameTheory.FairDivision.MixedGoodsChoresWanted

/-- **Fractionally Pareto optimal and PROP1 allocations of mixed items exist.** Let agents form
a finite nonempty type $\iota$ with $n \ge 1$ elements and items a finite type $\gamma$, possibly
empty. Let agent $i$ value item $o$ at $v_i(o) \in \mathbb{R}$, of any sign, and a set $S$ of
items at $v_i(S) = \sum_{o \in S} v_i(o)$. Then some complete allocation $A : \gamma \to \iota$,
giving agent $i$ the bundle $A_i = \{o : A(o) = i\}$, is fractionally Pareto optimal (no
fractional allocation gives every agent at least her utility under $A$ and some agent more),
Pareto optimal (no complete allocation does so), and PROP1: every agent $i$, with share
$v_i(\gamma)/n$ for the set $\gamma$ of all items, has $v_i(\gamma)/n \le v_i(A_i)$, or
$v_i(\gamma)/n \le v_i(A_i \cup \{o\})$ for some item $o \notin A_i$ with $v_i(o) > 0$ (a good of
$i$), or $v_i(\gamma)/n \le v_i(A_i \setminus \{o\})$ for some item $o \in A_i$ with
$v_i(o) < 0$ (a chore of $i$).

Source: [H. Aziz, H. Moulin, F. Sandomirskiy, *A polynomial-time algorithm for computing a
Pareto optimal and almost proportional allocation* (existence part of Theorem 1
with equal weights, and §2, numbered as in arXiv:1909.00740v2)][aziz2020pareto]. -/
public theorem_wanted exists_isFractionallyParetoOptimal_prop1 {ι γ : Type*} [Fintype ι]
    [Fintype γ] [DecidableEq ι] [DecidableEq γ] [Nonempty ι] (v : ι → γ → ℝ) :
    ∃ A : γ → ι, IsFractionallyParetoOptimal v A ∧ IsParetoOptimal v A ∧
      (❰mixedFairDivisionNotions❱ v A).val.2

/-- **Fractionally Pareto optimal and weighted PROP1 allocations of mixed items exist.** Let
agents form a finite type $\iota$ with entitlements $w_i > 0$ summing to $1$, and items a finite
type $\gamma$, possibly empty. Let agent $i$ value item $o$ at
$v_i(o) \in \mathbb{R}$, of any sign, and a set $S$ of items at $v_i(S) = \sum_{o \in S} v_i(o)$.
Then some complete allocation $A : \gamma \to \iota$, giving agent $i$ the bundle
$A_i = \{o : A(o) = i\}$, is fractionally Pareto optimal (no fractional allocation gives every
agent at least her utility under $A$ and some agent more), Pareto optimal (no complete
allocation does so), and weighted PROP1 for $w$: every agent
$i$, with share $w_i \, v_i(\gamma)$ for the set $\gamma$ of all items, has
$w_i \, v_i(\gamma) \le v_i(A_i)$, or $w_i \, v_i(\gamma) \le v_i(A_i) + v_i(o)$ for some
item $o \notin A_i$, or $w_i \, v_i(\gamma) \le v_i(A_i) - v_i(o)$ for some item $o \in A_i$.

Source: [H. Aziz, H. Moulin, F. Sandomirskiy, *A polynomial-time algorithm for computing a
Pareto optimal and almost proportional allocation* (existence part of Theorem 1,
numbered as in arXiv:1909.00740v2)][aziz2020pareto]. -/
public theorem_wanted exists_isFractionallyParetoOptimal_isWeightedPROP1 {ι γ : Type*}
    [Fintype ι] [Fintype γ] [DecidableEq ι] (v : ι → γ → ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hw₁ : ∑ i, w i = 1) :
    ∃ A : γ → ι, IsFractionallyParetoOptimal v A ∧ IsParetoOptimal v A ∧
      IsWeightedPROP1 v w A

end MathlibExt.GameTheory.FairDivision.Indivisible
