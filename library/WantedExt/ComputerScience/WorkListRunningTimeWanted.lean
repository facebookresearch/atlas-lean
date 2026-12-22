/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.StaticAnalysis.WorkListCostedRun
public import Mathlib.Order.Height

@[expose] public section

set_option autoImplicit false

namespace Cslib.StaticAnalysis.WorkList

open scoped NNReal

/-- **The simple work-list algorithm runs in time `O(n * h * k)`, for every removal order.**
For each dependency-degree bound `c` there is a positive constant `C`, independent of the
lattice, nodes, functions, height, operation charges and scheduling. The complete lattice
has height `h ≥ 1` in strict transitions: `Set.chainHeight` counts `h + 1` elements.
There are `n = Fintype.card ι ≥ 1` nodes. The combined constraint function is monotone
for the pointwise order. The sets `dep` contain every dependency, including self-dependencies;
both outgoing and incoming dependency degrees are at most `c`.

In this cost model, initialization, work-list tests, additions and removals have unit
upper bounds; dependency retrieval and enumeration together have upper bound
`1 + |dep i|`, and constraint evaluation, comparison and assignment together have
uniform upper bound `k ≥ 1`, even when their charges depend on the node and valuation.
Every run terminates, and initialization plus every finite execution has charge at most
`C * n * h * k`. The finite-prefix convention of this model includes the next emptiness
test, whether or not the prefix ends with an empty work-list. Initialization includes
setting all nodes to bottom and adding all nodes to the work-list.
Dependency-set construction is excluded.

Source: A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes,
version of October 15, 2026, §5.3, pp. 60–61, SimpleWorkListAlgorithm and Exercise 5.20,
https://cs.au.dk/~amoeller/spa/spa.pdf. -/
theorem_wanted running_time (c : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι L : Type*} [Fintype ι] [DecidableEq ι] [CompleteLattice L]
      (h : ℕ) (k : ℝ≥0) (f : (ι → L) →o (ι → L)) (dep : ι → Finset ι)
      (cost : OperationCosts ι L)
      (hn : 1 ≤ Fintype.card ι) (hh : 1 ≤ h) (hk : 1 ≤ k)
      (hheight : (Set.univ : Set L).chainHeight (· ≤ ·) = (h + 1 : ℕ))
      (hdep : ∀ i j, j ∉ dep i → ∀ x a, f (Function.update x i a) j = f x j)
      (hout : ∀ i, (dep i).card ≤ c)
      (hin : ∀ j, (Finset.univ.filter fun i => j ∈ dep i).card ≤ c)
      (hinit : ∀ i, cost.bottomInit i ≤ 1) (htest : cost.emptyTest ≤ 1)
      (hadd : ∀ i, cost.add i ≤ 1) (hremove : ∀ i, cost.remove i ≤ 1)
      (henumerate : ∀ i, cost.enumerate i ≤ 1 + ((dep i).card : ℝ≥0))
      (hconstraint : ∀ i x, cost.constraint i x ≤ k),
      Relation.SN (Step f dep) (⊥, Finset.univ) ∧
        ∀ (s : (ι → L) × Finset ι) (time : ℝ≥0),
          CostedRun f dep cost (⊥, Finset.univ) s time →
          (∑ i, (cost.bottomInit i + cost.add i)) + time ≤
            (C : ℝ≥0) * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k

end Cslib.StaticAnalysis.WorkList
