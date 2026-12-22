/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős problem 433
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem433Wanted

open Filter

/-- The maximal Frobenius number over `k`-element subsets of `[1, n]` with
gcd `1`, ranging only over genuine `FrobeniusNumber` witnesses (sets
with no Frobenius number contribute nothing). -/
noncomputable def maxFrobenius (k n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ A.card = k ∧
    Finset.gcd A id = 1 ∧ FrobeniusNumber m (A : Set ℕ)}

/-- For every `k ≥ 2`, `maxFrobenius k n / (n ^ 2 / (k - 1)) → 1` as `n → ∞`. -/
def erdos433 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    Filter.Tendsto (fun n : ℕ => (maxFrobenius k n : ℝ) / ((n : ℝ) ^ 2 / ((k : ℝ) - 1)))
      Filter.atTop (nhds 1)

/--
Resolved true: erdosproblems.com/433 quotes Dixmier: for all 2<=k<n, floor((n-2)/(k-1))(n-k+1)-1
<= g(k,n) <= (floor((n-1)/(k-1))-1)n-1; both sides are n^2/(k-1)(1+o(1)) for fixed k, so the
Lean ratio tends to 1. Lean maxFrobenius takes sSup over k-subsets of [1,n] with gcd 1 having a
Mathlib FrobeniusNumber (sets containing 1 drop out, irrelevant for large n). Polarity holds.
The registry cites the wrong venue for Dixmier. This records external mathematics; no external
Lean proof was replayed or imported by this migration. Source: Erdos Problems #433,
https://www.erdosproblems.com/433; J. Dixmier, Proof of a conjecture by Erdos and Graham
concerning the problem of Frobenius, J. Number Theory 34 (1990) 198-209,
https://doi.org/10.1016/0022-314X(90)90150-P. Moved from
`OpenConjectures/NumberTheory/ErdosProblem433`.
-/
public theorem_wanted erdos433_holds : erdos433

end MathlibExt.NumberTheory.ErdosProblem433Wanted
