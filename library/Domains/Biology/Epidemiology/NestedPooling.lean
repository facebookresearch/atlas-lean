/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.AdaptiveGroupSplitting
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Chain

/-!
# Nested testing of independent samples

We label the members of the initial pool consecutively. At each level the pools are consecutive
blocks of the prescribed size. Divisibility makes the partitions nested, so every non-root block
that contains an infection has a positive parent and is itself tested. Thus we can count tests
by charging each positive pool for all its children, without simulating a traversal of the tree.

## References

* [I. Armendáriz, P. A. Ferrari, D. Fraiman, J. M. Martínez and S. Ponce Dawson,
  *Group Testing With Nested Pools* (IEEE Transactions on Information Theory 68 (2022),
  Proposition 2.1 and Theorem 3.1, numbering as in
  arXiv:2005.13650)][armendariz2022nested] (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.NestedPooling

open MathlibExt.Combinatorics.Coding.AdaptiveGroupSplitting (poolTest)

/-- A strategy lists positive pool sizes from largest to smallest. Each subsequent size
strictly decreases and divides its predecessor. The empty list means individual testing. -/
def IsStrategy (m : List ℕ) : Prop :=
  (∀ a ∈ m, 0 < a) ∧ m.IsChain (fun a b => b < a ∧ b ∣ a)

/-- Parent and child sizes in order, including the last split into individual tests.
The empty strategy has no splits. -/
def splits (m : List ℕ) : List (ℕ × ℕ) :=
  m.zip (m.tail ++ [1])

/-- Number of tests for a strategy `m` and a given set of infected individuals. Count the
initial test (one individual for the empty strategy), then the `a / b` children of each
positive block of size `a` with child size `b`. A block is positive iff it meets `infected`. -/
def testCount (m : List ℕ) (infected : Finset (Fin (m.headD 1))) : ℕ :=
  1 + ((splits m).map fun (a, b) =>
    ∑ j ∈ Finset.range (m.headD 1 / a),
      if poolTest infected (Finset.univ.filter fun i => i.val / a = j) then a / b else 0).sum

/-- Expected tests per person for a strategy `m` at prevalence `p ∈ (0, 1)`. In an initial
block of `N` people, independent infections give each particular infected set of size `r`
weight `p ^ r * (1 - p) ^ (N - r)`. For the empty strategy we use one person. -/
noncomputable def expectedCost (p : ℝ) (m : List ℕ) : ℝ :=
  let N := m.headD 1
  (∑ s : Finset (Fin N), p ^ s.card * (1 - p) ^ (N - s.card) * testCount m s) / N

/-- Infimum of expected tests per person over all nested strategies of any finite depth,
including individual testing, at prevalence `p ∈ (0, 1)`. -/
noncomputable def optimalCost (p : ℝ) : ℝ :=
  sInf (expectedCost p '' {m | IsStrategy m})

/-- The `k` pool sizes obtained by starting at `b` and tripling, listed largest first.
For `b = 3` these are the powers of three from `3 ^ k` down to `3`; `k = 0` gives `[]`. -/
def geometricPools (b k : ℕ) : List ℕ :=
  (List.range k).reverse.map fun i => b * 3 ^ i

end Domains.Biology.Epidemiology.NestedPooling
