/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.ErdosProblem1196
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Partition of the Erdős sum by least prime factor

The statement that the slices of a primitive set of integers at least two by least prime factor
partition it and split its Erdős sum.

## References

* J. D. Lichtman, *A proof of the Erdős primitive set conjecture*, Forum Math. Pi 11 (2023),
  e18, Section 1.
-/

@[expose] public section

open scoped ENNReal

namespace MathlibExt.NumberTheory.ErdosSumLeastPrimeFactorWanted

open MathlibExt.NumberTheory.ErdosProblem1196Wanted

/-- **Partition of the Erdős sum by least prime factor.** For a set $B$ of natural numbers let
$$f(B) = \sum_{b \in B} \frac{1}{b \log b} \in [0, \infty]$$
be its Erdős sum, a sum of extended nonnegative reals, where $\log$ is the natural logarithm, and
for a set $A$ and a prime $p$ let $A_p = \{a \in A : p(a) = p\}$ be the slice of the elements of
$A$ whose least prime factor $p(a)$ is $p$. For every primitive set
$A \subseteq \mathbb{Z}_{\ge 2}$, the slices $A_p$ of $A$, for $p$ prime, are pairwise disjoint
with union $A$, and
$$f(A) = \sum_{p \text{ prime}} f(A_p) \in [0, \infty].$$

Source: J. D. Lichtman, *A proof of the Erdős primitive set conjecture*, Forum Math. Pi 11 (2023),
e18, Section 1: the sum $f(A)$, the slices $A_p$ and the identity $f(A) = \sum_p f(A_p)$, which
the source uses without proof. The source does not prove that the slices partition $A$. -/
public theorem_wanted erdosSum_eq_tsum_slice (A : Set ℕ) (hA : ∀ a ∈ A, 2 ≤ a)
    (hprim : IsPrimitive A) :
    let f : Set ℕ → ℝ≥0∞ := fun B => ∑' b : B, ENNReal.ofReal (1 / ((b : ℝ) * Real.log b))
    let slice : ℕ → Set ℕ := fun p => {a ∈ A | Nat.minFac a = p}
    (Pairwise fun p q : {p : ℕ // p.Prime} => Disjoint (slice p) (slice q)) ∧
      (⋃ p : {p : ℕ // p.Prime}, slice p) = A ∧
      f A = ∑' p : {p : ℕ // p.Prime}, f (slice p)

end MathlibExt.NumberTheory.ErdosSumLeastPrimeFactorWanted
