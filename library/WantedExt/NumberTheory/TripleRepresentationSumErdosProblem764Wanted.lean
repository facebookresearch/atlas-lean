/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Three-fold Erdős-Fuchs (Erdős Problem 764)

Erdős Problem 764: let `A ⊆ ℕ`. Can there exist a constant `c > 0` such that `∑_{n ≤ N} 1_A ∗ 1_A ∗
1_A (n) = c N + O(1)`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal

@[expose] public section

namespace MathlibExt.NumberTheory.TripleRepresentationSumErdosProblem764Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #764, https://www.erdosproblems.com/764 (status
DISPROVED). UnsolvedMath record UM-30007022 (`EP-764`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`1_A ∗ 1_A ∗ 1_A (n)` is the number of ordered triples of elements of `A` with sum `n`
(`MathlibExt`'s `AdditiveCombinatorics.orderedRepresentationCount` counts pairs only, so the triple
count is defined here); `A` may contain `0`. `c N + O(1)` is a uniform bound on `|∑_{n ≤ N} 1_A ∗
1_A ∗ 1_A (n) - c N|`. Compared with the formal-conjectures statement `ErdosProblems/764.lean`
(equivalent; no code imported).
-/

open Classical in
/-- `1_A ∗ 1_A ∗ 1_A (n)`: the number of ordered triples of elements of `A` with sum `n`. -/
noncomputable def tripleRepresentations (A : Set ℕ) (n : ℕ) : ℕ :=
  ((Finset.Nat.antidiagonalTuple 3 n).filter fun x => ∀ i, x i ∈ A).card

/-- Erdős Problem 764: some `A ⊆ ℕ` and `c > 0` satisfy
`∑_{n ≤ N} 1_A ∗ 1_A ∗ 1_A (n) = c N + O(1)`. -/
def tripleRepresentationSumLinear : Prop :=
  ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧ ∃ C : ℝ, ∀ N : ℕ,
    |(∑ n ∈ Finset.range (N + 1), (tripleRepresentations A n : ℝ)) - c * N| ≤ C

/-- **Three-fold Erdős–Fuchs theorem.**

It is not the case that there are a set $A$ of natural numbers and reals $c > 0$ and $C$ with
$\bigl|\sum_{n=0}^{N} r_3(n) - cN\bigr| \le C$ for every $N$, where $r_3(n)$ is the number of
ordered triples of elements of $A$ with sum $n$.

This refutes [Erdős Problem 764 (three-fold Erdős–Fuchs
question)](triple-representation-sum-linear.md), the statement recorded as a proposition; per Erdős
Problems #764 (as read on 28 November 2026), the answer is no, proved in a strong form by Vaughan
(1972), who showed that $\sum_{n \le N} r_3(n) = cN + o\bigl(N^{1/4}/(\log N)^{1/2}\bigr)$ is
impossible.

Source: T. F. Bloom, Erdős Problems, Problem #764, https://www.erdosproblems.com/764.

Source: R. C. Vaughan, On the addition of sequences of integers, J. Number Theory 4 (1972), 1–16. -/
public theorem_wanted tripleRepresentationSumLinear_refuted : ¬ tripleRepresentationSumLinear

end MathlibExt.NumberTheory.TripleRepresentationSumErdosProblem764Wanted
