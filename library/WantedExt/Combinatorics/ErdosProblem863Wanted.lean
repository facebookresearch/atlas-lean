/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 863
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Instances.Nat
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.ErdosProblem863Wanted

open Asymptotics

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-863`, dataset id 2349), CC BY 4.0, from ulamai/UnsolvedMath, checked
against erdosproblems.com/863 (fetched 2026-09-22). The site text reads "for
any `n ≥ 1`" in the difference case; the UnsolvedMath record drops the bound.
The site records the problem as proved in the affirmative. -/

/-- A finite set `A` is `B₂[r]` for sums: every `n` has at most `r` unordered
representations `n = a + b` with `a ≤ b` and both entries in `A`. -/
def IsB2Sum (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ n : ℕ,
    {ab : ℕ × ℕ |
      ab.1 + ab.2 = n ∧ ab.1 ≤ ab.2 ∧ ab.1 ∈ A ∧ ab.2 ∈ A}.encard ≤ r

/-- A finite set `B` is `B₂[r]` for differences: every positive `n` has at most
`r` representations `n = a - b` with both entries in `B`. Natural subtraction
agrees with integer subtraction for positive `n`. -/
def IsB2Diff (r : ℕ) (B : Finset ℕ) : Prop :=
  ∀ n : ℕ, 0 < n →
    {ab : ℕ × ℕ |
      ab.1 - ab.2 = n ∧ ab.1 ∈ B ∧ ab.2 ∈ B}.encard ≤ r

/-- Maximal size of a `B₂[r]`-for-sums subset of `{1, …, N}`. -/
noncomputable def fSum (r N : ℕ) : ℕ :=
  open scoped Classical in
  ((Finset.Icc 1 N).powerset.filter (fun A ↦ IsB2Sum r A)).sup Finset.card

/-- Maximal size of a `B₂[r]`-for-differences subset of `{1, …, N}`. -/
noncomputable def fDiff (r N : ℕ) : ℕ :=
  open scoped Classical in
  ((Finset.Icc 1 N).powerset.filter (fun B ↦ IsB2Diff r B)).sup Finset.card

/-- Erdős Problem 863: if the sum and difference extremal functions grow like
`c_r N^{1/2}` and `c_r' N^{1/2}`, then `c_r ≠ c_r'` and in fact `c_r' < c_r`. -/
noncomputable def conjecture : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ c c' : ℝ,
    (fun N : ℕ => (fSum r N : ℝ)) ~[Filter.atTop]
        (fun N : ℕ => c * (N : ℝ) ^ ((1 : ℝ) / 2)) →
    (fun N : ℕ => (fDiff r N : ℝ)) ~[Filter.atTop]
        (fun N : ℕ => c' * (N : ℝ) ^ ((1 : ℝ) / 2)) →
    c ≠ c' ∧ c' < c

/--
Claimed to hold (unrefereed): The site records a positive answer: an Erdos-Turan-type bound gives D_r(N) <=
(sqrt r + o(1)) sqrt N, and Cilleruelo-Ruzsa-Trujillo give S_r(N) >= ((r+s)/sqrt(r+2s) - o(1))
sqrt N with s = floor(r/2). For r >= 2, (r+s)^2 > r(r+2s) because s >= 1, so any c, c'
satisfying the Lean asymptotic hypotheses obey c' <= sqrt r < c. Counting conventions (a <= b
for sums, ordered pairs for positive differences) match the Lean. This records external
mathematics; no external Lean proof was replayed or imported by this migration. Source: T. F.
Bloom, Erdos Problem #863 (accessed 26 Nov 2026), https://www.erdosproblems.com/863; A note on
Erdos Problem #863 (revised Oct 2026; original by B. S. Ho, Apr 2026),
https://boonsuan.github.io/erdos863.pdf. Moved from
`OpenConjectures/Combinatorics/ErdosProblem863`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.ErdosProblem863Wanted
