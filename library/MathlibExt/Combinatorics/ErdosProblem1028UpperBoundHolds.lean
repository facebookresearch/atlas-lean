/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1028.lean` (google-deepmind/formal-conjectures, commit
62f56e8e4dab933a720f649721875c478b0ecf1c):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.Combinatorics.ErdosProblem1028ThetaGrowthHolds


/-!
# The upper bound for Erdős Problem 1028

This module defines `upperBound` and proves `upperBound_holds`: it is the upper half of
the growth `H(n) = Θ(n ^ (3 / 2))` proved as `thetaGrowth_holds`.

Source: Erdos Problems #1028 (T. F. Bloom), accessed 2026-11-26,
https://www.erdosproblems.com/1028; formal-conjectures ErdosProblems/1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
-/

@[expose] public section

open Filter
open scoped Asymptotics

namespace MathlibExt.Combinatorics.ErdosProblem1028Wanted

/-- **Upper bound on the minimal largest imbalance of a two-colouring, as a statement.**
For $n \ge 1$, let $H(n)$ be the minimum, over all colourings $f$ of the pairs $x < y$ of
$\{1,\dots,n\}$ with values $f(x,y) \in \{-1, 1\}$, of the largest imbalance
$\bigl|\sum_{x,y \in X,\ x<y} f(x,y)\bigr|$ of a subset $X \subseteq \{1,\dots,n\}$.
The statement is that $H(n) = O(n^{3/2})$ as $n \to \infty$: there is a constant $C$ with
$H(n) \le C\,n^{3/2}$ for all sufficiently large $n$.

This page records the statement as a proposition. Its resolution: [Upper Bound
holds](upper-bound-holds.md). -/
def upperBound : Prop :=
  (fun n => (H n : ℝ)) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)

/-- **Upper Bound holds.** For $n \ge 1$, a colouring of the pairs of $\{1,\dots,n\}$ is a function
$f$ giving each pair $x < y$ a value $f(x,y) \in \{-1, 1\}$; the imbalance of a set
$X \subseteq \{1,\dots,n\}$ under $f$ is $\bigl|\sum_{x,y \in X,\ x<y} f(x,y)\bigr|$. Let $H(n)$ be
the minimum, over all colourings $f$, of the largest imbalance of a subset
$X \subseteq \{1,\dots,n\}$. Then $H(n) = O(n^{3/2})$: there is a constant $C > 0$ with
$H(n) \le C\,n^{3/2}$ for all sufficiently large $n$. This bound is due to Erdős.

Source: P. Erdős, "On combinatorial problems concerning a theorem of Ramsey and van der Waerden",
Matematikai Lapok 14 (1963), 29–37 (in Hungarian): Theorem II, p. 31; the reference [Er63d] of
Erdős Problem #1028.

Source: T. F. Bloom, Erdős Problem #1028, <https://www.erdosproblems.com/1028>, accessed 2026-12-06: for the attribution of the bounds to Erdős and to Erdős and Spencer. The unordered-pair convention used here follows the Formal Conjectures statement below.

Source: Formal Conjectures, `FormalConjectures/ErdosProblems/1028.lean`, <https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean>.
-/
public theorem upperBound_holds : upperBound :=
  thetaGrowth_holds.isBigO

end MathlibExt.Combinatorics.ErdosProblem1028Wanted
