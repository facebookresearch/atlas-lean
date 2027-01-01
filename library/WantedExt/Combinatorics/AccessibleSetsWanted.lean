/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import MathlibExt.Combinatorics.AccessibleSets
public import MathlibExt.Combinatorics.AccessibleSetsGrowth
public import MathlibExt.Combinatorics.AccessibleSetsLacunary
public import MathlibExt.Combinatorics.LacunaryUnionDilation
public import MathlibExt.Combinatorics.AccessibleSetsQuotients
public import MathlibExt.Combinatorics.AccessibleSetsRecurrence
public import MathlibExt.Combinatorics.EvenFibonacciAccessibility
public import MathlibExt.Combinatorics.AccessibleSetsDegreeGrowth
public import MathlibExt.Combinatorics.FibonacciGapTwoColoring
public import MathlibExt.Combinatorics.AccessibleSetsRecurrenceAccessibilityEquivalences
public import MathlibExt.Combinatorics.AccessibleSetsFurstenbergWeissCorrespondence
public import MathlibExt.Combinatorics.AccessibleSetsFiniteRemoval

/-!
# Accessible and large sets (statements)

Statement-only targets from Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25
(2025), Article A64. The theorem `recurrence_accessibility_equivalences` from this source is proved
in `MathlibExt.Combinatorics.AccessibleSetsRecurrenceAccessibilityEquivalences`. The theorem
`furstenberg_weiss_correspondence` from this source is proved in
`MathlibExt.Combinatorics.AccessibleSetsFurstenbergWeissCorrespondence`. Colorings are maps
`ℕ+ → Fin r` (the paper's `ℕ` is the positive integers), `D`-diffsequences are integer sequences
with consecutive differences in `D`, and minimal systems are compact metric spaces with a
homeomorphism admitting no proper nonempty closed invariant set.
The colorings here are of `ℕ+`, unlike `MathlibExt.Combinatorics.PrimeTwoAccessibilityWanted`,
whose `IsRAccessible` colors all of `ℕ`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **2-large sets contain multiples of every positive integer.** Every $2$-large set $D$ of
positive integers contains a multiple of each positive integer $m$.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Theorem 2. -/
public theorem_wanted two_large_contains_multiples (D : Set ℕ) (h : IsRLarge 2 D) :
    ∀ m : ℕ, 0 < m → ∃ d ∈ D, m ∣ d

end

end MetaMathlibExt
