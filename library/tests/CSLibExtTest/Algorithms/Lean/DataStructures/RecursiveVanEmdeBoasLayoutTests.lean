/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.RecursiveVanEmdeBoasLayout

/-!
# Tests for the contiguous van Emde Boas layout

Check the record sizes and child offsets at small depths, the boundary cases (the summary right
after the header, the last cluster ending at the end of its parent), and the axioms of the
layout theorem.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RecursiveVanEmdeBoasLayoutTests

open RecursiveVanEmdeBoas RecursiveVanEmdeBoas.Layout

/-- The record sizes at depths zero to three: $5$, $20$, $105$ and $1790$ words. -/
example : span 0 = 5 ∧ span 1 = 20 ∧ span 2 = 105 ∧ span 3 = 1790 := by decide

/-- The record sizes sit between $u_d$ and $8 u_d$ at small depths. -/
example : universeSize 3 ≤ span 3 ∧ span 3 ≤ 8 * universeSize 3 := by decide

/-- The header fields sit at offsets $0$ to $4$. -/
example : HeaderField.present.offset = 0 ∧ HeaderField.childSpan.offset = 4 := by decide

/-- In a depth-one record, the summary starts right after the header. -/
example : childOffset 0 none = 5 := by decide

/-- In a depth-one record, the two clusters start at offsets $10$ and $15$. -/
example : childOffset 0 (some 0) = 10 ∧ childOffset 0 (some 1) = 15 := by decide

/-- The last cluster of a depth-two record ends exactly at the end of its parent. -/
example : childOffset 1 (some 3) + span 1 = span 2 := by decide

/-- The summary and the first cluster of a depth-two record are adjacent and disjoint. -/
example : childOffset 1 none + span 1 ≤ childOffset 1 (some 0) :=
  ((contiguous_layout 1).2.2.2.1 none (some 0) (by simp)).elim id
    (fun h => absurd h (by decide))

/-- The layout theorem at an arbitrary depth gives the $\Theta(u)$ bound. -/
example (d : ℕ) : universeSize d ≤ span d ∧ span d ≤ 8 * universeSize d :=
  (contiguous_layout d).2.2.2.2

/--
info: 'Cslib.Algorithms.Lean.RecursiveVanEmdeBoas.Layout.contiguous_layout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contiguous_layout

end Cslib.Algorithms.Lean.RecursiveVanEmdeBoasLayoutTests
