/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/OEIS/113252.lean` (google-deepmind/formal-conjectures, commit
d7032450c559849f2a345f80582688c76b25ffcb):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# OEIS A113252
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA113252Wanted

/-! Source record `FC-OeisA113252`, ported from FormalConjectures
`OEIS/113252.lean` and checked against oeis.org/A113252. Fourth-order
recurrence (`m = 6` family member); odd-indexed terms are perfect
squares. Test evaluations omitted (proofs live upstream). Status:
claimed to hold (unrefereed) (formal proof referenced upstream). -/

/-- The recurrence with initial values `-1, 4, 92, 784`. -/
def a : ℕ → ℤ
| 0 => -1
| 1 => 4
| 2 => 92
| 3 => 784
| n + 4 => -4 * a (n + 3) + 144 * a (n + 1) + 1296 * a n

/-- Odd-indexed terms are perfect squares. -/
def conjecture : Prop :=
  ∀ n : ℕ, IsSquare (a (2 * n + 1))

/--
Claimed to hold (unrefereed): The exact odd-index square identity is proved by matching recurrences,
independently kernel-checked in Lean 4.36 with the standard axioms over verbatim target
definitions. The migrated statement is checked separately with repository Lean 4.35; no proof is
imported. This records external mathematics; no external Lean proof was replayed or imported by
this migration. Source: OEIS A113252, https://oeis.org/A113252; Lean proof
oeis_a113252_conjecture_solved,
https://github.com/KitaKen1/oeis-a113249-family-square-terms-lean/blob/9b999db08344184285e8050c2722c845fd5f5309/lean/OeisA113249FamilyFC.lean;
formal-conjectures OeisA113252.conjecture,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/113252.lean.
Moved from `OpenConjectures/NumberTheory/OeisA113252`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.OeisA113252Wanted
