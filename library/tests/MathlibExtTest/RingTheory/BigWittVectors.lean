/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.BigWittVectors
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Tests for `MathlibExt.RingTheory.BigWittVectors`

The set of all positive integers and the empty set are truncation sets, and `{2}` is not. For the
big Witt vector of `ℤ` with coordinates `a_n = n`, the first ghost components are `w_1 = 1`,
`w_2 = 5` and `w_3 = 10`, and the identity homomorphism acts trivially.
-/

namespace MathlibExtTest.RingTheory.BigWittVectors

open MathlibExt.RingTheory.BigWittVectors

/-- The set of all positive integers is a truncation set. -/
private theorem isTruncationSet_univ : IsTruncationSet (Set.univ : Set ℕ+) :=
  fun _ _ _ _ => trivial

example : IsTruncationSet (∅ : Set ℕ+) :=
  fun _ h => h.elim

example : ¬ IsTruncationSet ({2} : Set ℕ+) :=
  fun h => by simpa using h 2 rfl 1 (one_dvd 2)

/-- The big Witt vector of `ℤ` for all positive integers with coordinates `a_n = n`. -/
private def idVector : BigWittVector (Set.univ : Set ℕ+) ℤ :=
  fun n => ((n : ℕ+) : ℤ)

example : ghostComponent isTruncationSet_univ idVector ⟨1, trivial⟩ = 1 := by
  decide

example : ghostComponent isTruncationSet_univ idVector ⟨2, trivial⟩ = 5 := by
  decide

example : ghostComponent isTruncationSet_univ idVector ⟨3, trivial⟩ = 10 := by
  decide

example : BigWittVector.map (RingHom.id ℤ) idVector = idVector :=
  rfl

end MathlibExtTest.RingTheory.BigWittVectors
