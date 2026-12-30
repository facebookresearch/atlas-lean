/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.BagDifference

namespace Cslib.Databases.BagDifferenceTests

open BagRelation

-- Both attributes and values range over the natural numbers.
private def row (n : ℕ) : Tuple.Over ℕ ({7} : Finset ℕ) :=
  ⟨fun a => if a = 7 then some n else none, by
    intro a
    by_cases h : a = 7 <;> simp [h]⟩

private noncomputable def copies (n : ℕ) : BagRelation ℕ ({7} : Finset ℕ) :=
  Finsupp.single (row 3) n

-- Overlapping supports can leave several copies of a common tuple.
example : difference (copies 5) (copies 2) (row 3) = 3 ∧
    row 3 ∈ (difference (copies 5) (copies 2)).support := by
  simp [copies, Finsupp.mem_support_iff]

example : difference (copies 2) (copies 2) (row 3) = 0 ∧
    difference (copies 2) (copies 5) (row 3) = 0 := by
  simp [copies]

example : distinct (copies 5) (row 3) = 1 ∧ distinct (copies 5) (row 4) = 0 := by
  have h : row 4 ≠ row 3 := by
    intro he
    have := congrArg (fun t : Tuple.Over ℕ ({7} : Finset ℕ) => t.val 7) he
    simp [row] at this
  simp [copies, Finsupp.single_eq_of_ne h]

example : distinct (distinct (copies 5)) (row 3) = 1 ∧
    (distinct (copies 5)).support = (copies 5).support := by
  simp [copies]

-- Even with no values, the empty schema admits the everywhere-undefined tuple.
private def emptyRow : Tuple.Over Empty (∅ : Finset ℕ) :=
  ⟨fun _ => none, by simp [Tuple.IsOver]⟩

example : let r : BagRelation Empty (∅ : Finset ℕ) := Finsupp.single emptyRow 3
    difference r (distinct r) emptyRow = 2 := by
  simp

end Cslib.Databases.BagDifferenceTests
