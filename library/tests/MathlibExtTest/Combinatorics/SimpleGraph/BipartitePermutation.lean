/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.BipartitePermutation

namespace BipartitePermutationTest
open SimpleGraph.BipartitePermutation Finset

-- The six-vertex ladder: two squares sharing the middle rung. Both coordinates
-- use 0 through 5. Tied left or right boundaries of distinct rows do not collapse.
private abbrev ladder (a y : Fin 3) := a.val ≤ y.val + 1 ∧ y.val ≤ a.val + 1
private abbrev pos (b : Bool) := endpoint ladder Fin.val Fin.val b
private theorem strongLadder : Strong ladder Fin.val Fin.val :=
  (checkStrong_iff ..).mp (by decide +kernel)
example : pos false (.inl 0) = 0 ∧ pos false (.inl 1) = 1 ∧ pos false (.inl 2) = 3 ∧
    pos true (.inl 0) = 2 ∧ pos true (.inl 1) = 4 ∧ pos true (.inl 2) = 5 := by decide +kernel
example : IsPermutation (graph ladder) := (permutation_iff_strong _).mpr ⟨_, _, strongLadder⟩
example : Diagram (graph ladder) (pos false) (pos true) := diagram_of_strong strongLadder
example : checkStrong ladder (fun _ => 0) Fin.val = false := by decide +kernel

-- Isolated column 1 lies between the two neighbors of row 0 in the supplied
-- strong order. It must not acquire an edge merely because it lies between them.
-- Rows 0 and 1 are twins; row 2 is in a separate edge component; row 3 is isolated.
private abbrev sparse (a y : Fin 4) :=
  (a.val < 2 ∧ (y = 0 ∨ y = 2)) ∨ (a = 2 ∧ y = 3)
example : checkStrong sparse Fin.val Fin.val = true ∧ bounds sparse Fin.val 0 = some (0, 2) ∧
    bounds sparse Fin.val 3 = none := by decide +kernel
example : ¬ Inverted (endpoint sparse Fin.val Fin.val false) (endpoint sparse Fin.val Fin.val true)
    (.inl 0) (.inr 1) := by
  intro h
  have diagram := diagram_of_strong ((checkStrong_iff sparse Fin.val Fin.val).mp (by decide))
  exact (by decide : ¬ sparse 0 1) ((diagram.2.2 _ _).mpr h)
example : ¬ OneSided sparse Fin.val := by
  intro h; exact (by decide : ¬ sparse 0 1) (h.2.1 0 0 1 2 (by decide) (by decide)
    (by decide) (by decide))

-- Consecutive rows alone do not give a one-sided certificate: removing the
-- middle singleton from a containing row leaves a nonconsecutive difference.
private abbrev nested (a : Bool) (y : Fin 3) := a = true ∨ y = 1
example : checkRange Fin.val (nested true) = true ∧ checkRange Fin.val (nested false) = true ∧
    checkRange Fin.val (fun y => nested true y ∧ ¬ nested false y) = false := by decide +kernel

-- All six possible right orders fail for C₆. The negative verdict is about
-- nonexistence of any diagram, not just failure of the input order.
private abbrev hole (a y : Fin 3) := y = a ∨ y = a + 1
example : certificates hole = ∅ := by decide +kernel
example : ¬ IsPermutation (graph hole) := by
  rw [← certificates_nonempty_iff]; decide +kernel
example : IsPermutation (graph (fun (_ : Fin 0) (_ : Fin 2) => False)) := by
  apply (permutation_iff_strong _).mpr
  exact ⟨Fin.val, Fin.val, (checkStrong_iff ..).mp (by decide +kernel)⟩

-- Raw endpoint coordinates count predecessors, not distinct smaller keys. Two tied
-- isolated rows occupy position 0; the isolated column has position 2, leaving a gap.
private abbrev emptyRel (_ : Fin 2) (_ : Fin 1) : Prop := False
example : endpoint emptyRel (fun _ => 0) Fin.val false (.inl 0) = 0 ∧
    endpoint emptyRel (fun _ => 0) Fin.val false (.inl 1) = 0 ∧
    endpoint emptyRel (fun _ => 0) Fin.val false (.inr 0) = 2 := by decide +kernel

-- No strict triples exist for a constant rank, even for this gapped subset in natural order.
example : checkRange (fun _ : Fin 3 => 0) (fun y => y ≠ 1) = true ∧
    checkRange Fin.val (fun y : Fin 3 => y ≠ 1) = false := by decide +kernel

-- `rank` counts the labels with a smaller value.
example : rank (fun i : Fin 3 => (2 - i.val : ℕ)) 0 = 2 := by decide +kernel

-- `rowOrder` sorts the ladder's rows by their first and then last neighbor.
example : rowOrder ladder Fin.val Fin.val 0 = 0 ∧ rowOrder ladder Fin.val Fin.val 1 = 1 ∧
    rowOrder ladder Fin.val Fin.val 2 = 2 := by decide +kernel

end BipartitePermutationTest
