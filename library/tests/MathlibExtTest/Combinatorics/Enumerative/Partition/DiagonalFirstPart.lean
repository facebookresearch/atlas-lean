/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences
import Mathlib.Data.Finset.NatAntidiagonal

namespace MetaMathlibExt

open Finset

private abbrev multiplicities (k : ℕ) : ℕ := [0, 1, 1, 0, 2].getD k 0

private def paperPartition : Nat.Partition 21 :=
  ⟨{7, 7, 4, 1, 1, 1}, by decide +kernel, by decide⟩

-- The row lengths in Figure 3 give largest part 7. Diagonal 7 contains two cells and
-- diagonal 8 contains one. The four permissible endpoints are 4, 6, 7, and 8.
example : diagonalSequence paperPartition.parts 7 = 2 ∧
    diagonalSequence paperPartition.parts 8 = 1 ∧ paperPartition.parts.sup = 7 ∧
    (Icc 1 5).image (fun j => 4 + ∑ i ∈ Icc j 4, multiplicities i) = {4, 6, 7, 8} := by
  have hsort : paperPartition.parts.sort (· ≥ ·) = [7, 7, 4, 1, 1, 1] := by
    change (([7, 7, 4, 1, 1, 1] : List ℕ) : Multiset ℕ).sort (· ≥ ·) = _
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (by decide)
  have hdiagram : YoungDiagram.ofPartition paperPartition =
      YoungDiagram.ofRowLens [7, 7, 4, 1, 1, 1] (List.sortedGE_iff_pairwise.mpr (by decide)) := by
    unfold YoungDiagram.ofPartition
    congr 1
  rw [diagonalSequence_succ_eq_card paperPartition 6, diagonalSequence_succ_eq_card paperPartition 7,
    hdiagram]
  decide +kernel

-- The empty partition has largest part zero, the only allowed endpoint at height zero.
example : (Nat.Partition.indiscrete 0).parts.sup ∈
    (Icc 1 1).image (fun j => 0 + ∑ _i ∈ Icc j 0, (17 : ℕ)) := by
  decide +kernel

private def maximal : Nat.Partition 21 :=
  ⟨{8, 6, 4, 3}, by decide +kernel, by decide⟩

-- Apply the public theorem to the maximal partition from the same figure.
example : maximal.parts.sup ∈ (Icc 1 5).image (fun j => 4 + ∑ i ∈ Icc j 4, multiplicities i) := by
  apply sup_parts_mem_diagonalFirstPartSet maximal 4 multiplicities
  have hparts : (↑(diagonalMaxPartition 4 multiplicities) : Multiset ℕ) = maximal.parts := by
    rw [diagonalMaxPartition_four_example]
    rfl
  obtain ⟨hmax, hmin, _⟩ := diagonalSequence_max_eq_min_and_multiset 4 multiplicities
  rw [← hparts]
  exact hmax.trans hmin

end MetaMathlibExt
