/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Rearrangement.GenomeTables
import Mathlib.Data.Fin.VecNotation

open Cslib.Bioinformatics.Rearrangement
open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome)

-- Two genes with the head of gene 0 (extremity 1) next to the tail of gene 1 (extremity 2). The
-- adjacency fills both cells of the middle column; the outer extremities 0 and 3 are telomeres.
private def linearTables : GenomeTables (N := 2) (SimpleGraph.fromEdgeSet {s(1, 2)}) where
  isGenome := by simp only [IsGenome, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]; decide
  width := 3
  first := ![0, 1, 3]
  second := ![none, some 2, none]
  adj_of_second_eq_some := by
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]; decide
  not_adj_of_second_eq_none := by
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]; decide
  existsUnique_of_adj := by
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, ExistsUnique]; decide
  existsUnique_of_not_adj := by
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, ExistsUnique]; decide
  index := ![fun head => if head then 1 else 0, fun head => if head then 2 else 1]
  index_spec := by decide

-- Three columns for four extremities: the bound `2 * N` is not attained when there is an adjacency.
example : linearTables.width = 3 ∧ linearTables.width < 2 * 2 := by decide

-- With no gene, both tables have no column.
example {G : SimpleGraph (Fin (2 * 0))} (T : GenomeTables G) : T.width = 0 :=
  Nat.le_zero.1 T.width_le

-- An extremity in two adjacencies has no place in the tables.
example : IsEmpty (GenomeTables (N := 2) (SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2)})) :=
  ⟨fun T => absurd (T.isGenome 0 1 2 (by simp) (by simp)) (by decide)⟩
