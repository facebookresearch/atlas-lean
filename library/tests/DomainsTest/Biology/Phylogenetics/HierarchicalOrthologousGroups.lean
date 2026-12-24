/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.HierarchicalOrthologousGroups

/-!
# Tests for hierarchical orthologous groups

Two species `a = 0` and `b = 1` and five genes: a duplication at the root of a single gene tree has
three children, the speciation nodes `{0, 1}` and `{2, 3}` (genes `0` and `2` of `a`, genes `1` and
`3` of `b`) and the gene `4` of `a`. For the range of both species, the nodes of `N_R` are the two
speciation nodes, genes of the two groups are not orthologous, gene `4` lies in no hierarchical
orthologous group and is not a vertex of `O_R`, gene `0` is a vertex of `O_R` within distance `2`
of gene `1`, and `O_R` has exactly two connected components. For the range of `a` alone, `N_R` is
empty.
-/

namespace DomainsTest.Biology.Phylogenetics.HierarchicalOrthologousGroups

open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.HierarchicalOrthologousGroups

/-- The clusters of the gene tree: a duplication at the root above two speciation nodes and gene
`4`. -/
def forest : Finset (Finset (Fin 5)) := {Finset.univ, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}, {4}}

/-- The speciation nodes. -/
def speciations : Finset (Finset (Fin 5)) := {{0, 1}, {2, 3}}

/-- The species tree on two species. -/
def species : Finset (Finset (Fin 2)) := {Finset.univ, {0}, {1}}

/-- Genes `0`, `2` and `4` belong to species `0`, genes `1` and `3` to species `1`. -/
def speciesOf (g : Fin 5) : Fin 2 := ⟨g.val % 2, Nat.mod_lt _ two_pos⟩

theorem isGeneForest_forest : IsGeneForest forest := ⟨by decide, by decide, by decide⟩

theorem isReconciled : IsReconciled forest speciations species speciesOf := by
  unfold IsReconciled
  decide

theorem isHierarchy_species : IsHierarchy Finset.univ species :=
  ⟨by decide, by decide, by decide, by decide⟩

example : groupRoots speciations speciesOf Finset.univ = {{0, 1}, {2, 3}} := by decide

example : groupRoots speciations speciesOf {0} = ∅ := by decide

theorem adj_zero_one : (orthologyGraph forest speciations).Adj 0 1 := by
  unfold orthologyGraph
  decide

/-- Genes `0` and `3` descend from the duplication: they are paralogs. -/
example : ¬(orthologyGraph forest speciations).Adj 0 3 := by
  unfold orthologyGraph
  decide

/-- Gene `4` lies in no hierarchical orthologous group, so it is not a vertex of `O_R`. -/
example : 4 ∉ orthologyVertices forest speciations speciesOf Finset.univ :=
  (hierarchicalOrthologousGroups isGeneForest_forest isReconciled isHierarchy_species
    (by decide : Finset.univ ∈ species)).2.1 4 (by decide)

/-- The orthology graph of the range of both species has exactly two connected components. -/
example : Nat.card (rangeOrthologyGraph forest speciations speciesOf Finset.univ).ConnectedComponent
    = 2 := by
  obtain ⟨e, -⟩ := (hierarchicalOrthologousGroups isGeneForest_forest isReconciled
    isHierarchy_species (by decide : Finset.univ ∈ species)).2.2.1
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

/-- Genes of the two hierarchical orthologous groups are not orthologous. -/
example : ¬(orthologyGraph forest speciations).Adj 0 2 :=
  (hierarchicalOrthologousGroups isGeneForest_forest isReconciled isHierarchy_species
    (by decide : Finset.univ ∈ species)).1.2.2.2 {0, 1} (by decide) {2, 3} (by decide)
    (by decide) 0 (by decide) 2 (by decide)

theorem mem_orthologyVertices_zero : (0 : Fin 5) ∈ orthologyVertices forest speciations speciesOf
    Finset.univ := ⟨Finset.mem_univ _, 1, Finset.mem_univ _, adj_zero_one⟩

theorem mem_orthologyVertices_one : (1 : Fin 5) ∈ orthologyVertices forest speciations speciesOf
    Finset.univ := ⟨Finset.mem_univ _, 0, Finset.mem_univ _, adj_zero_one.symm⟩

/-- Genes `0` and `1`, joined in `O_R`, are within distance `2`. -/
example : (rangeOrthologyGraph forest speciations speciesOf Finset.univ).edist
    ⟨0, mem_orthologyVertices_zero⟩ ⟨1, mem_orthologyVertices_one⟩ ≤ 2 :=
  (hierarchicalOrthologousGroups isGeneForest_forest isReconciled isHierarchy_species
    (by decide : Finset.univ ∈ species)).2.2.2 _ _
    (SimpleGraph.Adj.reachable (G := rangeOrthologyGraph forest speciations speciesOf Finset.univ)
      adj_zero_one)

end DomainsTest.Biology.Phylogenetics.HierarchicalOrthologousGroups
