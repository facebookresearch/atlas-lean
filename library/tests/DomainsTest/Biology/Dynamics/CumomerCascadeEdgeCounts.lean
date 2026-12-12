/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.CumomerCascadeEdgeCounts

/-!
# Tests for edge counts on the weight levels of the cumomer cascade

On pools `{0, 1, 2}` and `{10, 20}` with identity atom maps, weight level 2 has three
unimolecular edges, four assembly and four splitting edges, and ten product nodes, with
remaining nodes such as `{0, 10}` fed from strictly lower levels; weight level 1 is the
atom transition network with five edges on five nodes.

Source: M. Weitzel, W. Wiechert, K. Nöh, "The topology of metabolic isotope labeling
networks", BMC Bioinformatics 8 (2007), 315, https://doi.org/10.1186/1471-2105-8-315,
Definitions 1, 2 and 4, Lemma 2 and the appendix proof of Lemma 1.
-/

namespace DomainsTest.Biology.CumomerCascadeEdgeCounts

open WantedExt.Biology.CumomerCascadeEdgeCountsWanted

private def poolA : Finset ℕ := {0, 1, 2}

private def poolB : Finset ℕ := {10, 20}

private def embA : ℕ ↪ ℕ := Function.Embedding.refl ℕ

private def embB : ℕ ↪ ℕ := Function.Embedding.refl ℕ

private theorem hdisjointAB : Disjoint (poolA.map embA) (poolB.map embB) := by
  decide

private theorem levelTwo :
    let C := poolA.map embA ∪ poolB.map embB
    let E := assemblyEdges poolA poolB embA embB 2
    (unimolecularEdges poolA embA 2).card = poolA.card.choose 2 ∧
    E.card = poolA.card.choose 2 + poolB.card.choose 2 ∧
    (splittingEdges poolA poolB embA embB 2).card =
      poolA.card.choose 2 + poolB.card.choose 2 ∧
    (∀ pool : Finset ℕ, (pool.powersetCard 2).card = pool.card.choose 2) ∧
    (C.powersetCard 2).card = (poolA.card + poolB.card).choose 2 ∧
    poolA.card.choose 2 + poolB.card.choose 2 ≤ (poolA.card + poolB.card).choose 2 ∧
    E.card ≤ (C.powersetCard 2).card ∧
    (∀ labels ∈ C.powersetCard 2 \ E.image Prod.snd,
      (assemblyInputs poolA poolB embA embB labels).Nonempty ∧
      ∀ inputs ∈ assemblyInputs poolA poolB embA embB labels,
        0 < inputs.1.card ∧ inputs.1.card < 2 ∧
        0 < inputs.2.card ∧ inputs.2.card < 2 ∧
        inputs.1.card + inputs.2.card = 2) :=
  edge_counts_on_weight_levels poolA poolB embA embB hdisjointAB 2 (by decide)

private theorem levelOne :
    let C := poolA.map embA ∪ poolB.map embB
    let E := assemblyEdges poolA poolB embA embB 1
    (unimolecularEdges poolA embA 1).card = poolA.card.choose 1 ∧
    E.card = poolA.card.choose 1 + poolB.card.choose 1 ∧
    (splittingEdges poolA poolB embA embB 1).card =
      poolA.card.choose 1 + poolB.card.choose 1 ∧
    (∀ pool : Finset ℕ, (pool.powersetCard 1).card = pool.card.choose 1) ∧
    (C.powersetCard 1).card = (poolA.card + poolB.card).choose 1 ∧
    poolA.card.choose 1 + poolB.card.choose 1 ≤ (poolA.card + poolB.card).choose 1 ∧
    E.card ≤ (C.powersetCard 1).card ∧
    (∀ labels ∈ C.powersetCard 1 \ E.image Prod.snd,
      (assemblyInputs poolA poolB embA embB labels).Nonempty ∧
      ∀ inputs ∈ assemblyInputs poolA poolB embA embB labels,
        0 < inputs.1.card ∧ inputs.1.card < 1 ∧
        0 < inputs.2.card ∧ inputs.2.card < 1 ∧
        inputs.1.card + inputs.2.card = 1) :=
  edge_counts_on_weight_levels poolA poolB embA embB hdisjointAB 1 (by decide)

example : (unimolecularEdges poolA embA 2).card = 3 := by
  have h := levelTwo.1
  rw [h]
  decide

example : (assemblyEdges poolA poolB embA embB 2).card = 4 := by
  have h := levelTwo.2.1
  rw [h]
  decide

example : (splittingEdges poolA poolB embA embB 2).card = 4 := by
  have h := levelTwo.2.2.1
  rw [h]
  decide

example : ((poolA.map embA ∪ poolB.map embB).powersetCard 2).card = 10 := by
  have h := levelTwo.2.2.2.2.1
  rw [h]
  decide

example : ((poolA.map embA ∪ poolB.map embB).powersetCard 2).card =
    (poolA.map embA ∪ poolB.map embB).card.choose 2 :=
  levelTwo.2.2.2.1 (poolA.map embA ∪ poolB.map embB)

example : poolA.card.choose 2 + poolB.card.choose 2 ≤ (poolA.card + poolB.card).choose 2 :=
  levelTwo.2.2.2.2.2.1

example : poolA.card.choose 2 + poolB.card.choose 2 < (poolA.card + poolB.card).choose 2 := by
  decide

example : (assemblyEdges poolA poolB embA embB 2).card ≤
    ((poolA.map embA ∪ poolB.map embB).powersetCard 2).card :=
  levelTwo.2.2.2.2.2.2.1

private theorem rem_mem : ({0, 10} : Finset ℕ) ∈
    (poolA.map embA ∪ poolB.map embB).powersetCard 2 \
      (assemblyEdges poolA poolB embA embB 2).image Prod.snd := by
  decide

private theorem rem_all : ∀ labels ∈ (poolA.map embA ∪ poolB.map embB).powersetCard 2 \
    (assemblyEdges poolA poolB embA embB 2).image Prod.snd,
    (assemblyInputs poolA poolB embA embB labels).Nonempty ∧
    ∀ inputs ∈ assemblyInputs poolA poolB embA embB labels,
      0 < inputs.1.card ∧ inputs.1.card < 2 ∧
      0 < inputs.2.card ∧ inputs.2.card < 2 ∧
      inputs.1.card + inputs.2.card = 2 :=
  levelTwo.2.2.2.2.2.2.2

example : (assemblyInputs poolA poolB embA embB {0, 10}).Nonempty :=
  (rem_all {0, 10} rem_mem).1

private theorem wit_mem : (({0}, {10}) : Finset ℕ × Finset ℕ) ∈
    assemblyInputs poolA poolB embA embB {0, 10} := by
  decide

example : 0 < ({0} : Finset ℕ).card ∧ ({0} : Finset ℕ).card < 2 ∧
    0 < ({10} : Finset ℕ).card ∧ ({10} : Finset ℕ).card < 2 ∧
    ({0} : Finset ℕ).card + ({10} : Finset ℕ).card = 2 :=
  (rem_all {0, 10} rem_mem).2 (({0}, {10}) : Finset ℕ × Finset ℕ) wit_mem

example : (assemblyEdges poolA poolB embA embB 1).card = 5 := by
  have h := levelOne.2.1
  rw [h]
  decide

example : ((poolA.map embA ∪ poolB.map embB).powersetCard 1).card = 5 := by
  have h := levelOne.2.2.2.2.1
  rw [h]
  decide

end DomainsTest.Biology.CumomerCascadeEdgeCounts
