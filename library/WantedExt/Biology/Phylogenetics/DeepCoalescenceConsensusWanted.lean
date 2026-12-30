/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.MECWordRAM
public import Domains.Biology.ComputationalBiology.GeneDuplicationTriples

/-!
# Deep coalescence consensus trees

A single numbering convention serves both for comparing clusters across trees and for giving
an algorithm the trees as parent arrays. Only the leaf numbers carry biological labels.
The algorithm receives neither the LCA maps nor the consensus clusters.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.DeepCoalescenceConsensus

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted
open WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted (leafClusters)
open Cslib.Computability.Machines.MECWordRAM

/-- A rooted binary tree with the first `m` vertices as its taxa, each occurring once.
There are `m - 1` internal vertices, numbered in any order. A single taxon gives a one-vertex
tree; for `m = 0` there is no vertex that could be the root. -/
abbrev TaxonTree (m : ℕ) :=
  {T : RootedBinTree (Fin (2 * m - 1)) // ∀ v, T.IsLeaf v ↔ v.val < m}

variable {n m : ℕ}

/-- Every set of descendant leaves occurring in all the gene trees occurs in `S`.
This includes singletons and the full set of taxa. -/
def HasConsensusClusters (T : Fin n → TaxonTree m) (S : TaxonTree m) : Prop :=
  ∀ A, (∀ i, A ∈ leafClusters (T i).val) → A ∈ leafClusters S.val

/-- `k` is the total length of the images of the gene edges under LCA reconciliation.
The leaf map is the identity because the trees have the same numbered leaves. The cost `dc`
counts only *extra* lineages: to count all crossings, restore one per species edge per tree.
Indeed, the gene root maps to the species root, and the path to each taxon maps to a sequence
of paths covering the species path to that taxon. Thus every one of the `2 * m - 2` species
edges is crossed at least once. Repeated gene trees contribute with their multiplicity. -/
def HasTotalCost (T : Fin n → TaxonTree m) (S : TaxonTree m) (k : ℕ) : Prop :=
  ∃ M : Fin n → Fin (2 * m - 1) → Fin (2 * m - 1),
    (∀ i, IsLCAReconciliation (T i).val S.val id (M i)) ∧
    k = ∑ i, (dc (T i).val S.val (M i) + (2 * m - 2))

/-- Parent array with zero at the root and one plus the parent index elsewhere.
An index beyond the array reads as zero. -/
def parentWord (S : TaxonTree m) (j : ℕ) : ℕ :=
  if h : j < 2 * m - 1 then
    ((S.val.parent ⟨j, h⟩).map fun v => v.val + 1).getD 0
  else 0

/-- Read-only word-RAM input. The two counts are the number of genes and the number of taxa.
`row i j` reads vertex `j` of gene tree `i`; `allele` reads vertex `j` of the candidate tree,
ignoring `i`. Invalid array indices and the unused `depth` field return zero. -/
def ramInput (T : Fin n → TaxonTree m) (S : TaxonTree m) : InputField → ℕ → ℕ → ℕ
  | .rowCount, _, _ => n
  | .siteCount, _, _ => m
  | .row, i, j => if h : i < n then parentWord (T ⟨i, h⟩) j else 0
  | .allele, _, j => parentWord S j
  | .depth, _, _ => 0

/-- **Pareto property of deep coalescence consensus.** For a nonempty profile of `n` rooted
binary gene trees on the same `m` taxa, every rooted binary species tree minimizing the sum
of the LCA path lengths contains every cluster common to the profile.

Moreover, one word-RAM program, given the profile and any candidate species tree, returns a
species tree containing all those clusters. If the candidate omitted even one, the output has
strictly smaller total cost. The program must halt within `C * (n * m + m ^ 2)` steps, leaving
the output parent array in memory starting at address zero. The word width is the base-two
logarithm of `n * m + m ^ 2`, rounded down, plus a constant `c`. The RAM and array conventions
specify how the time bound is interpreted here.

Source: ATLAS, *Pareto property of the deep coalescence consensus problem* (Definitions and
Theorem). The page attributes the result to [H. T. Lin, J. G. Burleigh and O. Eulenstein,
*Consensus properties for the deep coalescence problem and their application for scalable tree
search* (Definitions 1–7, Lemmas 1–5, Theorem 1 and
Algorithm 1) (not read; unverified)][lin2012consensus]. -/
public theorem_wanted pareto_and_consensus_algorithm :
    (∀ n m : ℕ, 0 < n → ∀ (T : Fin n → TaxonTree m) (S : TaxonTree m) (k : ℕ),
      HasTotalCost T S k → (∀ R l, HasTotalCost T R l → k ≤ l) → HasConsensusClusters T S) ∧
    ∃ (program : List Instruction) (c C : ℕ), ∀ n m : ℕ, 0 < n →
      ∀ (T : Fin n → TaxonTree m) (S : TaxonTree m),
        let size := n * m + m ^ 2
        let state := run (2 ^ (Nat.log2 size + c)) program (ramInput T S) (C * size)
        state.halted = true ∧ ∃ R : TaxonTree m,
          (∀ j < 2 * m - 1, state.memory j = parentWord R j) ∧ HasConsensusClusters T R ∧
          (¬ HasConsensusClusters T S →
            ∃ k l, HasTotalCost T S k ∧ HasTotalCost T R l ∧ l < k)

end WantedExt.Biology.Phylogenetics.DeepCoalescenceConsensus
