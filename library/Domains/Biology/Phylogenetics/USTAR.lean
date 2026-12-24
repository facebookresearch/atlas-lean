/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.NeighborJoining
public import Domains.Biology.Phylogenetics.WeightedSplitRestriction
public import Domains.Biology.PopulationGenetics.Coalescent.CompactCoalescentHistories
public import Domains.Biology.PopulationGenetics.InternodeDistanceVarianceModel

/-!
# Species trees from gene-tree split probabilities

A hierarchy represents a tree with a choice of root. Its unordered edge splits forget that
choice: the two edges incident to a binary root give a single edge after suppressing the root.
Thus neither the observed distances nor the reported topology requires a gene-tree rooting.

For the multispecies coalescent we encode a multifurcation by a binary refinement with zero
time on the inserted edges. No merger occurs on such an edge: the daughter lineages enter the
same population together. Only the positive internal edges survive in the topology to recover.
-/

@[expose] public section

open Filter Finset Topology
open Cslib.Bioinformatics.Phylogenetics.NeighborJoining
open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.PopulationGenetics.CompactCoalescentHistories (branchLength)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Phylogenetics.Supertree
open WantedExt.Biology.InternodeDistanceVarianceWanted

noncomputable section

namespace Domains.Biology.Phylogenetics.USTAR

variable {n : ℕ}

/-- Clusters left after contracting zero-time internal edges of a well-formed species tree
with nonnegative internal lengths. The full cluster is retained regardless of the unused root
length. The dummy pendant lengths of one keep every singleton; they do not enter the law. -/
def contractedClusters (σ : SpeciesTree n) : Finset (Finset (Fin n)) := by
  classical
  exact σ.clusters.filter fun A => A = univ ∨ 0 < branchLength σ (fun _ => 1) A

/-- The USTAR dissimilarity for masses `μ` on gene hierarchies: weight each unrooted
unit-edge path length by the mass of its tree. The formula also accepts arbitrary real
weights, giving an expectation when the weights constitute a probability distribution.

Source: [E. S. Allman, J. H. Degnan and J. A. Rhodes, *Species tree inference from gene
splits by Unrooted STAR methods*, arXiv (2016) (§3)][allman2016ustar] (not read; unverified). -/
def expectedInternodeDistance (μ : Finset (Finset (Fin n)) → ℝ) (a b : Fin n) : ℝ :=
  ∑ G, μ G * internodeDistance G a b

/-- Total mass of trees displaying the split with side `A`. On a probability distribution
supported on gene hierarchies this gives the split probabilities, indexed by either side;
the empty and full sides both give zero. -/
def splitMarginals (μ : Finset (Finset (Fin n)) → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ G, if {A, univ \ A} ∈ unrootedSplits G then μ G else 0

/-- For a hierarchy `H`, the matrix `d` is a path metric on precisely its unrooted topology:
the positive split lengths correspond to all and only the edges, including pendant edges.
Each separating edge contributes once to the path, from the side containing the first leaf. -/
def FitsTopology (d : Fin n → Fin n → ℝ) (H : Finset (Finset (Fin n))) : Prop :=
  ∃ T : SplitTree (Fin n), SplitTree.pathLength T = d ∧
    ∀ A, 0 < T.val A ↔ {A, univ \ A} ∈ unrootedSplits H

/-- Conditions on a distance method, whose output represents an unrooted tree by any rooting.
It returns the fitting topology on every tree metric. At metrics of binary trees the output
topology is locally constant among dissimilarities (symmetric nonnegative arrays with zero
diagonal), i.e. continuous for the discrete topology on unrooted trees. -/
def IsUSTARMethod (M : (Fin n → Fin n → ℝ) → {H // IsHierarchy (univ : Finset (Fin n)) H}) :
    Prop :=
  (∀ H, IsHierarchy univ H → ∀ d, FitsTopology d H → unrootedSplits (M d).val = unrootedSplits H) ∧
  ∀ H, IsBinaryHierarchy univ H → ∀ d, FitsTopology d H →
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : Fin n → Fin n → ℝ, (∀ x, δ x x = 0) →
      (∀ x y, 0 ≤ δ x y ∧ δ x y = δ y x) → (∀ x y, |δ x y - d x y| < ε) →
      unrootedSplits (M δ).val = unrootedSplits (M d).val

/-- Under the multispecies coalescent on `σ` with nonnegative internal lengths, the probability
of success on the empirical mean of the unit-edge gene distances tends to one as the number
of independent loci tends to infinity. At sample size zero the mean is zero by convention. -/
def ConsistentAt (σ : SpeciesTree n) (success : (Fin n → Fin n → ℝ) → Prop) : Prop := by
  classical
  exact Tendsto (fun m : ℕ => ∑ sample : Fin m → Finset (Finset (Fin n)),
    if success (internodeEstimator sample) then geneSampleProb σ sample else 0) atTop (𝓝 1)

/-- Neighbor joining on `d` can finish and every complete run, regardless of ties, gives the
unrooted splits of the hierarchy `H`. A run records the joined clusters, so the singleton
clusters supply the pendant edges. For at most three leaves the initial state is final. -/
def NJRecovers (H : Finset (Finset (Fin n))) (d : Fin n → Fin n → ℝ) : Prop :=
  (∃ S D C, NJRun d S D C ∧ S.card ≤ 3) ∧
    ∀ S D C, NJRun d S D C → S.card ≤ 3 →
      unrootedSplits (C ∪ univ.image (fun x : Fin n => {x})) = unrootedSplits H

end Domains.Biology.Phylogenetics.USTAR
