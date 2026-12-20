/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.USTAR
public import Domains.Biology.PopulationGenetics.TaxonDeletion
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-! # USTAR consistency and identifiability from gene-tree split probabilities -/

@[expose] public section

open Convexity Finset
open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.PopulationGenetics.TaxonDeletion (Admissible)
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open WantedExt.Biology.InternodeDistanceVarianceWanted

namespace Domains.Biology.Phylogenetics.USTAR

/-- **USTAR consistency and identifiability from split probabilities.** On any finite taxon
set, each taxon labels one leaf and contributes one lineage per gene. Internal lengths are in
coalescent units; zero lengths encode contractions, not edges of the represented tree. The
stored root length is irrelevant. The four assertions are:

1. Under the multispecies coalescent the mean unrooted gene distance, counting edges, fits
   exactly the unrooted species topology, including multifurcating species trees.
2. For a binary species tree (positive non-root internal lengths), applying any method exact
   on tree metrics and continuous at binary ones to the sample average recovers the unrooted
   topology with probability tending to one for independent genes. This also holds for
   neighbor joining (NJst), with no restriction on the taxon count.
3. Any two distributions on gene trees with the same probabilities for all edge splits have
   the same expected distance matrix. Rooted hierarchies are representatives: both observables
   depend only on their unrooted splits, and no binary or coalescent assumption is needed.
4. Two species trees, possibly multifurcating, inducing the same gene split probabilities
   under the multispecies coalescent have the same unrooted topology.

Source: [E. S. Allman, J. H. Degnan and J. A. Rhodes, *Species tree inference from gene splits
by Unrooted STAR methods*, arXiv (2016) (§3, Theorems 4.1–4.2 and 5.1,
Corollary 5.2)][allman2016ustar] (not read; unverified). Published version: [E. S. Allman,
J. H. Degnan and J. A. Rhodes, *Species Tree Inference from Gene Splits by Unrooted STAR
Methods*, IEEE/ACM Transactions on Computational Biology and Bioinformatics 15 (2018)
(pp. 337–342)][allman2018ustar] (not read; unverified). -/
public theorem_wanted consistency_and_identifiability_from_split_probabilities (n : ℕ) :
    let msc := fun (σ : SpeciesTree n) (G : Finset (Finset (Fin n))) => geneTreeProb σ (· = G)
    let model := fun σ : SpeciesTree n => WellFormed σ ∧ ∀ t ∈ branchLengths (fun _ => 0) σ, 0 ≤ t
    (∀ σ, model σ → FitsTopology (expectedInternodeDistance (msc σ)) (contractedClusters σ)) ∧
    (∀ σ : SpeciesTree n, Admissible σ →
      (∀ M, IsUSTARMethod (n := n) M → ConsistentAt σ fun d =>
        unrootedSplits (M d).val = unrootedSplits σ.clusters) ∧
      ConsistentAt σ (NJRecovers σ.clusters)) ∧
    (∀ μ ν : StdSimplex ℝ (Finset (Finset (Fin n))),
      (∀ G ∈ μ.weights.support, IsHierarchy univ G) →
      (∀ G ∈ ν.weights.support, IsHierarchy univ G) →
      splitMarginals μ.weights = splitMarginals ν.weights →
      expectedInternodeDistance μ.weights = expectedInternodeDistance ν.weights) ∧
    (∀ σ τ, model σ → model τ → splitMarginals (msc σ) = splitMarginals (msc τ) →
      unrootedSplits (contractedClusters σ) = unrootedSplits (contractedClusters τ))

end Domains.Biology.Phylogenetics.USTAR
