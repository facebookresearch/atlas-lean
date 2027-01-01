/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.NestedPerfectPhylogenyMixture

/-!
# Characterization of ENPPM solutions

A matrix `F` in `[0,1]^{n x m}` gives, for each of `n` cells, the fraction of its mitochondrial
genomes carrying each of `m` mitochondrial mutations. The exact nested perfect phylogeny mixture
(ENPPM) problem asks for a factorization `F = UB` into a mixture matrix `U` and the clone matrix
`B` of a mitochondrial clone tree `S` such that the binarization of the clone part of `U` is
explained by a cell lineage tree `T` (a directed perfect phylogeny) whose order on the clones
extends the order of `S` (`AdmitsENPPMSolution`, defined in
`Domains.Biology.Phylogenetics.NestedPerfectPhylogenyMixture`). This file states the
characterization of its solutions by the binarization of `F` and a strict sum condition on a
spanning arborescence of the ancestry graph.

## References

* P. Sashittal, V. Chen, A. Pasarkar, B. J. Raphael, "Joint inference of cell lineage and
  mitochondrial evolution from single-cell sequencing data", Bioinformatics (2024), Section 2,
  Definition 1 and Problem 2.2, and Section 3, Theorem 2,
  <https://doi.org/10.1093/bioinformatics/btae231>.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.NestedPerfectPhylogenyMixtureWanted

open WantedExt.Biology.PerfectPhylogenyMixtureWanted
open Domains.Biology.CancerGenomics.DolloReduction
open Domains.Biology.Phylogenetics.NestedPerfectPhylogenyMixture

/-- **Characterization of ENPPM solutions**: For a real frequency matrix `F` with every entry in
`[0,1]`, `F` admits a solution to the ENPPM problem iff

1. the binarization of `F` (entry `1` where `0 < f_{i,j}`, else `0`) has a directed perfect
   phylogeny, and
2. the ancestry graph `G` of `F` has a spanning arborescence `H` rooted at `0` (a rooted tree at
   `0` all of whose edges are edges of `G`) such that, in every cell `i`,
   `∑_{j' ∈ δ⁺_H(0)} f_{i,j'} ≤ 1`, and for every mutation `j` (vertex `j + 1`),
   `f_{i,j} > ∑_{j' ∈ δ⁺_H(j + 1)} f_{i,j'}` if `f_{i,j} > 0` and
   `∑_{j' ∈ δ⁺_H(j + 1)} f_{i,j'} = 0` if `f_{i,j} = 0`.

The inequality at the root, which is the sum condition of the perfect phylogeny mixture problem
at the root (`f_{i,0} := 1`), is not in the strict conditions on the mutations. Without it the
equivalence fails: the one-cell matrix `F = (0.7 0.7)` satisfies 1 and the strict conditions
with the arborescence `0 → 1`, `0 → 2`, but admits no ENPPM solution.

Source: P. Sashittal, V. Chen, A. Pasarkar, B. J. Raphael, "Joint inference of cell lineage and
mitochondrial evolution from single-cell sequencing data", Bioinformatics (2024), Section 2,
Definition 1 and Problem 2.2, and Section 3, Theorem 2,
https://doi.org/10.1093/bioinformatics/btae231. -/
public theorem_wanted admitsENPPMSolution_iff {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ)
    (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1) :
    AdmitsENPPMSolution F ↔
      HasPerfectPhylogeny (fun i j => decide (0 < F i j)) ∧
      ∃ H : Fin (m + 1) → Fin (m + 1) → Prop,
        ({ Adj := H } : Digraph (Fin (m + 1))).IsRootedTree 0 ∧
        (∀ j j', H j j' → AncestryGraph F j j') ∧
        (∀ i, ∑ j' ∈ children H 0, extFreq F i j' ≤ 1) ∧
        ∀ i (j : Fin m),
          (0 < F i j → ∑ j' ∈ children H j.succ, extFreq F i j' < F i j) ∧
          (F i j = 0 → ∑ j' ∈ children H j.succ, extFreq F i j' = 0)

end WantedExt.Biology.Phylogenetics.NestedPerfectPhylogenyMixtureWanted
