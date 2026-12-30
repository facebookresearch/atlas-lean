/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DolloReduction
public import Domains.Biology.Phylogenetics.PerfectPhylogenyMixture

/-!
# The exact nested perfect phylogeny mixture problem

A matrix `F` in `[0,1]^{n x m}` gives, for each of `n` cells, the fraction of its mitochondrial
genomes carrying each of `m` mitochondrial mutations. The exact nested perfect phylogeny mixture
(ENPPM) problem asks for a factorization `F = UB` into a mixture matrix `U` and the clone matrix
`B` of a mitochondrial clone tree `S` such that the binarization of the clone part of `U` is
explained by a cell lineage tree `T` (a directed perfect phylogeny) whose order on the clones
extends the order of `S`. This file defines that problem (`AdmitsENPPMSolution`) with the
perfect phylogeny mixture model of `Domains.Biology.Phylogenetics.PerfectPhylogenyMixture`
and the directed perfect phylogenies (Dollo(0) phylogenies) of
`Domains.Biology.CancerGenomics.DolloReduction`.

## References

* P. Sashittal, V. Chen, A. Pasarkar, B. J. Raphael, "Joint inference of cell lineage and
  mitochondrial evolution from single-cell sequencing data", Bioinformatics (2024), Section 2,
  Definition 1 and Problem 2.2, <https://doi.org/10.1093/bioinformatics/btae231>.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.NestedPerfectPhylogenyMixture

open WantedExt.Biology.PerfectPhylogenyMixtureWanted
open Domains.Biology.CancerGenomics.DolloReduction

/-- `F` **admits a solution to the exact nested perfect phylogeny mixture (ENPPM) problem**:
there are a mixture matrix `U` (entries in `[0,1]`, rows summing to `1`), a clone tree `S` on
the vertices `{0, …, m}` (a rooted tree at `0`, `Digraph.IsRootedTree`, with the edge into
vertex `ℓ + 1` labelled by mutation `ℓ`) and a Dollo(0) phylogeny `T` on a finite node type,
with the `n` cells at its leaves and clone `ℓ + 1` arising at the node `T.gain ℓ`, such that

* `F = U * cloneMatrix S`;
* `T` explains the binarization of the clone columns of `U`: cell `i` carries clone `ℓ + 1` in
  `T` iff `0 < U i (ℓ + 1)`;
* `T` and `S` are concordant: if clone `ℓ + 1` is clone `ℓ' + 1` or an ancestor of it in `S`,
  then the node `T.gain ℓ` is the node `T.gain ℓ'` or an ancestor of it in `T`.

Column `0` of `U` is the wild-type fraction of each cell and row `0` of `cloneMatrix S` is
zero, so `F = U * cloneMatrix S` says that `F` is the product of the clone columns of `U`
(nonnegative, each row summing to at most `1`) with the clone rows of the clone matrix.
The first three conditions are those of `AdmitsPPMSolution`, kept with their witnesses `U` and
`S` so that the nesting and concordance conditions can refer to them; in particular
`AdmitsENPPMSolution F` implies `AdmitsPPMSolution F`.

Source: P. Sashittal, V. Chen, A. Pasarkar, B. J. Raphael, "Joint inference of cell lineage and
mitochondrial evolution from single-cell sequencing data", Bioinformatics (2024), Section 2,
Definition 1 and Problem 2.2, https://doi.org/10.1093/bioinformatics/btae231. -/
def AdmitsENPPMSolution {n m : ℕ} (F : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∃ (U : Matrix (Fin n) (Fin (m + 1)) ℝ) (S : Fin (m + 1) → Fin (m + 1) → Prop)
    (V : Type) (_ : Finite V) (T : DolloPhylogeny 0 (Fin n) (Fin m) V),
    IsMixtureMatrix U ∧ ({ Adj := S } : Digraph (Fin (m + 1))).IsRootedTree 0 ∧
      F = U * cloneMatrix S ∧
      T.Explains (fun i ℓ => decide (0 < U i ℓ.succ)) ∧
      ∀ ℓ ℓ' : Fin m, Relation.ReflTransGen S ℓ.succ ℓ'.succ → T.anc (T.gain ℓ) (T.gain ℓ')

end Domains.Biology.Phylogenetics.NestedPerfectPhylogenyMixture
