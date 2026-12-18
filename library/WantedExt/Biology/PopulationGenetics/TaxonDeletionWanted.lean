/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.TaxonDeletion

/-!
# Independent taxon deletion commutes with the multispecies coalescent

Nute, Chou, Molloy and Warnow (2018, Lemma 2) show that when the set of taxa present for a gene
is independent of its gene tree, the observed gene tree (the gene tree restricted to the present
taxa) has the law of the multispecies coalescent on the species tree restricted to the present
taxa, whichever of the gene tree and the set of present taxa is generated first. Given the set
`Y` of present taxa, this is the statement below for that `Y`.

Source: M. Nute, J. Chou, E. K. Molloy and T. Warnow, "The performance of coalescent-based species
tree estimation methods under models of missing data", BMC Genomics 19 (Suppl. 5) (2018) 286,
Lemma 2.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.TaxonDeletionWanted

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Domains.Biology.PopulationGenetics.TaxonDeletion

/-- **Independent taxon deletion commutes with the multispecies coalescent** (Nute, Chou, Molloy
and Warnow 2018, Lemma 2). Let `T` be a model species tree on the taxa `Fin n` (`Admissible`:
each taxon labels exactly one leaf and every internal branch has positive length), and let `Y` be
a set of taxa such that `T` restricted to `Y` (`restrictTree`) is the species tree `T'`. Then for
every event `E` of gene trees, the probability under the multispecies coalescent on `T` that the
gene tree restricted to `Y` (`restrictClusters`) lies in `E` is the probability of `E` under the
multispecies coalescent on `T'`. -/
public theorem_wanted geneTreeProb_restrictClusters {n : ℕ} {T : SpeciesTree n}
    (hT : Admissible T) {Y : Finset (Fin n)} {T' : SpeciesTree n}
    (hY : restrictTree Y T = some T') (E : Finset (Finset (Fin n)) → Prop) [DecidablePred E] :
    geneTreeProb T (fun G => E (restrictClusters Y G)) = geneTreeProb T' E

end WantedExt.Biology.PopulationGenetics.TaxonDeletionWanted
