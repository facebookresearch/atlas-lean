/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.HaplotypeDosageQTLDefs

@[expose] public section

namespace WantedExt.Biology.HaplotypeDosageQTLWanted

/-- **Full tetraploid F1 and S1 genotype-state counts.**
For any ambient set of parents, two distinct parents have exactly `100` full biparental F1
states: each contributes a two-multiset of its four labelled homologs, allowing repeated homolog
labels (double reduction), so there are `10 * 10` combined states. A selfed parent has exactly `35`
four-multisets of its four labelled homologs. These are counts of the full enumerations above,
not of an arbitrary supplied or support-restricted genotype-state set.

Source: [R. R. Amadeu, P. R. Muñoz, C. Zheng and J. B. Endelman, *QTL mapping in outbred
tetraploid (and diploid) diallel populations* (Materials and methods, "QTL model", after Eq. (1))]
[amadeu2021qtl]. -/
public theorem_wanted fullTetraploid_state_counts {p : ℕ} :
    (∀ dam sire : Fin p, dam ≠ sire → (fullTetraploidF1States dam sire).card = 100) ∧
    ∀ parent : Fin p, (fullTetraploidS1States parent).card = 35

end WantedExt.Biology.HaplotypeDosageQTLWanted
