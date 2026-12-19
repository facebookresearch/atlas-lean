/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotypingDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping.Internal.Emit
import CSLibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping.Internal.Membership
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat

/-!
# INCOMPLETE PERFECT PHYLOGENY HAPLOTYPING is NP-complete

This module proves `incompletePerfectPhylogenyHaplotyping_npComplete`: the decision problem
`incompletePerfectPhylogenyHaplotypingDec` belongs to `MetaMathlibExt.ComplexityTheory.NP` and
every language in `NP` reduces to it by a polynomial-time many-one reduction
(`Cslib.CookLevin.PolyManyOneRed`).

## Proof overview

* **Membership in NP.** A certificate pairs the list of site indices `0, ..., m - 1` with a
  haplotype expansion (two binary rows per genotype). A polynomial-time verifier checks row lengths,
  consistency with every non-missing entry `0`, `1`, `2`, and the four-gamete condition across all
  ordered site pairs, using `Cslib.Bioinformatics.Phylogenetics.Splits.exists_perfectPhylogeny_iff`
  (applicable because a well-formed instance has at least one genotype, giving at least two indexed
  haplotype leaves).
* **NP-hardness.** Derived here as a direct polynomial-time many-one reduction from
  `MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat.monotoneThreeSatDec`, adapting the clause
  and XOR-square connector gadgets of Kimmel and Shamir (2005), Section 3 (Theorems 1 and 2,
  Figures 3 and 4, pp. 368-374) without routing through the intermediate mixed-graph realization
  problem and without a distinguished root haplotype. Prepending an all-zero genotype row turns
  unrooted four-gamete compatibility into laminar-set compatibility relative to that zero row, so
  completeness follows by constructing an explicit bounded-depth rooted forest on the columns.

## References

* [G. Kimmel, *Computational Problems in Modern Human Genetics* (Article 2.2: G. Kimmel and
  R. Shamir, "The incomplete perfect phylogeny haplotype problem", Problem 2 p. 363, Section 1
  pp. 359-362, Section 2 pp. 362-364 (definitions), Section 3 Theorems 1 and 2
  pp. 368-374)][kimmel2006genetics].
  The journal edition, *Journal of Bioinformatics and Computational Biology* 3(2) (2005), 359-384,
  doi:10.1142/S0219720005001090 (not read; unverified).
* M. A. Steel, "The complexity of reconstructing trees from qualitative characters and subtrees",
  *Journal of Classification* 9 (1992), 91-116, doi:10.1007/BF02618470 (not read; unverified;
  credited only for the unrooted NP-hardness result cited in Kimmel and Shamir, Section 1).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping

/-- **INCOMPLETE PERFECT PHYLOGENY HAPLOTYPING is NP-complete.** Source: Kimmel and Shamir
(2005), Problem 2, Section 1 and Theorems 1-2; Steel (1992). -/
public theorem incompletePerfectPhylogenyHaplotyping_npComplete :
    incompletePerfectPhylogenyHaplotypingDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L incompletePerfectPhylogenyHaplotypingDec := by
  refine ⟨Internal.incompletePerfectPhylogenyHaplotyping_mem_NP, fun L hL => ?_⟩
  exact Cslib.Complexity.PolyManyOneRed.trans
    (MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat.monotoneThreeSat_npComplete.2 L hL)
    Internal.monotoneThreeSatDec_polyManyOneRed_ipphDec

end MetaMathlibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping
