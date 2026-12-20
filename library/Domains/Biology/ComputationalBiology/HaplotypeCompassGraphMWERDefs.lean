/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumErrorCorrectionDefs
public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraph

/-!
# Definitions: SNP matrix decoding and the MWER decision problem

The MWER verifier and the MWVR decision problem share the same matrix decoder.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

open MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
  (MinimumErrorCorrectionInstance)
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph

/-- **Allele of a matrix entry.** The code `0` is `some false` (allele `0`), `1` is `some true`
(allele `1`), and every other natural number is `none` (the entry `-`).

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2 (SNP–fragment matrix). -/
def entryOfCode : ℕ → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

/-- **SNP–fragment matrix of an instance.** For an instance `(m, rows, K)`, fragment `r` reads
`entryOfCode` of entry `k` of row `r` at SNP `k < m`, with a missing entry read as `2`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2 (SNP–fragment matrix). -/
def matrixOf (i : MinimumErrorCorrectionInstance) : Fin i.2.1.length → Fin i.1 → Option Bool :=
  fun r k => entryOfCode ((i.2.1.get r).getD k 2)

open Classical in
/-- **MWER as a decision problem.** A bitstring is accepted exactly when it decodes to an instance
`(m, rows, K)` that is well formed (every row has length `m` and entries at most `2`) and such
that `IsMWERFeasible (matrixOf i) K` holds.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1 (MWER). -/
noncomputable def mwerDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := MinimumErrorCorrectionInstance) x with
  | some i => decide (MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection.WellFormed i ∧
      IsMWERFeasible (matrixOf i) i.2.2)
  | none => false

end WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
