/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMWERDefs

/-! # Minimum weighted vertex removal on a compass graph -/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

open MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
  (MinimumErrorCorrectionInstance)
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph

/-- **MWVR instances.** A pair of an SNP–fragment matrix instance `(m, rows, K)` and a list of
SNP weights; SNP `k` has weight `ws.getD k 0`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1 (the weight of each SNP in MWVR). -/
abbrev MWVRInstance := MinimumErrorCorrectionInstance × List ℕ

open Classical in
/-- **MWVR as a decision problem.** A bitstring is accepted exactly when it decodes to an instance
`((m, rows, K), ws)` whose matrix part is well formed, with `ws` of length `m`, and such that
`IsMWVRFeasible (matrixOf i.1) (fun k => i.2.getD k 0) K` holds.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1 (MWVR). -/
noncomputable def mwvrDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := MWVRInstance) x with
  | some i => decide (MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection.WellFormed i.1 ∧
      i.2.length = i.1.1 ∧ IsMWVRFeasible (matrixOf i.1) (fun k => i.2.getD k 0) i.1.2.2)
  | none => false

end WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
