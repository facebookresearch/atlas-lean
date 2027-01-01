/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletionSatDecPolyManyOneRedBoundedParallelBatchingReleaseCompletion
import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletionMemNP

/-!
# BOUNDED PARALLEL BATCHING WITH RELEASE DATES, TOTAL COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion

/-- **BOUNDED PARALLEL BATCHING WITH RELEASE DATES, TOTAL COMPLETION TIME is NP-complete.** The
decision problem on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: P. Brucker and S. Knust, *Complexity results for scheduling problems*, class `bat_p`
(parallel batching), entry `1|p-batch;r_i;b<n|ΣC_i`; J. K. Lenstra, A. H. G. Rinnooy Kan and
P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977),
343-362, doi:10.1016/S0167-5060(08)70743-X (`1|r_j|ΣC_j`); parallel-batching model from P. Brucker,
A. Gladky, H. Hoogeveen, M. Y. Kovalyov, C. N. Potts, T. Tautenhahn and S. L. van de Velde,
"Scheduling a batching machine", Journal of Scheduling 1 (1998), 31-54,
doi:10.1002/(SICI)1099-1425(199806)1:1<31::AID-JOS4>3.0.CO;2-R. -/
public theorem boundedParallelBatchingReleaseCompletion_npComplete :
    Cslib.Complexity.NPComplete boundedParallelBatchingReleaseCompletionDec :=
  Cslib.Complexity.NPComplete.mk boundedParallelBatchingReleaseCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_boundedParallelBatchingReleaseCompletion)

end MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion
