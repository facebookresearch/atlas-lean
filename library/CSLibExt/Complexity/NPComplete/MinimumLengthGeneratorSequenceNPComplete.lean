/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.MinimumLengthGeneratorSequenceDefs
import CSLibExt.Complexity.NPComplete.MinimumLengthGeneratorSequenceHardness
import CSLibExt.Complexity.NPComplete.MinimumLengthGeneratorSequenceMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM LENGTH GENERATOR SEQUENCE is NP-complete

This module proves `minimumLengthGeneratorSequence_npComplete`: MINIMUM LENGTH GENERATOR SEQUENCE
is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLengthGeneratorSequence

/-- **MINIMUM LENGTH GENERATOR SEQUENCE is NP-complete.** The decision problem MINIMUM LENGTH
GENERATOR SEQUENCE belongs to NP, and every decision problem $L$ in NP has a polynomial-time
many-one reduction to it.

It follows from `minimumLengthGeneratorSequence_mem_NP` and
`satDec_polyManyOneRed_minimumLengthGeneratorSequence`, both in the namespace
`MetaMathlibExt.Complexity.NPComplete.MinimumLengthGeneratorSequence`:
`Cslib.Complexity.NPHard.of_polyManyOneRed` carries the NP-hardness of SAT from
`Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete` along the reduction.

Source: derived here from the repository page `minimum-length-generator-sequence-np-com.md` in
`graph/roadmap/TheoryOfComputation/np-completeness/number-and-packing-problems/`
(subfolder `addition-chains-and-generator-sequences/`), which credits
[D. S. Johnson, *The NP-completeness column: an ongoing guide*
(problem [5] MINIMUM LENGTH GENERATOR SEQUENCE)][johnson1982npcompleteness] (not read; unverified)
and [S. Even and O. Goldreich, *The minimum-length generator sequence problem is
NP-hard*][even1981minimum] (not read; unverified). -/
public theorem minimumLengthGeneratorSequence_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete minimumLengthGeneratorSequenceDec :=
  ⟨minimumLengthGeneratorSequence_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumLengthGeneratorSequence⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumLengthGeneratorSequence
