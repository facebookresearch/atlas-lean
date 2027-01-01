/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ViewSerializabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ViewSerializabilityHardness
import CSLibExt.Complexity.NPComplete.ViewSerializabilityMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # VIEW SERIALIZABILITY is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.ViewSerializability

/-- **VIEW SERIALIZABILITY is NP-complete.** Deciding whether a serial order of the same
transactions preserves every read value and every final value of a schedule is in NP. Every
decision problem in NP reduces to it by a polynomial-time many-one reduction.

Source: D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 4 (1983),
286-300, Section 3. M. Yannakakis, "Serializability by locking", J. ACM 31 (1984), 227-244. C.
H. Papadimitriou, "The serializability of concurrent database updates", J. ACM 26 (1979),
631-653. -/
public theorem viewSerializability_npComplete :
    Cslib.Complexity.NPComplete viewSerializabilityDec :=
  Cslib.Complexity.NPComplete.mk viewSerializability_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_viewSerializability)

end MetaMathlibExt.Complexity.NPComplete.ViewSerializability
