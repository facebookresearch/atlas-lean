/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShortSynchronizingWord
import CSLibExt.Complexity.NPComplete.ShortSynchronizingWordMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # SHORT SYNCHRONIZING WORD is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord

/-- **SHORT SYNCHRONIZING WORD is NP-complete.** The decision problem over bitstrings belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: D. Eppstein, "Reset sequences for monotonic automata", SIAM Journal on Computing 19(3)
(1990), 500-510, doi:10.1137/0219033, Theorem 8 (given an automaton and an integer `m`, deciding
whether the automaton has a reset sequence of length at most `m` is NP-complete). -/
public theorem shortSynchronizingWord_npComplete :
    Cslib.Complexity.NPComplete shortSynchronizingWordDec :=
  Cslib.Complexity.NPComplete.mk shortSynchronizingWord_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_shortSynchronizingWord)

end MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord
