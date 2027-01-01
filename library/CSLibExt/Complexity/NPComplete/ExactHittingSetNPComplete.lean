/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ExactHittingSetDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ExactHittingSetMemNP
import CSLibExt.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet

/-!
# Karp's HITTING SET is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ExactHittingSet

/-- Karp's exact HITTING SET problem, which requires meeting each set exactly once, is
NP-complete.

Source: Richard M. Karp, "Reducibility among combinatorial problems", in Raymond E. Miller and
James W. Thatcher (eds.), *Complexity of Computer Computations*, Plenum Press, 1972, 85–103, the
reduction EXACT COVER ∝ HITTING SET. Reprinted in Michael Jünger et al. (eds.), *50 Years of
Integer Programming 1958–2008*, Springer, 2010, chapter 8, 219–241. -/
public theorem exactHittingSet_npComplete :
    Cslib.Complexity.NPComplete exactHittingSetDec :=
  Cslib.Complexity.NPComplete.mk exactHittingSet_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_exactHittingSet)

end MetaMathlibExt.Complexity.NPComplete.ExactHittingSet
