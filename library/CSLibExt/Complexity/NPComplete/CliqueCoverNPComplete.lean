/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CliqueCover
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CliqueCoverMemNP

/-!
# CLIQUE COVER is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueCover

/-- **CLIQUE COVER is NP-complete.** The question is whether the vertices can be covered by at
most the given number of cliques. The decision problem on bitstrings belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Richard M. Karp, "Reducibility among combinatorial problems", in Raymond E. Miller and
James W. Thatcher (eds.), *Complexity of Computer Computations*, Plenum Press, 1972, 85–103, the
reduction CHROMATIC NUMBER ∝ CLIQUE COVER. Reprinted in Michael Jünger et al. (eds.), *50 Years
of Integer Programming 1958–2008*, Springer, 2010, chapter 8, 219–241. -/
public theorem cliqueCover_npComplete :
    Cslib.Complexity.NPComplete cliqueCoverDec :=
  Cslib.Complexity.NPComplete.mk cliqueCover_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_cliqueCover)

end MetaMathlibExt.Complexity.NPComplete.CliqueCover
