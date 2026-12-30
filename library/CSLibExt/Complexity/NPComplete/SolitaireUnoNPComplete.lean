/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SolitaireUnoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SolitaireUnoHardness
import CSLibExt.Complexity.NPComplete.SolitaireUnoMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SOLITAIRE UNO is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SolitaireUno

/-- **SOLITAIRE UNO is NP-complete.** The decision problem on bitstrings belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: E. D. Demaine, M. L. Demaine, N. J. A. Harvey, R. Uehara, T. Uno and Y. Uno, "UNO is hard,
even for a single player", Theoretical Computer Science 521 (2014), 51-61,
doi:10.1016/j.tcs.2013.11.023, Theorem 3 (Uno-1); arXiv:1003.2851. -/
public theorem solitaireUno_npComplete : Cslib.Complexity.NPComplete solitaireUnoDec :=
  Cslib.Complexity.NPComplete.mk solitaireUno_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_solitaireUno)

end MetaMathlibExt.Complexity.NPComplete.SolitaireUno
