/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PyramidSolitaireDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PyramidSolitaire
import CSLibExt.Complexity.NPComplete.PyramidSolitaireMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# GENERALIZED PYRAMID SOLITAIRE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire

/-- **GENERALIZED PYRAMID SOLITAIRE is NP-complete.** The decision problem on bitstrings, with the
number of ranks included in the input, belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: C. Iwamoto and Y. Matsui, "Generalized Pyramid is NP-complete", IEICE Transactions on
Information and Systems E96-D(11) (2013), 2462-2465, doi:10.1587/transinf.E96.D.2462. -/
public theorem pyramidSolitaire_npComplete : Cslib.Complexity.NPComplete pyramidSolitaireDec :=
  Cslib.Complexity.NPComplete.mk pyramidSolitaire_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_pyramidSolitaire)

end MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire
