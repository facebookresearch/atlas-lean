/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CliqueWidthDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CliqueWidthHardness
import CSLibExt.Complexity.NPComplete.CliqueWidthMemNP

/-!
# CLIQUE-WIDTH is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueWidth

/-- **CLIQUE-WIDTH is NP-complete.** The decision problem on bitstrings belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Fellows, F. A. Rosamond, U. Rotics and S. Szeider, "Clique-width is NP-complete",
SIAM Journal on Discrete Mathematics 23(2) (2009), 909-939, doi:10.1137/070687256; definition of
$k$-expressions and clique-width: B. Courcelle and S. Olariu, "Upper bounds to the clique width of
graphs", Discrete Applied Mathematics 101(1-3) (2000), 77-114, doi:10.1016/S0166-218X(99)00184-5.
-/
public theorem cliqueWidth_npComplete :
    Cslib.Complexity.NPComplete cliqueWidthDec :=
  Cslib.Complexity.NPComplete.mk cliqueWidth_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_cliqueWidth)

end MetaMathlibExt.Complexity.NPComplete.CliqueWidth
