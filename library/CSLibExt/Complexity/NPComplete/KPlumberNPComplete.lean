/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KPlumberDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.KPlumberHardness
import CSLibExt.Complexity.NPComplete.KPlumberMemNP

/-!
# KPLUMBER is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.KPlumber

/-- **KPLUMBER is NP-complete.** The decision problem KPLUMBER on bitstrings belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Král', Majerech, Sgall, Tichý and Woeginger (2004). -/
public theorem kPlumber_npComplete : Cslib.Complexity.NPComplete kPlumberDec :=
  Cslib.Complexity.NPComplete.mk kPlumber_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_kPlumber)

end MetaMathlibExt.Complexity.NPComplete.KPlumber
