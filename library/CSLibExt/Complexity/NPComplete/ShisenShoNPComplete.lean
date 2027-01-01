/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.ShisenShoDefs
import CSLibExt.Complexity.NPComplete.ShisenShoMemNP
import CSLibExt.Complexity.NPComplete.ShisenShoSatDecPolyManyOneRedShisenSho
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# GENERALIZED SHISEN-SHO is NP-complete

This module proves `shisenSho_npComplete`: GENERALIZED SHISEN-SHO is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShisenSho

set_option linter.style.longLine false in
/-- **GENERALIZED SHISEN-SHO is NP-complete.** The decision problem GENERALIZED SHISEN-SHO belongs
to NP, and every decision problem $L$ in NP has a polynomial-time many-one reduction to it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/strings-and-puzzles/tiling-solitaire-and-other-combinatorial-puzzles/shisen-sho/shisen-sho-np-complete.md`,
which credits [C. Iwamoto, Y. Wada and K. Morita, *Generalized Shisen-Sho is
NP-Complete*][iwamoto2012shisensho] (not read; unverified). -/
public theorem shisenSho_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete shisenShoDec :=
  ⟨shisenSho_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_shisenSho⟩

end MetaMathlibExt.Complexity.NPComplete.ShisenSho
