/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FixedPointFreeAutomorphismDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.FixedPointFreeAutomorphismSatDecPolyManyOneRedFixedPointFreeAutomorphism
import CSLibExt.Complexity.NPComplete.FixedPointFreeAutomorphismMemNP

/-!
# FIXED-POINT-FREE AUTOMORPHISM is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.FixedPointFreeAutomorphism

/-- **FIXED-POINT-FREE AUTOMORPHISM is NP-complete.**

Source: A. Lubiw, "Some NP-complete problems similar to graph isomorphism", SIAM Journal on
Computing 10 (1981), 11-21, doi:10.1137/0210002. A. Abiad, G. Coutinho, E. Juliano, V. F. dos
Santos and S. Zeijlemaker, "Computing fixed point free automorphisms of graphs", arXiv:2603.26006
(2026), Section 1. -/
public theorem fixedPointFreeAutomorphism_npComplete :
    Cslib.Complexity.NPComplete fixedPointFreeAutomorphismDec :=
  Cslib.Complexity.NPComplete.mk fixedPointFreeAutomorphism_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_fixedPointFreeAutomorphism)

end MetaMathlibExt.Complexity.NPComplete.FixedPointFreeAutomorphism
