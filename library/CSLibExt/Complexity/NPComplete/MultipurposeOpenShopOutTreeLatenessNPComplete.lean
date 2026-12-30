/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLatenessSatDecPolyManyOneRedMultipurposeOpenShopOutTreeLateness
import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLatenessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MPM OPEN SHOP, OUT-TREE, MAXIMUM LATENESS (OMPM|outtree; p_ij = 1|L_max) is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness

/-- **MPM OPEN SHOP, OUT-TREE, MAXIMUM LATENESS (OMPM|outtree; p_ij = 1|L_max) is
NP-complete.** The decision problem on bitstrings belongs to NP, and every decision problem in
NP reduces to it by a polynomial-time many-one reduction.

Source: Brucker, Garey and Johnson (1977), via the case of one stage `{M_1, …, M_m}`; Timkovsky
(2003), as recorded in the Brucker-Knust classification; Brucker (2007), Chapter 10 (model). -/
public theorem multipurposeOpenShopOutTreeLateness_npComplete :
    Cslib.Complexity.NPComplete multipurposeOpenShopOutTreeLatenessDec :=
  Cslib.Complexity.NPComplete.mk multipurposeOpenShopOutTreeLateness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipurposeOpenShopOutTreeLateness)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness
