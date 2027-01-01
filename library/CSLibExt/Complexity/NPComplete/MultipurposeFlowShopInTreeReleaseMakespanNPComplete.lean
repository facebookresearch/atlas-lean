/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespanHardness
import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MPM FLOW SHOP, IN-TREE, RELEASE DATES (FMPM|intree; r_i; p_ij = 1|C_max) is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespan

/-- **MPM FLOW SHOP, IN-TREE, RELEASE DATES (FMPM|intree; r_i; p_ij = 1|C_max) is
NP-complete.** The decision problem on bitstrings belongs to NP, and every decision problem in
NP reduces to it by a polynomial-time many-one reduction.

Source: Brucker (2007), Chapter 10 and Table 5.3; Brucker, Garey and Johnson (1977); Brucker
and Knust, *Complexity results for scheduling problems*. -/
public theorem multipurposeFlowShopInTreeReleaseMakespan_npComplete :
    Cslib.Complexity.NPComplete multipurposeFlowShopInTreeReleaseMakespanDec :=
  Cslib.Complexity.NPComplete.mk multipurposeFlowShopInTreeReleaseMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipurposeFlowShopInTreeReleaseMakespan)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespan
