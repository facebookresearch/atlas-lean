/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness
import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLatenessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR FLOW-SHOP MAXIMUM LATENESS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness

/-- **TWO-PROCESSOR FLOW-SHOP MAXIMUM LATENESS is NP-complete.** The decision problem over
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling
problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X,
Theorem 1(k) and Theorem 4(c) in the preprint, Mathematisch Centrum report BW 43/75 (1975)
(KNAPSACK reduces to `n|1|r_n ≥ 0|Lmax`, which reduces to `n|2|F|Lmax`: `F2||Lmax`).

Source: P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität
Osnabrück, table "Flow-shop problems without preemption" (`F2||Lmax`, minimal NP-hard, credited
to Lenstra, Rinnooy Kan, and Brucker 1977). -/
public theorem twoProcessorFlowShopMaximumLateness_npComplete :
    Cslib.Complexity.NPComplete twoProcessorFlowShopMaximumLatenessDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorFlowShopMaximumLateness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorFlowShopMaximumLateness)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness
