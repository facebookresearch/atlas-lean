/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphBurningDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.GraphBurningMemNP
import CSLibExt.Complexity.NPComplete.GraphBurningSatDecPolyManyOneRedGraphBurning

/-!
# GRAPH BURNING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphBurning

/-- **GRAPH BURNING is NP-complete.** The input specifies a nonempty graph and a bound `k ≥ 2`
on its burning number. The bitstring decision problem belongs to NP, and every decision problem
in NP reduces to it by a polynomial-time many-one reduction.

Source: S. Bessy, A. Bonato, J. Janssen, D. Rautenbach and E. Roshanbin, "Burning a graph is
hard", Discrete Applied Mathematics 232 (2017), 73-87, doi:10.1016/j.dam.2017.07.016. -/
public theorem graphBurning_npComplete :
    Cslib.Complexity.NPComplete graphBurningDec :=
  Cslib.Complexity.NPComplete.mk graphBurning_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_graphBurning)

end MetaMathlibExt.Complexity.NPComplete.GraphBurning
