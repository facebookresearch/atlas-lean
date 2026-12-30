/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetworkDefs
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Reduction
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to MINIMUM MANHATTAN NETWORK

The NP-hardness of MINIMUM MANHATTAN NETWORK is a result of Chin, Guo and Sun (2011; the reference
is in `MinimumManhattanNetworkDefs`), formalized here. SAT reduces to MONOTONE 3-SAT
(`MonotoneThreeSat.monotoneThreeSat_npComplete`), and MONOTONE 3-SAT reduces to MINIMUM MANHATTAN
NETWORK with the gadgets of their paper. The positions of the gadgets and the proofs were worked out
for this formalization. They are in the folder `MinimumManhattanNetwork/Internal`:

* `Routes`, `GridNetwork`: shortest rectilinear routes, the length of networks, moving a network
  onto a grid, and walks along the unit edges of a grid.
* `Gadgets`, `GridCheck`, `GadgetBounds`: the eight gadgets with the tables of their local lengths,
  and lower bounds for the length of a network inside a gadget.
* `Plan`, `PlanSwitch`, `PlanGrid`, `PlanLocal`: the lines and strips that join the gadgets,
  whatever the shapes of the gadgets are.
* `Layout`, `LayoutPlan`: the instance built from a formula, and its gadgets as a plan.
* `Emit`: the instance is written in polynomial time.
* `Forward`, `Backward`: for a well-formed MONOTONE 3-SAT instance, the instance built from it is
  feasible exactly when the formula is satisfiable.
* `Reduction`: the reduction from MONOTONE 3-SAT.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork

open MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat

/-- **SAT reduces to MINIMUM MANHATTAN NETWORK.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Chin, Guo and Sun (2011). -/
public theorem satDec_polyManyOneRed_minimumManhattanNetwork :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumManhattanNetworkDec :=
  (monotoneThreeSat_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    Internal.monotoneThreeSatDec_polyManyOneRed_minimumManhattanNetwork

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork
