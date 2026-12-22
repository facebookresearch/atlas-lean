/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ROBOT FLOW SHOP, TOTAL TARDINESS `F3;R1|p_ij=1;t_ik|ΣT_i` is NP-complete

Source:
S. Knust, *Shop-scheduling problems with transportation*, PhD thesis, Universität Osnabrück
(1999) (not available; the result is recorded by Brucker and Knust);
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class `f_1ro` (flow-shop problems with
transportation times and a single robot), entry `F3;R1|p_ij=1;t_ik|ΣT_i` (minimal NP-hard in the
ordinary sense, citing Knust 1999);
J. Hurink and S. Knust, "Makespan minimization for flow-shop problems with transportation
times and a single robot", Discrete Applied Mathematics 112 (2001), 199-216,
doi:10.1016/S0166-218X(00)00316-4 (the robot model).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardinessDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardiness

/-!
# ROBOT FLOW SHOP, TOTAL TARDINESS `F3;R1|p_ij=1;t_ik|ΣT_i` is NP-complete

INSTANCE: machines `M_1, M_2, M_3` in a flow shop; jobs `1, …, n`, job `i` consisting of operations
`O_i1, O_i2, O_i3` of unit length (`p_ij = 1`), `O_ij` processed on `M_j`; each machine processes at
most one operation at a time; between `M_k` and `M_(k+1)` (`k = 1, 2`) job `i` is carried by a
single transport robot, the transport taking `t_ik ∈ ℤ₀⁺` time units; the robot carries at most one
job at a time; job `i` has a due date `d_i`; and a bound `K ∈ ℤ₀⁺`. QUESTION: is there a feasible
schedule with total tardiness `∑_i max(0, C_i - d_i) ≤ K`, where `C_i` is the completion time of
`O_i3`?

The robot model is that of Hurink and Knust (Section 1): one robot, one job at a time, empty moves
taking no time, unlimited buffers. Brucker and Knust record `F3;R1|p_ij=1;t_ik|ΣT_i` as minimal
NP-hard in the ordinary sense, credited to Knust's thesis (1999), which was not available. Numbers
use the binary encoding.

Encoding. This is `F3;R1|p_ij=1;t_ik|Σw_iT_i`
(`RobotFlowShopThreeMachinesWeightedTardinessWanted`) with every weight `w_i = 1`: its instance
(jobs listed one per entry as `(t_i1, t_i2, d_i, w_i)`, the bound `K`), schedules
(`IsRobotSchedule`) and question are reused, and well-formedness asks for unit weights.
Membership in NP is proved in `RobotFlowShopThreeMachinesTotalTardinessMemNP`. The certificate
records operation and transport starts and cumulative tardiness. In a schedule meeting the bound
with unit weights, each job finishes by its due date plus `K`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module asks for the hardness reduction from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SAT reduces to ROBOT FLOW SHOP, TOTAL TARDINESS `F3;R1|p_ij=1;t_ik|ΣT_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Knust (1999), as recorded by Brucker and Knust; Hurink and
Knust (2001) for the model. -/
public theorem_wanted satDec_polyManyOneRed_robotFlowShopThreeMachinesTotalTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopThreeMachinesTotalTardinessDec

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardiness
