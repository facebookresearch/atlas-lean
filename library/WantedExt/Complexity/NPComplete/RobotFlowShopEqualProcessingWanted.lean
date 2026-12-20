/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# F2;R1|p_ij=p;t_j|C_max (two-machine flow shop, single transport robot, equal processing times) is
NP-complete

Source:
J. Hurink and S. Knust, "Makespan minimization for flow-shop problems with transportation
times and a single robot", Discrete Applied Mathematics 112 (2001), 199-216,
doi:10.1016/S0166-218X(00)00316-4 (Theorem 2: strongly NP-hard).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopEqualProcessingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopEqualProcessing

/-!
# F2;R1|p_ij=p;t_j|C_max is NP-complete

INSTANCE: two machines `M₁, M₂` in a flow shop and jobs `j`, each consisting of an operation on
`M₁` followed by an operation on `M₂`, all operations of the same length `p ∈ ℤ₀⁺`, each machine
processing at most one operation at a time; between its two operations each job `j` is
transported from `M₁` to `M₂` by a single robot, taking `tⱼ ∈ ℤ₀⁺` time units; and a bound `K`.
QUESTION: is there a feasible schedule with makespan `max_j Cⱼ ≤ K`?

The robot model is that of Hurink and Knust (2001): one robot carries every job from `M₁` to
`M₂`, at most one job at a time, the transport of job `j` taking `tⱼ` time units; empty moves of
the robot take no time; buffers before and after the machines are unlimited. As Hurink and Knust
note (Section 2), `F2;R1|tⱼ|C_max` is then the three-machine flow shop `F3||C_max` in which the
second machine is the robot: a job is transported after its operation on `M₁` and processed on
`M₂` after its transport, and the robot, like a machine, handles one job at a time. The question
is therefore stated through FLOW-SHOP SCHEDULING ([SS15], `FlowShopScheduling`): `toFlowShop`
builds the instance with `m = 3` processors `M₁`, robot, `M₂`, job `j` given the task lengths
`[p₁ⱼ, tⱼ, p₂ⱼ]`, and deadline `D = K`; the makespan is at most `K` iff every task (in
particular each job's last) ends by `D`. Every decoded instance is well formed (all data, `K`
included, are non-negative integers; `m = 3` and three tasks per job hold by construction).
Here `p₁ⱼ = p₂ⱼ = p` for every job. Hurink and Knust distinguish `pᵢⱼ = p`
(integer data, strongly NP-hard) from `pᵢⱼ = 1` (polynomial); the instance carries the integer
`p`. Binary encoding of all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **F2;R1|p_ij=p;t_j|C_max belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted robotFlowShopEqualProcessing_mem_NP :
    robotFlowShopEqualProcessingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to F2;R1|p_ij=p;t_j|C_max.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Hurink and Knust (2001), Theorem 2. -/
public theorem_wanted satDec_polyManyOneRed_robotFlowShopEqualProcessing :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopEqualProcessingDec

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopEqualProcessing
