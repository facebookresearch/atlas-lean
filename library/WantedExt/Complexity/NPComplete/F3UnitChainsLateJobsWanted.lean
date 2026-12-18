/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# FLOW SHOP `F3|p_ij=1;chains|ΣU_i` is NP-complete

Source:
P. Brucker and S. Knust, "Complexity results for single-machine problems with positive
finish-start time-lags", Computing 63 (1999), 299-316, doi:10.1007/s006070050036; recorded as
strongly NP-hard (a minimal NP-hard problem) in P. Brucker and S. Knust, *Complexity results for
scheduling problems*, class "Flow-shop problems without preemption" (University of Osnabrück,
http://www2.informatik.uni-osnabrueck.de/knust/class/), problem `F3|p_ij=1;chains|ΣU_i`, credited
to Brucker and Knust (1999).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.F3UnitChainsLateJobsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs

/-!
# FLOW SHOP `F3|p_ij=1;chains|ΣU_i` is NP-complete

There are three machines `M₁, M₂, M₃` in a flow shop and `n` jobs. Each job `i` consists of three
operations `O_i1, O_i2, O_i3` with unit processing times (`p_ij = 1`); `O_ij` is processed on
`M_j`, and `O_i,j+1` cannot start before `O_ij` is completed. Each machine processes at most one
operation at a time. The jobs are subject to precedence constraints forming chains (every job
has at most one immediate predecessor and at most one immediate successor): if `i` precedes `j`,
then `j` cannot start before `i` is completed. Each job has a due date `d_i`, and `C_i` is the
completion time of its last operation; job `i` is late when `C_i > d_i`. Given an integer `K`,
the question is whether some feasible schedule has at most `K` late jobs (`ΣU_i ≤ K`).

Machines are `Fin 3` (`0, 1, 2` for `M₁, M₂, M₃`), jobs `Fin n`. Time is discrete: with unit
operations and integer data, schedules with integer start times are no restriction. Binary
encoding of all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **FLOW SHOP `F3|p_ij=1;chains|ΣU_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted f3UnitChainsLateJobs_mem_NP :
    f3UnitChainsLateJobsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to FLOW SHOP `F3|p_ij=1;chains|ΣU_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: per the Brucker–Knust classification (*Complexity results for
scheduling problems*, class "Flow-shop problems without preemption", minimal NP-hard),
$F3|p_{ij} = 1; \mathrm{chains}|\sum U_i$ is NP-hard in the strong sense (citing Brucker and Knust
(1999)). -/
public theorem_wanted satDec_polyManyOneRed_f3UnitChainsLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec f3UnitChainsLateJobsDec

end MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs
