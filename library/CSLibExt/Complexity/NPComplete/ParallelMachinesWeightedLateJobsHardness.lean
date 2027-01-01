/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Partition
import CSLibExt.Complexity.NPComplete.UniformMachinesWeightedLateJobsHardness

/-!
# PARTITION reduces to identical parallel machine scheduling with weighted late jobs

For every fixed number `m ≥ 1` of machines, PARTITION has a polynomial-time many-one reduction
to `Pm||Σw_iU_i` (`partitionDec_polyManyOneRed_parallelMachinesWeightedLateJobs`).

This reduction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs

open UniformMachinesWeightedLateJobs (uniformMachinesWeightedLateJobsDec)

export UniformMachinesWeightedLateJobs (inst itemBits dueBits writer writer_spec)

/-- **PARTITION reduces to IDENTICAL PARALLEL MACHINE SCHEDULING, weighted number of late jobs
(`Pm||Σw_iU_i`), for every fixed number `m ≥ 1` of machines.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS3]; Karp (1972); Brucker and
Knust, *Complexity results for scheduling problems*. -/
public theorem partitionDec_polyManyOneRed_parallelMachinesWeightedLateJobs (m : ℕ)
    (hm : 1 ≤ m) :
    Cslib.Complexity.PolyManyOneRed
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec
      (parallelMachinesWeightedLateJobsDec m) := by
  classical
  apply UniformMachinesWeightedLateJobs.partitionDec_polyManyOneRed_of_unitSpeeds m hm rfl
  intro i hs
  rw [Bool.eq_iff_iff]
  simp [parallelMachinesWeightedLateJobsDec, uniformMachinesWeightedLateJobsDec, WellFormed, hs]

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs
