/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobsHardness
import CSLibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete

/-!
# IDENTICAL PARALLEL MACHINES, WEIGHTED NUMBER OF LATE JOBS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs

/-- **IDENTICAL PARALLEL MACHINES, WEIGHTED NUMBER OF LATE JOBS is NP-complete.** For every natural
number `m ≥ 1`, this decision problem over bitstrings belongs to NP, and every decision problem in
NP has a polynomial-time many-one reduction to it. An instance gives `m` identical machines, jobs
with positive processing times, due dates and weights, and a positive integer `K`, and asks whether
some nonpreemptive schedule has total weight of late jobs at most `K`; bitstrings that encode no
such instance are rejected.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS3] SEQUENCING TO MINIMIZE TARDY TASK WEIGHT (the
one-machine case, transformation from PARTITION credited to Karp (1972)); R. M. Karp, "Reducibility
among combinatorial problems", in *Complexity of Computer Computations*, Plenum Press (1972),
85-103, doi:10.1007/978-1-4684-2001-2_9; P. Brucker and S. Knust, *Complexity results for scheduling
problems*, Universität Osnabrück, class "Multiprocessor task problems with parallel processors"
(`Pm||Σw_iU_i` maximal pseudopolynomially solvable, citing Lawler, Lenstra, Rinnooy Kan and Shmoys
(1989)); P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 1 (notation). -/
public theorem parallelMachinesWeightedLateJobs_npComplete (m : ℕ) (hm : 1 ≤ m) :
    Cslib.Complexity.NPComplete (parallelMachinesWeightedLateJobsDec m) :=
  Cslib.Complexity.NPComplete.mk (parallelMachinesWeightedLateJobs_mem_NP m)
    (Cslib.Complexity.NPHard.of_polyManyOneRed Partition.partition_npComplete.2
      (partitionDec_polyManyOneRed_parallelMachinesWeightedLateJobs m hm))

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs
