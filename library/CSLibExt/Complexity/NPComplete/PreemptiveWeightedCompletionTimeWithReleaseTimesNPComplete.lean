/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimesMemNP
import CSLibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimesPartitionDecPolyManyOneRedPreemptiveWeightedCompletionTimeWithReleaseTimes
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete

/-!
# PREEMPTIVE SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH RELEASE TIMES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimes

/-- **PREEMPTIVE SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH RELEASE TIMES is
NP-complete.** This decision problem over bitstrings belongs to NP, and every decision problem in NP
has a polynomial-time many-one reduction to it. An instance gives tasks with positive lengths,
nonnegative release times and positive weights, and a positive integer `K`, and asks whether some
preemptive one-processor schedule, with interruptions at integer times, processes no task before its
release time and has a weighted sum of completion times at most `K`; bitstrings that encode no such
instance are rejected.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS4] SEQUENCING TO MINIMIZE WEIGHTED COMPLETION
TIME, p. 237, comment, and [SS12] PREEMPTIVE SCHEDULING, p. 240 (preemptive schedules);
J. Labetoulle, E. L. Lawler, J. K. Lenstra, and A. H. G. Rinnooy Kan, "Preemptive scheduling of
uniform machines subject to release dates", in *Progress in Combinatorial Optimization*
(W. R. Pulleyblank, ed.), Academic Press (1984), 245-261, doi:10.1016/B978-0-12-566780-7.50020-9,
Section 4 (`1|rⱼ, pmtn|∑ wⱼCⱼ` is NP-hard, by a reduction from PARTITION, and NP-hard in the strong
sense, by a reduction from 3-PARTITION). -/
public theorem preemptiveWeightedCompletionTimeWithReleaseTimes_npComplete :
    Cslib.Complexity.NPComplete preemptiveWeightedCompletionTimeWithReleaseTimesDec :=
  Cslib.Complexity.NPComplete.mk preemptiveWeightedCompletionTimeWithReleaseTimes_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Partition.partition_npComplete.2
      partitionDec_polyManyOneRed_preemptiveWeightedCompletionTimeWithReleaseTimes)

end MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimes
