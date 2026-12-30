/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValuesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValuesHardness
import CSLibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValuesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete

/-!
# SEQUENCING WITH RELEASE TIMES AND DEADLINES, TWO VALUES EACH is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValues

/-- **SEQUENCING WITH RELEASE TIMES AND DEADLINES, TWO VALUES EACH is NP-complete.** This decision
problem over bitstrings belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it. An instance gives tasks with positive lengths, nonnegative release times
and positive deadlines, with at most two distinct release times and at most two distinct deadlines,
and asks whether some nonpreemptive one-processor schedule starts every task no earlier than its
release time and completes it by its deadline; bitstrings that encode no such instance are rejected.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS1] SEQUENCING WITH RELEASE TIMES AND DEADLINES,
p. 236, comment, and Theorem 3.8, pp. 70-71. -/
public theorem sequencingWithReleaseTimesAndDeadlinesTwoValues_npComplete :
    Cslib.Complexity.NPComplete sequencingWithReleaseTimesAndDeadlinesTwoValuesDec :=
  Cslib.Complexity.NPComplete.mk sequencingWithReleaseTimesAndDeadlinesTwoValues_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Partition.partition_npComplete.2
      partitionDec_polyManyOneRed_sequencingWithReleaseTimesAndDeadlinesTwoValues)

end MetaMathlibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValues
