/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervalsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervalsMemNP
import CSLibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervalsSat3DecPolyManyOneRedMultipleChoiceSchedulingWithinIntervals
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-!
# MULTIPLE-CHOICE SCHEDULING WITHIN INTERVALS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals

/-- **MULTIPLE-CHOICE SCHEDULING WITHIN INTERVALS is NP-complete.** This decision problem over
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction
to it. An instance gives natural numbers `m` (processors) and `l` (the common task length) and, for
each task, a list of permissible intervals `[a, b]` with natural-number endpoints and `a + l ≤ b`,
and asks whether the tasks can be given natural-number starting times such that at most `m` tasks
run at any time and every task runs within one of its permissible intervals; bitstrings that encode
no such instance are rejected.

Source: D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 4 (1983),
189-203, doi:10.1016/0196-6774(83)90045-7, problem [1] MULTIPLE CHOICE SCHEDULING WITHIN INTERVALS
(the problem, credited to Simons and Sipser, transformation from 3SAT); B. Simons and M. Sipser, "On
scheduling unit-length jobs with multiple release time/deadline intervals", Operations Research 32
(1984), 80-88, doi:10.1287/opre.32.1.80. -/
public theorem multipleChoiceSchedulingWithinIntervals_npComplete :
    Cslib.Complexity.NPComplete multipleChoiceSchedulingWithinIntervalsDec :=
  Cslib.Complexity.NPComplete.mk multipleChoiceSchedulingWithinIntervals_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.Karp.sat3Dec_npComplete.2
      sat3Dec_polyManyOneRed_multipleChoiceSchedulingWithinIntervals)

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceSchedulingWithinIntervals
