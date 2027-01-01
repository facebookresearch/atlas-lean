/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTimeMemNP
import CSLibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTimeSatDecPolyManyOneRedPreemptiveParallelFixedMachinesWeightedCompletionTime
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PREEMPTIVE WEIGHTED COMPLETION TIME ON m PARALLEL MACHINES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTime

/-- **PREEMPTIVE WEIGHTED COMPLETION TIME ON `m` PARALLEL MACHINES is NP-complete.** For every
natural number `m ≥ 2`, this decision problem over bitstrings belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it. An instance gives `m` processors,
tasks with positive lengths and weights, and a positive integer `K`, and asks whether some
`m`-processor preemptive schedule, with interruptions at integer times, has a weighted sum of
completion times at most `K`; bitstrings that encode no such instance are rejected.

Source: R. McNaughton, "Scheduling with deadlines and loss functions", Management Science 6 (1959),
1-12, doi:10.1287/mnsc.6.1.1; J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of
machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362,
doi:10.1016/S0167-5060(08)70743-X (Theorem 3(b) for `m = 2`, Theorem 1(c) for `m ≥ 2`); M. R. Garey
and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*,
W. H. Freeman (1979), problem [SS13], comment; P. Brucker and S. Knust, *Complexity results for
scheduling problems*, Universität Osnabrück (`Pm|pmtn|Σw_iC_i`, maximal pseudo-polynomially
solvable, citing McNaughton 1959). -/
public theorem preemptiveParallelFixedMachinesWeightedCompletionTime_npComplete
    (m : ℕ) (hm : 2 ≤ m) :
    Cslib.Complexity.NPComplete (preemptiveParallelFixedMachinesWeightedCompletionTimeDec m) :=
  Cslib.Complexity.NPComplete.mk (preemptiveParallelFixedMachinesWeightedCompletionTime_mem_NP m hm)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_preemptiveParallelFixedMachinesWeightedCompletionTime m hm))

end MetaMathlibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTime
