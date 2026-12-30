/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UniformMachinesWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UniformMachinesWeightedCompletionMemNP
import CSLibExt.Complexity.NPComplete.UniformMachinesWeightedCompletionSatDecPolyManyOneRedUniformMachinesWeightedCompletion
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# UNIFORM MACHINES, WEIGHTED COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedCompletion

/-- **UNIFORM MACHINES, WEIGHTED COMPLETION TIME is NP-complete.** For every natural number `m ≥ 2`,
this decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it. An instance gives `m` machines with positive rational
speeds, jobs with positive processing times and weights, and a positive integer `K`, and asks
whether some nonpreemptive schedule has total weighted completion time at most `K`; bitstrings that
encode no such instance are rejected.

Source: P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität
Osnabrück, class "Parallel machine problems without preemption" (`Qm||Σw_iC_i` maximal
pseudopolynomially solvable, citing Lawler, Lenstra, Rinnooy Kan and Shmoys (1989); `P2||Σw_iC_i`
minimal NP-hard, citing Bruno et al. (1974)); J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker,
"Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362,
doi:10.1016/S0167-5060(08)70743-X, Theorem 3(b) (PARTITION reduces to `P2||Σw_iC_i`); J. Bruno,
E. G. Coffman, Jr. and R. Sethi, "Scheduling independent tasks to reduce mean finishing time",
Communications of the ACM 17 (1974), 382-387, doi:10.1145/361011.361064; M. R. Garey and
D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*,
W. H. Freeman (1979), problem [SS13] SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME (comment:
remains NP-complete for `m = 2`); P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007),
Chapter 1 (notation). -/
public theorem uniformMachinesWeightedCompletion_npComplete (m : ℕ) (hm : 2 ≤ m) :
    Cslib.Complexity.NPComplete (uniformMachinesWeightedCompletionDec m) :=
  Cslib.Complexity.NPComplete.mk (uniformMachinesWeightedCompletion_mem_NP m hm)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_uniformMachinesWeightedCompletion m hm))

end MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedCompletion
