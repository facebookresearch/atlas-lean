/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UniformMachinesReleaseMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UniformMachinesReleaseMakespanSatDecPolyManyOneRedUniformMachinesReleaseMakespan
import CSLibExt.Complexity.NPComplete.UniformMachinesReleaseMakespanUniformMachinesReleaseMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# UNIFORM MACHINES WITH RELEASE DATES, MAKESPAN is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan

/-- **UNIFORM MACHINES WITH RELEASE DATES, MAKESPAN is NP-complete.** For every natural number
`m ≥ 2`, this decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it. An instance gives `m` machines with positive rational
speeds, jobs with positive processing times and nonnegative release dates, and a nonnegative integer
`K`, and asks whether some nonpreemptive schedule starts every job no earlier than its release date
and completes every job by time `K`; bitstrings that encode no such instance are rejected.

Source: P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität
Osnabrück, class "Parallel machine problems without preemption" (`Qm|r_i|C_max` maximal
pseudopolynomially solvable, citing Lawler, Lenstra, Rinnooy Kan and Shmoys (1989); `P2||C_max`
minimal NP-hard, citing Lenstra et al. (1977)); J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker,
"Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362,
doi:10.1016/S0167-5060(08)70743-X, Theorem 3(a) (PARTITION reduces to `P2||C_max`); M. R. Garey and
D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*,
W. H. Freeman (1979), problem [SS8] MULTIPROCESSOR SCHEDULING (comment: remains NP-complete for
`m = 2`); P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 1 (notation). -/
public theorem uniformMachinesReleaseMakespan_npComplete (m : ℕ) (hm : 2 ≤ m) :
    Cslib.Complexity.NPComplete (uniformMachinesReleaseMakespanDec m) :=
  Cslib.Complexity.NPComplete.mk (uniformMachinesReleaseMakespan_mem_NP m hm)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_uniformMachinesReleaseMakespan m hm))

end MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan
