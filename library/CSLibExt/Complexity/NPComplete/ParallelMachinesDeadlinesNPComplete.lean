/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.ParallelMachinesDeadlinesDefs
import CSLibExt.Complexity.NPComplete.ParallelMachinesDeadlinesHardness
import CSLibExt.Complexity.NPComplete.ParallelMachinesDeadlinesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARALLEL MACHINES WITH DEADLINES is NP-complete

This module proves `parallelMachinesDeadlines_npComplete`: PARALLEL MACHINES WITH DEADLINES is
NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines

/-- **PARALLEL MACHINES WITH DEADLINES is NP-complete.** The PARALLEL MACHINES WITH DEADLINES
decision problem belongs to NP, and every decision problem $L$ in NP has a polynomial-time many-one
reduction to it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/scheduling/`
`parallel-machine-scheduling-with-deadlines/parallel-machines-deadlines-np-complete.md`,
which credits [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory
of NP-Completeness* (problem PARALLEL MACHINE SCHEDULING WITH DEADLINES)][garey1979computers]
(not read; unverified). -/
public theorem parallelMachinesDeadlines_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete parallelMachinesDeadlinesDec :=
  ⟨parallelMachinesDeadlines_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_parallelMachinesDeadlines⟩

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines
