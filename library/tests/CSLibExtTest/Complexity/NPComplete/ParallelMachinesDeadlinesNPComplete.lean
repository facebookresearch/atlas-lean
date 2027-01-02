/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ParallelMachinesDeadlinesNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of PARALLEL MACHINES WITH DEADLINES -/

namespace CSLibExtTest.Complexity.NPComplete.ParallelMachinesDeadlinesNPComplete

open MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete parallelMachinesDeadlinesDec :=
  parallelMachinesDeadlines_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete parallelMachinesDeadlinesDec :=
  parallelMachinesDeadlines_npComplete

-- Membership in NP and NP-hardness.
example : parallelMachinesDeadlinesDec ∈ Cslib.Complexity.NP :=
  parallelMachinesDeadlines_npComplete.1

example : Cslib.Complexity.NPHard parallelMachinesDeadlinesDec :=
  parallelMachinesDeadlines_npComplete.2

-- SAT reduces to PARALLEL MACHINES WITH DEADLINES through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec parallelMachinesDeadlinesDec :=
  parallelMachinesDeadlines_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.ParallelMachinesDeadlinesNPComplete
