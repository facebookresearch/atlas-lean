/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CircuitSatDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Complexity.NPComplete.CircuitSatHardness
import CSLibExt.Complexity.NPComplete.CircuitSatMemNP

/-!
# CIRCUIT SAT is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircuitSat

/-- **CIRCUIT SAT is NP-complete.** Deciding whether a Boolean circuit has an assignment that
makes its last gate true belongs to NP. Every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness* (1979), CIRCUIT SATISFIABILITY; Stephen A. Cook, "The complexity of
theorem-proving procedures" (1971). -/
public theorem circuitSat_npComplete :
    Cslib.Complexity.NPComplete circuitSatDec :=
  Cslib.Complexity.NPComplete.mk circuitSat_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.Karp.sat3Dec_npComplete.2
      sat3Dec_polyManyOneRed_circuitSat)

end MetaMathlibExt.Complexity.NPComplete.CircuitSat
