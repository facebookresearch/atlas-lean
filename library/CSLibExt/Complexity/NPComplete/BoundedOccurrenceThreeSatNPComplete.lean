/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedOccurrenceThreeSatDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat
import CSLibExt.Complexity.NPComplete.BoundedOccurrenceThreeSatHardness

/-!
# 3-SAT WITH BOUNDED OCCURRENCES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat

/-- **3-SAT WITH BOUNDED OCCURRENCES is NP-complete.** The bitstring decision problem for
clauses of exactly three literals and at most four occurrences per variable, counting
repetitions and both signs, belongs to NP. Every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness* (1979), 3-SAT with bounded occurrences; Craig A. Tovey, "A simplified
NP-complete satisfiability problem" (1984). -/
public theorem boundedOccurrenceThreeSat_npComplete :
    Cslib.Complexity.NPComplete boundedOccurrenceThreeSatDec :=
  Cslib.Complexity.NPComplete.mk boundedOccurrenceThreeSat_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.Karp.sat3Dec_npComplete.2
      sat3Dec_polyManyOneRed_boundedOccurrenceThreeSat)

end MetaMathlibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat
