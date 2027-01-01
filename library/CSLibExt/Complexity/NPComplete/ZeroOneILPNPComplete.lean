/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ZeroOneILPDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ZeroOneILPHardness
import CSLibExt.Complexity.NPComplete.ZeroOneILPMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# 0-1 INTEGER PROGRAMMING FEASIBILITY is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ZeroOneILP

/-- **0-1 INTEGER PROGRAMMING FEASIBILITY is NP-complete.** The decision problem 0-1 INTEGER
PROGRAMMING FEASIBILITY belongs to NP, and every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

An instance gives an integer matrix `A` with `n` columns and an integer vector `b` with one entry
for each row of `A`. The question is whether some `x ∈ {0, 1}ⁿ` satisfies `A x ≤ b` in every row.
Numbers are written in binary, and bitstrings that decode to no well-formed instance are
no-instances.

Source: Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), 0-1 INTEGER
PROGRAMMING; Richard M. Karp, "Reducibility among combinatorial problems" (1972). -/
public theorem zeroOneILP_npComplete : Cslib.Complexity.NPComplete zeroOneILPDec :=
  Cslib.Complexity.NPComplete.mk zeroOneILP_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_zeroOneILP)

end MetaMathlibExt.Complexity.NPComplete.ZeroOneILP
