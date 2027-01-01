/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CoveringIntegerProgrammingDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CoveringIntegerProgrammingHardness
import CSLibExt.Complexity.NPComplete.CoveringIntegerProgrammingMemNP

/-!
# COVERING INTEGER PROGRAMMING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringIntegerProgramming

/-- COVERING INTEGER PROGRAMMING with nonnegative integer variables is NP-complete.

Source: P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, web
edition (2000), problem MINIMUM COVERING INTEGER PROGRAMMING (decision version).
A. Srinivasan, "Improved approximation guarantees for packing and covering integer programs",
SIAM Journal on Computing 29(2) (1999), 648-670, doi:10.1137/S0097539796314240, Definition 1.1
(STOC 1995 version, pp. 268-276, doi:10.1145/225058.225138).
R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer Computations*
(R. E. Miller and J. W. Thatcher, eds.), Plenum Press (1972), 85-103,
doi:10.1007/978-1-4684-2001-2_9 (SET COVERING). -/
public theorem coveringIntegerProgramming_npComplete :
    Cslib.Complexity.NPComplete coveringIntegerProgrammingDec :=
  Cslib.Complexity.NPComplete.mk coveringIntegerProgramming_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_coveringIntegerProgramming)

end MetaMathlibExt.Complexity.NPComplete.CoveringIntegerProgramming
