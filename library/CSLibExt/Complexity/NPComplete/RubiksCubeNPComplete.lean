/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RubiksCubeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.RubiksCubeHardness
import CSLibExt.Complexity.NPComplete.RubiksCubeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# RUBIK'S CUBE (n × n × n, Slice Turn Metric) is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.RubiksCube

/-- **RUBIK'S CUBE (n × n × n, Slice Turn Metric) is NP-complete.** The decision problem on
bitstrings, with the side length `n`, the configuration and the bound on the number of moves
included in the input, belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: E. D. Demaine, S. Eisenstat and M. Rudoy, "Solving the Rubik's Cube Optimally is
NP-complete", 35th Symposium on Theoretical Aspects of Computer Science (STACS 2018), LIPIcs 96
(2018), 24:1-24:13, doi:10.4230/LIPIcs.STACS.2018.24, Problem 2 (the STM Rubik's Cube problem). -/
public theorem rubiksCube_npComplete : Cslib.Complexity.NPComplete rubiksCubeDec :=
  Cslib.Complexity.NPComplete.mk rubiksCube_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_rubiksCube)

end MetaMathlibExt.Complexity.NPComplete.RubiksCube
