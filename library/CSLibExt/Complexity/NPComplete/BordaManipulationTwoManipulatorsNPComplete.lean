/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BordaManipulationTwoManipulatorsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.BordaManipulationTwoManipulatorsBordaManipulationMemNP
import CSLibExt.Complexity.NPComplete.BordaManipulationTwoManipulatorsSatDecPolyManyOneRedBordaManipulation

/-!
# UNWEIGHTED COALITIONAL MANIPULATION under Borda with two manipulators is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.BordaManipulationTwoManipulators

/-- UNWEIGHTED COALITIONAL MANIPULATION under Borda is NP-complete for two manipulators when a
tie for first place suffices.

Source: N. Betzler, R. Niedermeier and G. J. Woeginger, "Unweighted coalitional manipulation
under the Borda rule is NP-hard", Proceedings of the 22nd International Joint Conference on
Artificial Intelligence (IJCAI 2011), 55-60, doi:10.5591/978-1-57735-516-8/IJCAI11-021 (Section
2, definition of BORDA MANIPULATION; Theorem 3.1). J. Davies, G. Katsirelos, N. Narodytska and
T. Walsh, "Complexity of and algorithms for Borda manipulation", Proceedings of the 25th AAAI
Conference on Artificial Intelligence (AAAI 2011), 657-662, doi:10.1609/aaai.v25i1.7873. -/
public theorem bordaManipulation_npComplete :
    Cslib.Complexity.NPComplete bordaManipulationDec :=
  Cslib.Complexity.NPComplete.mk bordaManipulation_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_bordaManipulation)

end MetaMathlibExt.Complexity.NPComplete.BordaManipulationTwoManipulators
