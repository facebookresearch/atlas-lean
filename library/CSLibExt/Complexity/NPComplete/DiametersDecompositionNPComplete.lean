/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DiametersDecompositionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DiametersDecompositionHardness

/-!
# DIAMETERS DECOMPOSITION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DiametersDecomposition

/-- **DIAMETERS DECOMPOSITION is NP-complete.** The decision problem on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: J. Plesník, "Complexity of decomposing graphs into factors with given diameters or radii",
Mathematica Slovaca 32 (1982), 379-388, Theorem 1 and Section 5 (concluding remarks). P. Crescenzi
and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), MINIMUM
DIAMETERS DECOMPOSITION (citing Plesník). -/
public theorem diametersDecomposition_npComplete :
    Cslib.Complexity.NPComplete diametersDecompositionDec :=
  Cslib.Complexity.NPComplete.mk diametersDecomposition_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_diametersDecomposition)

end MetaMathlibExt.Complexity.NPComplete.DiametersDecomposition
