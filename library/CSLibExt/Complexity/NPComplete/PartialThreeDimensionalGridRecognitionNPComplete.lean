/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognitionHardness
import CSLibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognitionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARTIAL 3D GRID GRAPH RECOGNITION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognition

/-- **PARTIAL 3D GRID GRAPH RECOGNITION is NP-complete.** The decision problem PARTIAL 3D GRID
GRAPH RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: V. G. P. de Sá, G. D. da Fonseca, R. C. S. Machado and C. M. H. de Figueiredo, "Complexity
dichotomy on partial grid recognition", Theoretical Computer Science 412 (2011), 2370-2379,
doi:10.1016/j.tcs.2011.01.018; ISGCI (https://www.graphclasses.org/classes/gc_850.html), problem
"Recognition" on partial 3d grid graphs: NP-complete. -/
public theorem partialThreeDimensionalGridRecognition_npComplete :
    Cslib.Complexity.NPComplete partialThreeDimensionalGridRecognitionDec :=
  Cslib.Complexity.NPComplete.mk partialThreeDimensionalGridRecognition_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_partialThreeDimensionalGridRecognition)

end MetaMathlibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognition
