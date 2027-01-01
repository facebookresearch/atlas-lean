/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognitionHardness
import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognitionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# UNIT d-INTERVAL GRAPH RECOGNITION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition

/-- **UNIT d-INTERVAL GRAPH RECOGNITION is NP-complete.** For every natural number `d ≥ 2`, this
decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it. An instance is a simple graph on the vertices
`0, …, n - 1`, given by `n` and an edge list without loops or repeated edges, and the question is
whether each vertex can be assigned `d` pairwise disjoint closed unit intervals of the real line
such that two distinct vertices are adjacent exactly when an interval of one meets an interval of
the other; bitstrings that encode no such instance are rejected.

Source: V. Ardévol Martínez, R. Rizzi, F. Sikora and S. Vialette, "Recognizing unit multiple
interval graphs is hard", Discrete Applied Mathematics 360 (2025), 258-274,
doi:10.1016/j.dam.2024.09.011, Corollary 21 (arXiv:2309.11908; ISAAC 2023). -/
public theorem unitMultipleIntervalRecognition_npComplete (d : ℕ) (hd : 2 ≤ d) :
    Cslib.Complexity.NPComplete (unitMultipleIntervalRecognitionDec d) :=
  Cslib.Complexity.NPComplete.mk (unitMultipleIntervalRecognition_mem_NP d)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_unitMultipleIntervalRecognition d hd))

end MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition
