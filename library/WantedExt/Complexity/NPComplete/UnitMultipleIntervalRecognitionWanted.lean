/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# UNIT d-INTERVAL GRAPH RECOGNITION is NP-complete for every fixed d ≥ 2

Source:
V. Ardévol Martínez, R. Rizzi, F. Sikora and S. Vialette, "Recognizing unit multiple interval
graphs is hard", Discrete Applied Mathematics 360 (2025), 258-274,
doi:10.1016/j.dam.2024.09.011, Corollary 21 (arXiv:2309.11908; ISAAC 2023).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognitionMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition

/-!
# UNIT d-INTERVAL GRAPH RECOGNITION is NP-complete for every fixed d ≥ 2

`d` is fixed, not part of the input: the decision problem is
`unitMultipleIntervalRecognitionDec d`, and the theorem holds for every `d ≥ 2`. The graph is
given by an edge list on `Fin n`. A representation assigns to each vertex `v` and `j : Fin d` the
left endpoint `l v j` of the closed unit interval `[l v j, l v j + 1]`; the `d` intervals of a
vertex are pairwise disjoint, and two distinct vertices are adjacent exactly when the unions of
their intervals intersect (`IsUnitMultipleIntervalGraph`). The shape follows
`IntervalNumberAtMostK.IsMultipleIntervalGraph` of
`WantedExt.Complexity.NPComplete.IntervalNumberAtMostKWanted`
(`t`-interval graphs with arbitrary, possibly overlapping intervals), with unit lengths and
disjointness added. The vertex count `n` is written in binary. The certificate records
only two intervals per edge, one at each endpoint. Missing intervals, including those at
isolated vertices, can be placed far apart from all the recorded intervals.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The membership theorem is proved in `UnitMultipleIntervalRecognitionMemNP`. The remaining
obligation is the reduction from SAT.
-/

/-- **SAT reduces to UNIT d-INTERVAL GRAPH RECOGNITION for every fixed `d ≥ 2`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Ardévol Martínez, Rizzi, Sikora and Vialette (2025),
Corollary 21. -/
public theorem_wanted satDec_polyManyOneRed_unitMultipleIntervalRecognition (d : ℕ) (_hd : 2 ≤ d) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (unitMultipleIntervalRecognitionDec d)

end MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition
