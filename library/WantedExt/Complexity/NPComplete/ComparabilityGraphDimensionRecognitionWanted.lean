/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# RECOGNITION OF COMPARABILITY GRAPHS OF DIMENSION-d POSETS is NP-complete

Source:
M. Yannakakis, "The complexity of the partial order dimension problem", SIAM Journal on
Algebraic and Discrete Methods 3(3) (1982), 351-358, doi:10.1137/0603036;
W. T. Trotter, J. I. Moore and D. P. Sumner, "The dimension of a comparability graph",
Proceedings of the American Mathematical Society 60 (1976), 35-38,
doi:10.1090/S0002-9939-1976-0417001-6 (the dimension of a poset depends only on its
comparability graph);
ISGCI, class "comparability graphs of dimension d posets" (gc_907), problem Recognition.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognitionDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognition

/-!
# SAT reduces to recognition of comparability graphs of posets of dimension at most `d`

For a fixed integer `d ≥ 3`, the question is whether a graph given by an edge list on `Fin n`
is the comparability graph of a strict partial order of dimension at most `d`.
Undecodable bitstrings and malformed instances are no-instances.
-/

/-- **SAT reduces to RECOGNITION OF COMPARABILITY GRAPHS OF POSET DIMENSION AT MOST d, for every
fixed d ≥ 3.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yannakakis (1982) (abstract: deciding whether a partial order
has dimension 3 is NP-complete); per ISGCI, class gc_907 (comparability graphs of dimension $d$
posets), Recognition is NP-complete (class references: Yannakakis 1982; Trotter 1992). The
comparability-graph form and the cases $d \ge 4$ are derived from these. -/
public theorem_wanted satDec_polyManyOneRed_comparabilityGraphDimensionRecognition (d : ℕ)
    (_hd : 3 ≤ d) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (comparabilityGraphDimensionRecognitionDec d)

end MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphDimensionRecognition
