/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# FEEDBACK ARC SET: membership in NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), FEEDBACK ARC SET; R. M.
Karp, "Reducibility among combinatorial problems" (1972).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeedbackArcSetDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSet

/-!
# FEEDBACK ARC SET: membership in NP

A directed graph and a bound `K`. The question is whether at most `K` arcs can be removed to
make the digraph acyclic, equivalently whether some vertex ordering has at most `K` backward
arcs.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states membership in `Cslib.Complexity.NP`. The reduction from SAT,
`satDec_polyManyOneRed_feedbackArcSet`, is proved in
`CSLibExt.Complexity.NPComplete.FeedbackArcSetHardness`.
-/

/-- **FEEDBACK ARC SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted feedbackArcSet_mem_NP :
    feedbackArcSetDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSet
