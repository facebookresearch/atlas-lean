/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TRAVELING SALESPERSON (SYMMETRIC) is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), TRAVELING SALESPERSON
PROBLEM.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TspDefs
public import CSLibExt.Complexity.NPComplete.TspMemNP


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tsp

/-!
# TRAVELING SALESPERSON (SYMMETRIC) is NP-complete

A symmetric integer-weighted complete graph, given by a symmetric weight matrix with zero
diagonal, and a bound `B`. The question is whether there is a tour visiting every vertex
exactly once whose total weight, including the return to the start, is at most `B`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Both halves of NP-completeness described in `WantedExt/README.md` are proved: membership in
`Cslib.Complexity.NP`, `tsp_mem_NP`, in `CSLibExt.Complexity.NPComplete.TspMemNP`, and the
polynomial-time reduction from SAT, `satDec_polyManyOneRed_tsp`, in
`CSLibExt.Complexity.NPComplete.TspHardness`.
-/

end MetaMathlibExt.Complexity.NPComplete.Tsp
