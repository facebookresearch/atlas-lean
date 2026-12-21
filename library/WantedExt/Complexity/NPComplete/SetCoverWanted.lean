/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SET COVER is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), SET COVER; R. M. Karp,
"Reducibility among combinatorial problems" (1972).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SetCoverDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SetCover

/-!
# SET COVER is NP-complete

A universe of size `n`, a list of subsets, and a bound `K`. The question is whether at most `K`
subsets cover the universe.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the hardness half of NP-completeness described in `WantedExt/README.md`:
a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from VERTEX COVER
(`Cslib.Complexity.Karp.vertexCoverDec`).
-/

/-- **VERTEX COVER reduces to SET COVER.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), SET COVER; R. M. Karp, "Reducibility among combinatorial problems" (1972).
-/
public theorem_wanted vertexCoverDec_polyManyOneRed_setCover :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec setCoverDec

end MetaMathlibExt.Complexity.NPComplete.SetCover
