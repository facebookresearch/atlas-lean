/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM CUT is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), MAXIMUM CUT.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.MaxCutDefs
public import CSLibExt.Complexity.NPComplete.MaxCut


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxCut

/-!
# MAXIMUM CUT is NP-complete

An undirected graph and a bound `K`. The question is whether the vertices can be split into two
sets with at least `K` edges crossing between them, witnessed by a sublist of at least `K`
crossing edges.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from
SAT (`Cslib.CookLevin.satDec`), one of the two halves of NP-completeness described in
`WantedExt/README.md`. The theorem `maxCut_mem_NP`, membership in `Cslib.Complexity.NP`, is proved
in the module `MaxCut` of `CSLibExt.Complexity.NPComplete`.
-/

/-- **SAT reduces to MAXIMUM CUT.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MAXIMUM CUT. -/
public theorem_wanted satDec_polyManyOneRed_maxCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxCutDec

end MetaMathlibExt.Complexity.NPComplete.MaxCut
