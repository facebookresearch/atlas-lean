/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ROMAN DOMINATION is NP-complete

Source:
E. J. Cockayne, P. A. Dreyer Jr., S. M. Hedetniemi, and S. T. Hedetniemi, "Roman domination in
graphs", Discrete Mathematics 278 (2004), 11-22.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RomanDominationDefs
public import CSLibExt.Complexity.NPComplete.RomanDominationMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RomanDomination

/-!
# ROMAN DOMINATION is NP-complete

An undirected graph and a bound `K`. The question is whether there is a Roman dominating
function: a labeling with values `0, 1, 2` such that every `0`-vertex has a `2`-neighbor, and
the total label weight is at most `K`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `romanDomination_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.RomanDominationMemNP`.
-/

/-- **SAT reduces to ROMAN DOMINATION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: E. J. Cockayne, P. A. Dreyer Jr., S. M. Hedetniemi, and S.
T. Hedetniemi, "Roman domination in graphs", Discrete Mathematics 278 (2004), 11-22. -/
public theorem_wanted satDec_polyManyOneRed_romanDomination :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec romanDominationDec

end MetaMathlibExt.Complexity.NPComplete.RomanDomination
