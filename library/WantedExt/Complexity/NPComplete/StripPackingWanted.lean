/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# STRIP PACKING is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), STRIP PACKING (axis-
aligned, no rotations).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.StripPackingDefs
public import CSLibExt.Complexity.NPComplete.StripPackingMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StripPacking

/-!
# STRIP PACKING is NP-complete

Axis-aligned rectangles with integer dimensions, a strip of width `W`, and a height bound `H`.
The question is whether the rectangles can be placed at integer coordinates inside the strip
without overlap, with no rotations. Rectangles must have positive width and height: degenerate
zero-area items are malformed.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `stripPacking_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.StripPackingMemNP`.
-/

/-- **SAT reduces to STRIP PACKING.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), STRIP PACKING (axis-aligned, no rotations). -/
public theorem_wanted satDec_polyManyOneRed_stripPacking :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec stripPackingDec

end MetaMathlibExt.Complexity.NPComplete.StripPacking
