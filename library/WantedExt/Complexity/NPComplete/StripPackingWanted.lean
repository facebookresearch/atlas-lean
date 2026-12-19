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

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **STRIP PACKING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted stripPacking_mem_NP :
    stripPackingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to STRIP PACKING.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), STRIP PACKING (axis-aligned, no rotations). -/
public theorem_wanted satDec_polyManyOneRed_stripPacking :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec stripPackingDec

end MetaMathlibExt.Complexity.NPComplete.StripPacking
