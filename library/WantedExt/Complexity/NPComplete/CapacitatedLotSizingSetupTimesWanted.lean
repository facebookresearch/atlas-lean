/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SAT reduces to MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY

Source:
W. W. Trigeiro, L. J. Thomas and J. O. McClain, "Capacitated lot sizing with setup times",
Management Science 35 (1989), 353-366, doi:10.1287/mnsc.35.3.353, p. 359;
I. Fragkos, Z. Degraeve and B. De Reyck, "A horizon decomposition approach for the
capacitated lot-sizing problem with setup times", INFORMS Journal on Computing 28 (2016),
465-482, doi:10.1287/ijoc.2016.0691, Sections 3 and 6.5.1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CapacitatedLotSizingSetupTimesDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedLotSizingSetupTimes

/-!
# SAT reduces to MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY

INSTANCE: `T` periods and `N` items; for item `i` a processing time `a_i` per unit, a setup
time `s_i` and demands `d_{it}`; a single resource with capacity `C_t` in period `t`.
QUESTION: is there a production plan without backlogging, i.e. production quantities
`x_{it} ≥ 0` whose cumulative production `∑_{u ≤ t} x_{iu}` covers the cumulative demand
`∑_{u ≤ t} d_{iu}` of every item `i` in every period `t` (starting from zero inventory), such
that in every period the processing time `∑_i a_i x_{it}` plus the setup times `s_i` of the
items with `x_{it} > 0` is at most `C_t`?

This is the feasibility problem of the capacitated lot-sizing problem with setup times
(CLST), in the formulation recorded by Fragkos, Degraeve and De Reyck (Section 3):
production quantities are nonnegative reals and a setup indicator `y_{it} ∈ {0, 1}` must be
`1` whenever `x_{it} > 0`. Trigeiro, Thomas and McClain call this feasibility test NP-complete
(p. 359, quoted by Fragkos, Degraeve and De Reyck, Section 6.5.1). Data are natural
numbers in the canonical binary encoding; items and periods are numbered from `0` below.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the hardness half of NP-completeness: a polynomial-time many-one reduction
`Cslib.Complexity.PolyManyOneRed` from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SAT reduces to MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Trigeiro, Thomas and McClain (1989); Fragkos, Degraeve and
De Reyck (2016). -/
public theorem_wanted satDec_polyManyOneRed_capacitatedLotSizingSetupTimes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec capacitatedLotSizingSetupTimesDec

end MetaMathlibExt.Complexity.NPComplete.CapacitatedLotSizingSetupTimes
