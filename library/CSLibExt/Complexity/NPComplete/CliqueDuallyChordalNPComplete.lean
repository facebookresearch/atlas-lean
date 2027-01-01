/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CliqueDuallyChordalDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CliqueDuallyChordalHardness
import CSLibExt.Complexity.NPComplete.CliqueDuallyChordalMemNP

/-!
# CLIQUE on dually chordal graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueDuallyChordal

/-- **CLIQUE on dually chordal graphs is NP-complete.** The decision problem on bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT19] CLIQUE (the parent problem). A.
Brandstädt, V. D. Chepoi and F. F. Dragan, "The algorithmic use of hypertree structure and
maximum neighbourhood orderings", Discrete Applied Mathematics 82(1-3) (1998), 43-77,
doi:10.1016/s0166-218x(97)00125-x (cited by Wikipedia, "Dually chordal graph", for this result).
A. Leitert, "3-Colourability of dually chordal graphs in linear time", arXiv:1206.0233 (2012),
Section 3. ISGCI, *Information System on Graph Classes and their Inclusions*, class gc_185
(dually chordal), problem Clique: NP-complete (note ref_1504: the universal-vertex reduction,
communicated by V. Santos). -/
public theorem cliqueDuallyChordal_npComplete :
    Cslib.Complexity.NPComplete cliqueDuallyChordalDec :=
  Cslib.Complexity.NPComplete.mk cliqueDuallyChordal_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_cliqueDuallyChordal)

end MetaMathlibExt.Complexity.NPComplete.CliqueDuallyChordal
