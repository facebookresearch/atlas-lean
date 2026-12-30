/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegrityPreservingCutDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Complexity.NPComplete.IntegrityPreservingCut
import CSLibExt.Complexity.NPComplete.IntegrityPreservingCutMemNP

/-!
# INTEGRITY PRESERVING CUT is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntegrityPreservingCut

/-- **INTEGRITY PRESERVING CUT is NP-complete.** The decision problem on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 3 (1982),
182-195, doi:10.1016/0196-6774(82)90018-9, problem [5] INTEGRITY PRESERVING CUT (reference: M.
Luby, private communication; transformation from 3SAT). P. van 't Hof, D. Paulusma and G. J.
Woeginger, "Partitioning graphs into connected parts", Theoretical Computer Science 410 (2009),
4834-4843, doi:10.1016/j.tcs.2009.06.028. -/
public theorem integrityPreservingCut_npComplete :
    Cslib.Complexity.NPComplete integrityPreservingCutDec :=
  Cslib.Complexity.NPComplete.mk integrityPreservingCut_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.Karp.sat3Dec_npComplete.2
      sat3Dec_polyManyOneRed_integrityPreservingCut)

end MetaMathlibExt.Complexity.NPComplete.IntegrityPreservingCut
