/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPathsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPathsHardness
import CSLibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPathsMemNP

/-!
# DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPaths

/-- **DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS is NP-complete.**

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND41] MAXIMUM LENGTH-BOUNDED DISJOINT PATHS, p.
217. A. Itai, Y. Perl, and Y. Shiloach, "The complexity of finding maximum disjoint paths with
length constraints", Networks 12 (1982), 277-286, doi:10.1002/net.3230120306. -/
public theorem directedMaximumLengthBoundedDisjointPaths_npComplete :
    Cslib.Complexity.NPComplete directedMaximumLengthBoundedDisjointPathsDec :=
  Cslib.Complexity.NPComplete.mk directedMaximumLengthBoundedDisjointPaths_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_directedMaximumLengthBoundedDisjointPaths)

end MetaMathlibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPaths
