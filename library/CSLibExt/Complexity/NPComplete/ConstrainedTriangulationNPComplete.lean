/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConstrainedTriangulationDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ConstrainedTriangulationHardness
import CSLibExt.Complexity.NPComplete.ConstrainedTriangulationMemNP

/-!
# CONSTRAINED TRIANGULATION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation

/-- **CONSTRAINED TRIANGULATION is NP-complete.**

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND45] CONSTRAINED TRIANGULATION. E. L. Lloyd, "On
triangulations of a set of points in the plane", Proc. 18th Annual Symposium on Foundations of
Computer Science (FOCS 1977), 228-240, doi:10.1109/SFCS.1977.21. -/
public theorem constrainedTriangulation_npComplete :
    Cslib.Complexity.NPComplete constrainedTriangulationDec :=
  Cslib.Complexity.NPComplete.mk constrainedTriangulation_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_constrainedTriangulation)

end MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation
