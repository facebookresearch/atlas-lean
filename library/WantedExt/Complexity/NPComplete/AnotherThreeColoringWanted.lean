/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ANOTHER 3-COLORING is NP-complete

Source:
D. P. Dailey, "Uniqueness of colorability and colorability of planar 4-regular graphs are
NP-complete", Discrete Mathematics 30(3) (1980), 289-293, doi:10.1016/0012-365X(80)90236-8;
Shalu M. A. and C. Antony, "Hardness transitions and uniqueness of acyclic colouring", Discrete
Applied Mathematics 345 (2024), 77-98, doi:10.1016/j.dam.2023.11.030, Section 1.4.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.AnotherThreeColoringDefs

/-!
# Hardness of ANOTHER 3-COLORING

The remaining reduction starts from 3-COLOR. Its target uses the same edge-list and
color-list encoding as the membership theorem `anotherThreeColoring_mem_NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AnotherThreeColoring

/-- **3-COLOR reduces to ANOTHER 3-COLORING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Dailey (1980), as recorded by Shalu and Antony (2024). -/
public theorem_wanted col3Dec_polyManyOneRed_anotherThreeColoring :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.col3Dec anotherThreeColoringDec

end MetaMathlibExt.Complexity.NPComplete.AnotherThreeColoring
