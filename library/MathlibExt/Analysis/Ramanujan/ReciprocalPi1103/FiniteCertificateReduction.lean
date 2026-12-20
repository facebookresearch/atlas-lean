/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.ListPolyClosure
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.RussellKAssembly

/-!
# The Russell certificate and Ramanujan’s formula

Divisibility by the Russell polynomial forces the differential polynomial to vanish on the
analytic cusp. The resulting period transformation evaluates the series in equation (44).
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Ramanujan1103
open Selector MathlibExt.Analysis.Ramanujan

/- Ramanujan's (44) from the finite polynomial divisibility certificate. -/
theorem hasSum_1103_of_tangent_vanishing (hK : tangentVanishing) :
    HasSum (fun n : ℕ => (2 * Real.sqrt 2 / 9801) * ramanujan1103Term n) Real.pi⁻¹ := by
  apply hasSum_1103_of_branch_K
  intro A hA A0 hP hn
  have s := isListPoly_sumCoord
  have u := isListPoly_prodCoord
  exact cusp_K_of_tangent s u (isListPoly_tangent s) (isListPoly_tangent u)
    (isListPoly_tangent (isListPoly_tangent s)) (isListPoly_tangent (isListPoly_tangent u)) hK hA A0
    (hP.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) hn

end Ramanujan1103

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
