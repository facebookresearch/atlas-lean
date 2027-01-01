/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.PeriodGroupPositionModels

/-!
# A weight frame for the standard period lattice

Fix a marked untilt `T`, a lift `L` of the coefficient field to its positive de Rham period ring
`B_dR⁺`, and a parameter `x` generating the first filtration ideal. In the ambient space over
`B_dR⁺[1/x]`, the requested basis of the standard integral lattice has columns obtained by
applying `L` to the given weight basis.

## References

* [L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*
  (§§VI.1–VI.2)][farguesScholzeGeometrizationV4] (not read; unverified).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.PeriodGroupPositions

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicGroupPointRepresentations

open MathlibExt.AlgebraicGeometry.LocalWittCoefficientFields
open MathlibExt.AlgebraicGeometry.RelativeFarguesFontaineRings
open MathlibExt.AlgebraicGeometry.MarkedUntiltingPeriodModels
open MathlibExt.AlgebraicGeometry.PeriodGroupPositionModels

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (C : CoefficientData p E)
  {S : Base p C} (T : Untilting p C S) (L : ScalarLift p C S T) (x : Parameter p C T L)
  (G : Over (Spec (.of E.field))) [GrpObj G]

end WantedExt.AlgebraicGeometry.PeriodGroupPositions
