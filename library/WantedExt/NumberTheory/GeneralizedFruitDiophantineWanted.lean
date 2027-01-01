/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import MathlibExt.NumberTheory.GeneralizedFruitDiophantine
public import MathlibExt.NumberTheory.ShortWeierstrassTorsionIntegral
public import MathlibExt.NumberTheory.SquarefreeArithmeticProgression
public import MathlibExt.NumberTheory.SquarefreeOneModEight
public import MathlibExt.NumberTheory.GeneralizedFruitDiophantineTwoUnramifiedDegreeOnePrimesNonemptyIffQuadratic
public import MathlibExt.NumberTheory.GeneralizedFruitDiophantineWeierstrassTorsionNotPrimePowIntegral

namespace MetaMathlibExt

@[expose] public section

open NumberField Filter Topology

/-- **Discriminant of the curve $E_\alpha$.** For every commutative ring $R$ and every
$\alpha \in R$, the Weierstrass curve $E_\alpha : y^2 - \alpha x y = x^3 - (\alpha^2 + 5)$ over $R$
has discriminant $\alpha^8 + 5\alpha^6 - 432\alpha^4 - 4320\alpha^2 - 10800$.

Source: Satyabrat Sahoo and Shanta Laishram, *Generalized Fruit Diophantine Equation over
Number Fields*, INTEGERS 26 (2026), Article A21, proof of Theorem 4. -/
public theorem fruitWeierstrassCurve_Δ {R : Type*} [CommRing R] (α : R) :
    (fruitWeierstrassCurve α).Δ =
      α ^ 8 + 5 * α ^ 6 - 432 * α ^ 4 - 4320 * α ^ 2 - 10800 := by
  simp only [fruitWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

end

end MetaMathlibExt
