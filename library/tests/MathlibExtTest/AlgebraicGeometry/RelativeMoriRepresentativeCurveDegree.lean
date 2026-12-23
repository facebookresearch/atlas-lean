/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.RelativeMoriRepresentativeCurveDegree

/-!
# Degrees on curves of real Cartier divisors with a given Weil divisor

Consequences of the invariance of the degree on a curve: a combination with zero Weil divisor has
degree zero, two Cartier divisors with the same Weil divisor have line bundles of the same degree on
every curve, and a coefficient of a combination can be split.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.RelativeMoriRepresentativeCurveDegree

open MathlibExt.AlgebraicGeometry.CartierCurveDegrees
open MathlibExt.AlgebraicGeometry.LogPairs
open MathlibExt.AlgebraicGeometry.NumericalCurveCones
open MathlibExt.AlgebraicGeometry.RelativeMoriContracts

universe u

variable {k : Type u} [Field k] {n : ℕ} {V : NormalVariety k n}

/-- A combination with zero Weil divisor has degree zero, like the empty combination. -/
private theorem combinationOnCurve_eq_zero (D : CartierCombination V) (h : D.divisor = 0)
    (C : Curve V.X) : combinationOnCurve D C = 0 := by
  let E : CartierCombination V :=
    { size := 0, components := fun i ↦ i.elim0, coefficients := fun i ↦ i.elim0 }
  have hE : E.divisor = 0 := by simp [CartierCombination.divisor, E]
  rw [combinationOnCurve_eq_of_divisor_eq D E (h.trans hE.symm) C]
  simp [combinationOnCurve, E]

private theorem curveDegrees_eq_of_divisor_eq (F G : CartierLine V) (h : F.divisor = G.divisor)
    (C : Curve V.X) : curveDegrees C F.line = curveDegrees C G.line := by
  let single (F : CartierLine V) : CartierCombination V :=
    { size := 1, components := fun _ ↦ F, coefficients := fun _ ↦ 1 }
  have hs (F : CartierLine V) : combinationOnCurve (single F) C = curveDegrees C F.line := by
    simp [combinationOnCurve, single]
  rw [← hs F, ← hs G]
  exact combinationOnCurve_eq_of_divisor_eq _ _ (by simp [CartierCombination.divisor, single, h]) C

/-- Splitting a coefficient of a combination does not change its degree. -/
private theorem combinationOnCurve_split [CharZero k] (F : CartierLine V) (r s : ℝ)
    (C : Curve V.X) :
    combinationOnCurve ⟨2, fun _ ↦ F, ![r, s]⟩ C = combinationOnCurve ⟨1, fun _ ↦ F, ![r + s]⟩ C :=
  WantedExt.AlgebraicGeometry.RelativeMoriContractionWanted.representative_curve_degree
    k n V _ _ (by simp [CartierCombination.divisor, add_smul]) C

end MathlibExtTest.AlgebraicGeometry.RelativeMoriRepresentativeCurveDegree
