/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeilRank

/-! # Tests for Mordell–Weil rank -/

universe u v

namespace MordellWeilRankTest

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

-- Over `𝔽₂`, the curve `y² + y = x³ + x + 1` has only the point at infinity.
private def singlePointCurve : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 1, 1⟩

private instance : singlePointCurve.IsElliptic where
  isUnit := by
    rw [isUnit_iff_ne_zero]
    decide

private lemma noAffinePoints (x y : ZMod 2) : ¬ singlePointCurve.toAffine.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff]
  exact (show ∀ a b : ZMod 2, b ^ 2 + 0 * a * b + 1 * b ≠
    a ^ 3 + 0 * a ^ 2 + 1 * a + 1 from by decide) x y

example : singlePointCurve.mordellWeilRank = 0 := by
  refine singlePointCurve.mordellWeilRank_eq_zero_iff.mpr ?_
  intro P
  cases P with
  | zero =>
      change IsOfFinAddOrder (0 : singlePointCurve.toAffine.Point)
      exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨1, one_ne_zero, by simp⟩
  | some x y h => exact (noAffinePoints x y h.1).elim

-- The algebraic bridge recovers the number of free factors from a torsion quotient.
example {K : Type u} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (r : ℕ) (e : (W.toAffine.Point ⧸ Submodule.torsion ℤ W.toAffine.Point) ≃ₗ[ℤ] (Fin r → ℤ)) :
    W.mordellWeilRank = r := by
  calc
    W.mordellWeilRank = Module.rank ℤ W.toAffine.Point := W.mordellWeilRank_eq_rank_int
    _ = Module.rank ℤ (W.toAffine.Point ⧸ Submodule.torsion ℤ W.toAffine.Point) :=
      (rank_quotient_eq_of_le_torsion le_rfl).symm
    _ = r := by simpa [rank_fin_fun] using e.lift_rank_eq

-- If the extended curve has rank zero, all original points are torsion, across universes.
example {K : Type u} {L : Type v} [Field K] [DecidableEq K] [Field L] [DecidableEq L] [Algebra K L]
    (W : WeierstrassCurve K) [W.IsElliptic] (h : (W.map (algebraMap K L)).mordellWeilRank = 0) :
    ∀ P : W.toAffine.Point, IsOfFinAddOrder P := by
  apply (W.mordellWeilRank_eq_zero_iff).mp
  apply nonpos_iff_eq_zero.mp
  have hLift : Cardinal.lift.{v} W.mordellWeilRank ≤ Cardinal.lift.{v} (0 : Cardinal.{u}) := by
    simpa only [h, Cardinal.lift_zero] using W.lift_mordellWeilRank_le_baseChange L
  exact Cardinal.lift_le.mp hLift

end MordellWeilRankTest
