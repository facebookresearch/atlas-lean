/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.Topology.ChernNumber

@[expose] public section

open CondensedMatter.BandTheory CondensedMatter.Topology

namespace PhyslibExtTest.CondensedMatter.Topology.ChernNumber

local notation "BrillouinPlane" => EuclideanSpace ℝ (Fin 2)

/-! ### The Chern number of a constant band -/

/-- A constant family of matrices has Berry curvature `0` at every point. -/
theorem berryCurvature_const {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (k : BrillouinPlane) :
    berryCurvature (fun _ => P) k = 0 := by
  simp [berryCurvature, berryCurvatureComplex, kPartialMatrix, kPartial, lineDeriv, deriv_const']

/-- A constant band has Chern number `0`, for every basis of the Brillouin plane. -/
example {N : ℕ} (b : Module.Basis (Fin 2) ℝ BrillouinPlane) (P : Matrix (Fin N) (Fin N) ℂ) :
    chernNumber b (fun _ => P) = 0 := by
  simp [chernNumber, berryCurvature_const]

end PhyslibExtTest.CondensedMatter.Topology.ChernNumber
