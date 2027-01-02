/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SaturatedTreatmentSIBifurcation

/-!
# Tests for the bifurcations of the SI model with saturated treatment

The absence of endemic equilibria at $R_0 = 1$ under a forward bifurcation, endemic equilibria
staying away from $I = 0$ above the threshold under a backward bifurcation, and a transmission rate
at which the endemic equilibrium has a linear center.
-/

namespace DomainsTest.Biology.Epidemiology.SaturatedTreatmentSIBifurcation

open Domains.Biology.Epidemiology.SaturatedTreatmentSI
open MathlibExt.Biology.Dynamics.PlanarStability

-- With `b = 1 > d/((δ + 1)β) = 1/2` (forward bifurcation) there is no endemic equilibrium at
-- `R₀ = 1`, that is at `A = 2`.
example : endemicSet ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩ 2 = ∅ :=
  (bifurcation_forward _ (by norm_num)).2 2 (by rw [reproductionNumber_eq]; norm_num)

-- With `b = 1/10 < 1/2` (backward bifurcation) the endemic equilibria with `R₀ ≥ 1` keep a
-- number of infecteds bounded away from `0`.
example : ∃ ε > 0, ∀ A, 1 ≤ reproductionNumber ⟨1, 1, 1, 1 / 10, one_pos, one_pos, one_pos,
    by norm_num⟩ A → ∀ q ∈ endemicSet ⟨1, 1, 1, 1 / 10, one_pos, one_pos, one_pos, by norm_num⟩ A,
      ε ≤ q 1 :=
  (bifurcation_backward _ (by norm_num)).2

-- The hypotheses of `exists_center` hold for `A = 7/2`, `d = 1/10` and `δ = b = 1`.
example : ∃ p' : Params, p'.d = 1 / 10 ∧ 1 < reproductionNumber p' (7 / 2) ∧
    ∃ q ∈ endemicSet p' (7 / 2), ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
      HasFDerivAt (field p' (7 / 2)) (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) q ∧
        linearType J.trace J.det = .center := by
  obtain ⟨p', hd, -, -, -, -, hR, -, hq⟩ := exists_center
    ⟨1 / 10, 1, 1, 1, by norm_num, one_pos, one_pos, one_pos⟩ (A := 7 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨p', hd, hR, hq⟩

end DomainsTest.Biology.Epidemiology.SaturatedTreatmentSIBifurcation
