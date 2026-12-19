/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.MoranFixationTimes

/-! Tests for the mean fixation times of the Moran process: the Moran chain as an absorbing
birth–death chain (non-vacuity witness), exact values for small populations against the
first-step equations, the symmetry of single-mutant fixation times, the exchange of the types,
and the main theorem. -/

open Real Filter Asymptotics

namespace DomainsTest.Biology.PopulationGenetics.MoranFixationTimes

open Domains.Biology.PopulationGenetics.MoranFixationTimes
open MathlibExt.Biology.PopulationGenetics.Moran
open MathlibExt.Probability.BirthDeathChain

/-! ### The Moran chain as an absorbing birth–death chain (non-vacuity witness) -/

/-- The Moran chain with `N = 3`, `r = 2` satisfies the hypotheses of the birth–death results. -/
example : IsAbsorbingBirthDeath (moranMatrix 3 (r := 2) two_pos) (moranUp 2 3) (moranDown 2 3) :=
  isAbsorbingBirthDeath two_pos (by norm_num)

/-! ### Exact values for small populations

The values below solve the first-step equations of the chain with exact rational arithmetic:
`h_i` (fixation probability), `t_i`, and `θ_i = h_i t^N_i` with
`θ_i = h_i + ∑_j P(i, j) θ_j`. -/

/-- `N = 2`, `r = 2`: from one A individual a step fixes A with probability `1/3`, fixes B with
probability `1/6` and changes nothing otherwise, so absorption takes `2` steps on average, with or
without conditioning. -/
example : meanFixationTimeA 2 (r := 2) two_pos 1 = 2 := by
  rw [meanFixationTimeA_one_eq two_pos (by norm_num) le_rfl]
  norm_num [Finset.sum_Ico_succ_top]

example : meanAbsorptionTime 2 (r := 2) two_pos 1 = 2 := by
  rw [meanAbsorptionTime_one_eq two_pos (by norm_num) le_rfl]
  norm_num [Finset.sum_Ico_succ_top]

/-- `N = 3`, `r = 2`: `t^N_1 = 81/14`, `t^N_2 = 53/14`, `t^0_1 = 23/7`, `t_1 = 33/7`,
`t_2 = 57/14`. -/
example : meanFixationTimeA 3 (r := 2) two_pos 1 = 81 / 14 := by
  rw [meanFixationTimeA_one_eq two_pos (by norm_num) (by norm_num)]
  norm_num [Finset.sum_Ico_succ_top]

example : meanFixationTimeA 3 (r := 2) two_pos 2 = 53 / 14 := by
  rw [meanFixationTimeA_eq two_pos (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_Ico_succ_top]

example : meanFixationTimeB 3 (r := 2) two_pos 1 = 23 / 7 := by
  rw [meanFixationTimeB_eq two_pos (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_Ico_succ_top]

example : meanAbsorptionTime 3 (r := 2) two_pos 1 = 33 / 7 := by
  rw [meanAbsorptionTime_one_eq two_pos (by norm_num) (by norm_num)]
  norm_num [Finset.sum_Ico_succ_top]

example : meanAbsorptionTime 3 (r := 2) two_pos 2 = 57 / 14 := by
  rw [meanAbsorptionTime_eq two_pos (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_Ico_succ_top]

/-- Neutral process, `N = 3`: `t_fix = N (N - 1) = 6`. -/
example : meanFixationTimeA 3 one_pos 1 = 6 := by
  rw [meanFixationTimeA_neutral (by norm_num) (by norm_num)]
  norm_num [Finset.sum_Ico_succ_top]

/-- An index above `N` is read as `N`. -/
example : meanFixationTimeA 3 (r := 2) two_pos 7 = meanFixationTimeA 3 (r := 2) two_pos 3 := by
  simp [meanFixationTimeA]

/-! ### Symmetry and exchange of the types -/

/-- `t^N_1 = t^0_{N-1}`: for `N = 3`, `r = 2`, both are `81/14`. -/
example : meanFixationTimeA 3 (r := 2) two_pos 1 = meanFixationTimeB 3 (r := 2) two_pos 2 :=
  meanFixationTimeA_one_eq_meanFixationTimeB two_pos (by norm_num)

example : meanFixationTimeB 3 (r := 2) two_pos 2 = 81 / 14 := by
  rw [← meanFixationTimeA_one_eq_meanFixationTimeB two_pos (by norm_num),
    meanFixationTimeA_one_eq two_pos (by norm_num) (by norm_num)]
  norm_num [Finset.sum_Ico_succ_top]

/-- Exchanging the types: `t^N_i` for `r` is `t^0_{N-i}` for `1 / r`. -/
example : meanFixationTimeA 4 (r := 2) two_pos 1 = meanFixationTimeB 4 (inv_pos.2 two_pos) 3 :=
  meanFixationTimeA_eq_meanFixationTimeB_rev two_pos (by norm_num)

example : meanAbsorptionTime 4 (r := 2) two_pos 1 = meanAbsorptionTime 4 (inv_pos.2 two_pos) 3 :=
  meanAbsorptionTime_eq_rev two_pos (by norm_num)

/-! ### The main theorem -/

/-- `t_fix` for `r = 2`, with the constant term `-9/2`. -/
example : (fun N : ℕ => meanFixationTimeA N (r := 2) two_pos 1 -
    ((N : ℝ) * ((2 + 1) / |2 - 1|) * (log N + eulerMascheroniConstant + log (1 - min 2 2⁻¹)) -
      ((2 + 1) / (2 - 1)) ^ 2 / 2)) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) :=
  (moran_meanFixationTime_asymptotics two_pos).2.1 (by norm_num)

/-- `t_fix` for `r = 1 / 2` has the same expansion as for `r = 2`. -/
example : (fun N : ℕ => meanFixationTimeA N (r := 1 / 2) (by norm_num) 1 -
    ((N : ℝ) * ((1 / 2 + 1) / |1 / 2 - 1|) *
        (log N + eulerMascheroniConstant + log (1 - min (1 / 2) (1 / 2)⁻¹)) -
      ((1 / 2 + 1) / (1 / 2 - 1)) ^ 2 / 2)) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) :=
  (moran_meanFixationTime_asymptotics (by norm_num)).2.1 (by norm_num)

/-- `t_1` for `0 < r < 1`. -/
example : (fun N : ℕ => meanAbsorptionTime N (r := 1 / 2) (by norm_num) 1 -
    (-log (1 - 1 / 2) / (1 / 2) * N + 1 / 2 / (1 - 1 / 2))) =O[atTop]
      (fun N : ℕ => (N : ℝ)⁻¹) :=
  (moran_meanFixationTime_asymptotics (by norm_num)).2.2.2.1 (by norm_num)

/-- The fixed-fraction expansions for `r = 2` and `x = 1 / 3`. -/
example := (moran_meanFixationTime_asymptotics two_pos).2.2.2.2.1 (by norm_num) 1 3
  (by norm_num) (by norm_num)

/-- The neutral expansion for `x = 1 / 2`. -/
example := (moran_meanFixationTime_asymptotics one_pos).2.2.2.2.2.2 rfl 1 2 (by norm_num)
  (by norm_num)

end DomainsTest.Biology.PopulationGenetics.MoranFixationTimes
