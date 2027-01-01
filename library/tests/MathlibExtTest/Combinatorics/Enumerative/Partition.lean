/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.TwoColorSevenPowerPartitionHuffingXiInvPowEqSumGarvanM

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace TwoColorSevenPowerPartitionHuffingXiInvPowEqSumGarvanM

open MetaMathlibExt PowerSeries
open scoped PowerSeries.WithPiTopology

private noncomputable def f (k : ℕ) : ℚ⟦X⟧ := ∏' n : ℕ, (1 - X ^ (k * (n + 1)))

private noncomputable def t (j : ℕ) : ℚ⟦X⟧ := X ^ (7 * j) * f 49 ^ (4 * j) * (f 7 ^ (4 * j))⁻¹

example : PowerSeries.mk (fun n => if 7 ∣ n then coeff n (X ^ 2 * f 49 * (f 1)⁻¹) else 0) =
    7 * t 1 + 49 * t 2 := by
  have h := (huffing_xi_inv_pow_eq_sum_garvanM 1 (by decide)).1
  change _ = ∑ j ∈ Finset.Icc 1 2, (garvanM 1 j : ℚ⟦X⟧) * t j at h
  rw [show Finset.Icc 1 2 = {1, 2} by decide] at h
  simpa only [mul_one, pow_one, Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton, garvanM_one.1, garvanM_one.2, Nat.cast_ofNat, f] using h

private theorem constant_f (k : ℕ) (hk : k ≠ 0) : constantCoeff (f k) = 1 := by
  unfold f
  by_cases h : Multipliable (fun n : ℕ => 1 - (X : ℚ⟦X⟧) ^ (k * (n + 1)))
  · rw [h.map_tprod _ (WithPiTopology.continuous_constantCoeff ℚ)]
    simp [hk]
  · rw [tprod_eq_one_of_not_multipliable h, map_one]

example : coeff 21 (X ^ 16 * f 49 ^ 8 * (f 1 ^ 8)⁻¹) = 2464 := by
  have h := congrArg (coeff 21) (huffing_xi_inv_pow_eq_sum_garvanM 2 (by decide)).2
  calc
    _ = ∑ j ∈ Finset.Icc 1 14, (garvanM 8 (2 + j) : ℚ) * coeff 21 (t (2 + j)) := by
      simpa only [coeff_mk, ite_eq_left (by decide : 7 ∣ 21), map_sum, coeff_natCast_mul,
        f, t] using h
    _ = 2464 := by
      rw [Finset.sum_eq_single 1]
      · have ht : coeff 21 (t 3) = 1 := by
          rw [t, mul_assoc, show (21 : ℕ) = 0 + 7 * 3 by decide, coeff_X_pow_mul,
            coeff_zero_eq_constantCoeff_apply]
          simp [constant_f]
        change (garvanM 8 3 : ℚ) * coeff 21 (t 3) = 2464
        rw [ht, garvanM_eight_three]
        norm_num
      · intro j hj hne
        have hj' := (Finset.mem_Icc.mp hj).1
        rw [t, mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega), mul_zero]
      · simp

end TwoColorSevenPowerPartitionHuffingXiInvPowEqSumGarvanM
end MathlibExtTest.Combinatorics.Enumerative.Partition
