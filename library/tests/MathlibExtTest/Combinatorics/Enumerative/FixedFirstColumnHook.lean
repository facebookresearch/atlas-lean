/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.WellKnown
import MathlibExt.Combinatorics.Enumerative.FixedFirstColumnHook

namespace MetaMathlibExt.fixedFirstColumnHook_part_genFun

open Finset PowerSeries MathlibExt

private noncomputable def series (n k : ℕ) (h : ℤ) : ℚ⟦X⟧ :=
  ∑ s ∈ range (n + 1),
    X ^ ((s : ℤ) * (k + 1) + k * (k - h)).toNat *
      (qPochFin X ((s : ℤ) + k - h - 1).toNat)⁻¹ * gaussBinom X (s + k - 1) (k - 1)

-- The empty partition contributes no fixed hook.
example : coeff 0 (series 0 1 0) = 0 := by
  rw [series, ← fixedFirstColumnHook_part_genFun _ _ _ (by decide) (by decide)]
  decide

-- A negative shift allows both (3, 1) and (1, 1, 1, 1), with different hook rows.
example : coeff 4 (series 4 1 (-1)) = 2 := by
  have inv : (1 - X : ℚ⟦X⟧)⁻¹ = mk 1 :=
    ((PowerSeries.eq_inv_iff_mul_eq_one (by simp)).2 (mk_one_mul_one_sub_eq_one ℚ)).symm
  norm_num [series, map_sum, sum_range_succ, mul_assoc, coeff_X_pow_mul', qPochFin_succ,
    coeff_zero_eq_constantCoeff_apply, inv, map_mul]

-- The repeated parts in (2, 2, 2) give exactly one qualifying row.
private def threeTwos : Nat.Partition 6 := ⟨{2, 2, 2}, by decide, by decide⟩

example : (Icc 1 6).filter (fun r => IsFixedColumnHook threeTwos 1 r 1 ∧
    partitionRowLen threeTwos r = 2) = {2} := by
  decide

end MetaMathlibExt.fixedFirstColumnHook_part_genFun

namespace MetaMathlibExt.fixedFirstColumnHook_hook_genFun

open Finset PowerSeries MathlibExt

private noncomputable def hookSeries (k : ℕ) (h : ℤ) : ℚ⟦X⟧ :=
  ∑ l ∈ Icc 1 k, X ^ ((k : ℤ) + l * (k - h - 1)).toNat *
    (qPochFin X ((k : ℤ) - h - 1).toNat)⁻¹ * gaussBinom X (k - 1) (l - 1)

-- No row of the empty partition carries a hook.
example : coeff 0 (hookSeries 1 0) = 0 := by
  rw [hookSeries, ← fixedFirstColumnHook_hook_genFun _ _ _ (by decide) (by decide)]
  decide

-- With h = k - 1 the hook is in row one. For size 3 in a partition of 4,
-- only (2,2) contributes, through the nonconstant term of the middle Gaussian binomial.
example : ((univ : Finset (Nat.Partition 4)).filter (fun p => ((Icc 1 4).filter (fun s =>
    IsFixedColumnHook p 1 s 2 ∧ partitionHookLength p s 1 = 3)).Nonempty)).card = 1 := by
  have h := fixedFirstColumnHook_hook_genFun 4 3 2 (by decide) (by decide)
  have hc : coeff 4 (hookSeries 3 2) = 1 := by
    norm_num [hookSeries, show Icc 1 3 = {1, 2, 3} by decide, gaussBinom, mul_add,
      map_add, ← pow_succ, coeff_X_pow]
  exact_mod_cast h.trans hc

-- For h = -1 and k = 1, the only qualifying partition of n + 2 is (n + 1, 1).
example (n : ℕ) : ((univ : Finset (Nat.Partition (n + 2))).filter (fun p =>
    ((Icc 1 (n + 2)).filter (fun s => IsFixedColumnHook p 1 s (-1) ∧
      partitionHookLength p s 1 = 1)).Nonempty)).card = 1 := by
  have h := fixedFirstColumnHook_hook_genFun (n + 2) 1 (-1) (by decide) (by decide)
  have inv : (1 - X : ℚ⟦X⟧)⁻¹ = mk 1 :=
    ((PowerSeries.eq_inv_iff_mul_eq_one (by simp)).2 (mk_one_mul_one_sub_eq_one ℚ)).symm
  have hc : coeff (n + 2) (hookSeries 1 (-1)) = 1 := by
    norm_num [hookSeries, qPochFin_succ, inv, coeff_X_pow_mul']
  exact_mod_cast h.trans hc

end MetaMathlibExt.fixedFirstColumnHook_hook_genFun
