/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LucasLehmerRationalSeedComplete

open MetaMathlibExt

namespace MathlibExtTest.NumberTheory.LucasLehmerRationalSeedComplete

-- Positive test for `mersenne_prime_iff_lucasLehmer_six_div_five` in the `n % 4 = 3` branch:
-- `n = 7` (`M_7 = 127` is prime), so the 5th iterate of `x ↦ x² - 2` from `6 * 5⁻¹` is `0`.
example :
    (fun x : ZMod (mersenne 7) => x ^ 2 - 2)^[5] (6 * 5⁻¹) = 0 := by
  have h := (mersenne_prime_iff_lucasLehmer_six_div_five (n := 7) (by norm_num)).1 (by norm_num)
  exact h.mp (by decide)

-- Positive test for `mersenne_prime_iff_lucasLehmer_six_div_five` in the `n % 4 = 1` branch:
-- `n = 5` (`M_5 = 31` is prime), so the 2nd iterate of `x ↦ x² - 2` from `6 * 5⁻¹` is `0`.
example :
    (fun x : ZMod (mersenne 5) => x ^ 2 - 2)^[2] (6 * 5⁻¹) = 0 := by
  have h := (mersenne_prime_iff_lucasLehmer_six_div_five (n := 5) (by norm_num)).2 (by norm_num)
  exact h.mp (by decide)

-- Positive test for `mersenne_prime_iff_lucasLehmer_six_div_five` on a composite Mersenne number:
-- `n = 9` (`M_9 = 511 = 7 * 73`, `9 % 4 = 1`), so the 6th iterate is nonzero.
example :
    (fun x : ZMod (mersenne 9) => x ^ 2 - 2)^[6] (6 * 5⁻¹) ≠ 0 := by
  have h := (mersenne_prime_iff_lucasLehmer_six_div_five (n := 9) (by norm_num)).2 (by norm_num)
  refine mt h.mpr fun hp => ?_
  have h7 : 7 = mersenne 9 :=
    (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (by decide : 7 ∣ mersenne 9)
  exact absurd h7 (by decide)

-- Positive test for `lehmerV_two_neg_one`.
example :
    lehmerV 2 (-1) 2 = 4 ∧ lehmerV 2 (-1) 4 = 14 ∧ lehmerV 2 (-1) 8 = 194 :=
  lehmerV_two_neg_one

-- Negative boundary test: the `n % 4 = 3` iterate count `n - 2` does NOT work when `n % 4 = 1`.
-- At `n = 5` (`3 ≤ 5`, `M_5 = 31` is prime, `5 % 4 = 1 ≠ 3`), the `(n - 2) = 3`rd iterate is
-- `-2 ≠ 0`, so the `n % 4 = 3` equivalence fails without `n % 4 = 3`.
example :
    3 ≤ 5 ∧ ¬ (5 % 4 = 3) ∧
      ¬ ((mersenne 5).Prime ↔
        (fun x : ZMod (mersenne 5) => x ^ 2 - 2)^[5 - 2] (6 * 5⁻¹) = 0) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro hiff
  have h0 : (fun x : ZMod (mersenne 5) => x ^ 2 - 2)^[3] (6 * 5⁻¹) = 0 :=
    hiff.mp (by decide)
  have h2 : (fun x : ZMod (mersenne 5) => x ^ 2 - 2)^[2] (6 * 5⁻¹) = 0 :=
    ((mersenne_prime_iff_lucasLehmer_six_div_five (n := 5) (by norm_num)).2 (by norm_num)).mp
      (by decide)
  have hstep : (fun x : ZMod (mersenne 5) => x ^ 2 - 2)^[3] (6 * 5⁻¹) =
      ((fun x : ZMod (mersenne 5) => x ^ 2 - 2)^[2] (6 * 5⁻¹)) ^ 2 - 2 :=
    Function.iterate_succ_apply' _ 2 _
  rw [h2] at hstep
  rw [hstep] at h0
  revert h0
  decide

end MathlibExtTest.NumberTheory.LucasLehmerRationalSeedComplete
