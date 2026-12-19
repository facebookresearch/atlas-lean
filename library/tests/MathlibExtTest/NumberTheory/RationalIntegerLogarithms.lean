/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RationalIntegerLogarithms
import Mathlib.NumberTheory.Real.Irrational

-- The prime 5 divides the base but cannot divide any power of 2.
example : Irrational (Real.logb 10 2) := by
  rintro ⟨q, hq⟩
  obtain ⟨c, u, v, hc, _, hv, h₁, h₂⟩ :=
    (Real.logb_nat_mem_rat_iff_common_pow (m := 10) (n := 2) (by decide) (by decide)).mp
      ⟨q, by simpa using hq.symm⟩
  have hdiv : c ∣ 2 := h₂ ▸ dvd_pow_self c hv.ne'
  obtain h | rfl := Nat.prime_two.eq_one_or_self_of_dvd c hdiv
  · omega
  · have H : 5 ∣ 2 ^ u := h₁ ▸ (by decide : 5 ∣ 10)
    exact (by decide : ¬5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow H)

-- Equal prime supports alone do not suffice; here a common base really exists.
example : ∃ q : ℚ, Real.logb 8 4 = (q : ℝ) := by
  apply (Real.logb_nat_mem_rat_iff_common_pow (m := 8) (n := 4) (by decide) (by decide)).mpr
  exact ⟨2, 3, 2, by decide, by decide, by decide, by decide, by decide⟩
