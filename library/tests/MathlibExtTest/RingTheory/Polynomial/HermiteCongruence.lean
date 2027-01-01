/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.HermiteCongruence

open Polynomial

-- At index zero and composite modulus nine, the binomial factor alone does not suffice.
example : (9 : ℤ) ∣ (hermite 9).coeff 3 ∧ ¬ 9 ∣ Nat.choose 9 3 := by
  refine ⟨?_, by decide⟩
  simpa [coeff_sub, coeff_X_pow] using
    dvd_coeff_hermite_add_sub_X_pow_mul (m := 9) (by decide) (by decide) 0 3

-- Even moduli can fail already at the constant coefficient.
example : ¬ (4 : ℤ) ∣ (hermite 4 - X ^ 4).coeff 0 := by
  rw [coeff_sub, coeff_X_pow, coeff_hermite]
  decide
