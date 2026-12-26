/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.RepdigitRothMatrix

open MathlibExt.NumberTheory.NearRepdigit

-- At the zero index the support condition kills the coefficient and the
-- residue equation kills the corresponding weighted sum.
example {m l : ℕ} {r : Fin m → ℕ} {C : ℤ} (hC : C ≠ 0) (hm : 0 < m)
    (hr : ∀ i, 0 < r i) (hp : ((l + 1 : ℕ) : ℝ) ≤ 2 * m * (1 / 100 : ℝ) ^ 2)
    (s : Fin l) :
    ∃ a : Coefficients r l C, a.coeff 0 = 0 ∧
      ∑ j, residueEntry C (0 : Box r) s j * a.coeff j = 0 := by
  obtain ⟨a⟩ := exists_coefficients hC hm hr hp
  have hz : weight r (coords (0 : Box r)) < threshold m := by
    simp [weight, coords, threshold]
    positivity
  exact ⟨a, by_contra fun h ↦ hz.not_ge (a.support _ h), a.residue _ hz s⟩
