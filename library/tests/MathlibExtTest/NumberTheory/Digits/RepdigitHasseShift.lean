/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.RepdigitHasseShift

open MathlibExt.NumberTheory.NearRepdigit

-- Order zero uses just the original polynomial evaluated at reciprocals.
example {m l B : ℕ} {r z u : Fin m → ℕ} {C Y : ℤ} (a : Coefficients r l C)
    (hl : 0 < l) (hC : C ≠ 0) (hz : ∀ i, 0 < z i)
    (hne : (∑ j, (a.coeff j : ℚ) * ∏ i, (z i : ℚ)⁻¹ ^ (j i : ℕ)) ≠ 0)
    (hY : Y ^ l ≡ C [ZMOD (10 : ℤ) ^ B])
    (hd : ∀ i, (10 : ℤ) ^ u i ∣ Y - z i)
    (hb : ∀ h : Box r, threshold m ≤ weight r (coords h) → B ≤ ∑ i, u i * (h i : ℕ)) :
    C ^ (∑ i, r i) * cleared a z 0 ≠ 0 ∧
      (10 : ℤ) ^ B ∣ C ^ (∑ i, r i) * cleared a z 0 := by
  refine shift_divisibility a hl hC hz ?_ hY hd ?_
  · simpa using hne
  · intro h hw _
    simpa using hb h hw
