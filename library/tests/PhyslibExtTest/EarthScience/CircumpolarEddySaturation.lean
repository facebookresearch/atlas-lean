/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Tactic.NormNum
import PhyslibExt.EarthScience.CircumpolarEddySaturation

/-!
# Eddy saturation checks

Concrete consumers of `PhyslibExt.EarthScience.CircumpolarEddySaturation`: the equilibrium
transport at `H = 2, L = 3, N = 1, f = -1, α₂ = 1, lam = 1`, equal transport for two equilibria
with different eddy energies, and the role of `J > 0`.

## i. Overview

These are elaboration and non-vacuity checks, not new results. With the parameters above the
balance gives the shear `s = 1`, so the transport is `T = 3 * 2 * (2 * 1 / 2) = 6`, which is
`1 * 1 * 2 ^ 2 * 3 / (2 * 1 * |-1|)`. Equilibria with `J = 1` and `J = 5` both have the shear
`1` and the transport `6`. With `J = 0` the balance holds for every shear, so the shear `2`
gives the transport `12`, not `6`.

## ii. Key results

No new definitions or results are introduced here.

## iii. Table of contents

- A. Equilibrium transport and equal transport
- B. The eddy energy must be positive

## iv. References

- `PhyslibExt.EarthScience.CircumpolarEddySaturation`
-/

namespace EarthScience.CircumpolarEddySaturationTest

/-! ### A. Equilibrium transport and equal transport -/

/-- The equilibrium transport at `H = 2, L = 3, N = 1, f = -1, α₂ = 1, lam = 1`, `s = 1`,
`J = 1`: the transport `6` equals `lam * N * H ^ 2 * L / (2 * α₂ * |f|)`. -/
example : (6 : ℝ) = 1 * 1 * 2 ^ 2 * 3 / (2 * 1 * |(-1 : ℝ)|) :=
  (circumpolar_eddy_saturation (H := 2) (L := 3) (N := 1) (f := -1) (α₂ := 1) (lam := 1)
    (s := 1) (J := 1) (T := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

/-- Two equilibria with the eddy energies `J = 1` and `J = 5` and the same parameters have the
same transport. -/
example (T' : ℝ) (hT' : T' = 3 * 2 * (2 * 1 / 2)) : T' = 6 :=
  (circumpolar_eddy_saturation (H := 2) (L := 3) (N := 1) (f := -1) (α₂ := 1) (lam := 1)
    (s := 1) (J := 1) (T := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    1 5 T' (by norm_num) hT' (by norm_num)

/-! ### B. The eddy energy must be positive -/

/-- With `J = 0` the balance `α₂ * (|f| / N) * s * J = lam * J` holds for the shear `s = 2`,
whose transport `3 * 2 * (2 * 2 / 2) = 12` is not the eddy-saturated value `6`. -/
example : (1 : ℝ) * (|(-1 : ℝ)| / 1) * 2 * 0 = 1 * 0 ∧
    (3 : ℝ) * 2 * (2 * 2 / 2) ≠ 1 * 1 * 2 ^ 2 * 3 / (2 * 1 * |(-1 : ℝ)|) := by
  norm_num

end EarthScience.CircumpolarEddySaturationTest
