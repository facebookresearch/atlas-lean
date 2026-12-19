/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import PhyslibExt.EarthScience.RoothThreeBoxModel

/-!
# Rooth three-box model checks

Concrete consumers of `EarthScience.rooth_three_box_salinity_equations`: a northern-sinking
instance with `q = 2` and a southern-sinking instance with `q = -2`, both with unit volumes,
unit equation-of-state coefficients and hydraulic constant, reference salinity `S0 = 1`,
balanced freshwater fluxes `F1 = F3 = 1`, `F2 = -2` and linear salinities with nonzero rates.

## i. Overview

These are elaboration and non-vacuity checks, not new results. With `T1 - T3 = 1` and
`S3 - S1 = 1` the transport is `q = 2 > 0` (northern sinking, donors `S3, S1, S2`); with
`T1 - T3 = -1` and `S3 - S1 = -1` it is `q = -2 < 0` (southern sinking, donors
`S2, S3, S1`). At `t = 0` the northern salinities are `S1 = 0`, `S2 = 2`, `S3 = 1` with rates
`1, -2, 1`, and the southern salinities are `S1 = 1`, `S2 = 2`, `S3 = 0` with rates `1, -2, 1`,
so `S1 ≠ S2` and `S3 ≠ S2` in both regimes and `F1 + F3 ≠ 0`; the equatorial equation uses the
`F2 = -(F1 + F3)` rewrite with nonzero advective and freshwater terms. The volume-weighted
total salt has derivative `0` because the nonzero box rates cancel.

## ii. Key results

No new definitions or results are introduced here.

## iii. Table of contents

- A. Northern-sinking instance
- B. Southern-sinking instance

## iv. References

- `PhyslibExt.EarthScience.RoothThreeBoxModel`
-/

namespace PhyslibExtTest.EarthScience.RoothThreeBoxModel

/-- Transport law at the northern-sinking instance (`q = 2`): `2 = 1 * (1 + 1)`. -/
private theorem north_hq : (2:ℝ) = 1 * (1 * ((1:ℝ) - 0) + 1 * ((1 + 0) - 0)) := by
  norm_num

/-- Balanced freshwater fluxes at the northern-sinking instance. -/
private theorem north_hF2 : (-2:ℝ) = -(1 + 1) := by
  norm_num

/-- Southern-polar budget at the northern-sinking instance (donor `S3 = 1`, rate `1`). -/
private theorem north_h1 :
    HasDerivAt (fun s : ℝ => s)
      (((|(2:ℝ)| * ((if (0:ℝ) ≤ 2 then (1 + 0) else (2 - 2 * 0)) - 0) - 1 * 1) / 1)) (0:ℝ) := by
  have e : (((|(2:ℝ)| * ((if (0:ℝ) ≤ 2 then (1 + 0) else (2 - 2 * 0)) - 0) - 1 * 1) / 1)) = 1 := by
    rw [ite_eq_left (show (0:ℝ) ≤ 2 by norm_num)]
    norm_num
  rw [e]
  exact hasDerivAt_id' (0:ℝ)

/-- Equatorial budget at the northern-sinking instance (donor `S1 = 0`, rate `-2`). -/
private theorem north_h2 :
    HasDerivAt (fun s : ℝ => 2 - 2 * s)
      (((|(2:ℝ)| * ((if (0:ℝ) ≤ 2 then (0:ℝ) else (1 + 0)) - (2 - 2 * 0)) - 1 * -2) / 1)) (0:ℝ) := by
  have e : (((|(2:ℝ)| * ((if (0:ℝ) ≤ 2 then (0:ℝ) else (1 + 0)) - (2 - 2 * 0)) - 1 * -2) / 1)) = -2 := by
    rw [ite_eq_left (show (0:ℝ) ≤ 2 by norm_num)]
    norm_num
  rw [e]
  have h : HasDerivAt (fun s : ℝ => 2 - 2 * s) (-(2 * 1)) (0:ℝ) :=
    ((hasDerivAt_id' (0:ℝ)).const_mul 2).const_sub 2
  simpa using h

/-- Northern-polar budget at the northern-sinking instance (donor `S2 = 2`, rate `1`). -/
private theorem north_h3 :
    HasDerivAt (fun s : ℝ => 1 + s)
      (((|(2:ℝ)| * ((if (0:ℝ) ≤ 2 then (2 - 2 * (0:ℝ)) else 0) - (1 + 0)) - 1 * 1) / 1)) (0:ℝ) := by
  have e : (((|(2:ℝ)| * ((if (0:ℝ) ≤ 2 then (2 - 2 * (0:ℝ)) else 0) - (1 + 0)) - 1 * 1) / 1)) = 1 := by
    rw [ite_eq_left (show (0:ℝ) ≤ 2 by norm_num)]
    norm_num
  rw [e]
  simpa using (hasDerivAt_id' (0:ℝ)).const_add 1

/-- Transport law at the southern-sinking instance (`q = -2`): `-2 = 1 * (-1 + -1)`. -/
private theorem south_hq : (-2:ℝ) = 1 * (1 * ((0:ℝ) - 1) + 1 * (0 - (1 + 0))) := by
  norm_num

/-- Balanced freshwater fluxes at the southern-sinking instance. -/
private theorem south_hF2 : (-2:ℝ) = -(1 + 1) := by
  norm_num

/-- Southern-polar budget at the southern-sinking instance (donor `S2 = 2`, rate `1`). -/
private theorem south_h1 :
    HasDerivAt (fun s : ℝ => 1 + s)
      (((|(-2:ℝ)| * ((if (0:ℝ) ≤ -2 then 0 else (2 - 2 * 0)) - (1 + 0)) - 1 * 1) / 1)) (0:ℝ) := by
  have e : (((|(-2:ℝ)| * ((if (0:ℝ) ≤ -2 then 0 else (2 - 2 * 0)) - (1 + 0)) - 1 * 1) / 1)) = 1 := by
    rw [ite_eq_right (show ¬ (0:ℝ) ≤ -2 by norm_num)]
    norm_num
  rw [e]
  simpa using (hasDerivAt_id' (0:ℝ)).const_add 1

/-- Equatorial budget at the southern-sinking instance (donor `S3 = 0`, rate `-2`). -/
private theorem south_h2 :
    HasDerivAt (fun s : ℝ => 2 - 2 * s)
      (((|(-2:ℝ)| * ((if (0:ℝ) ≤ -2 then (1 + (0:ℝ)) else 0) - (2 - 2 * 0)) - 1 * -2) / 1)) (0:ℝ) := by
  have e : (((|(-2:ℝ)| * ((if (0:ℝ) ≤ -2 then (1 + (0:ℝ)) else 0) - (2 - 2 * 0)) - 1 * -2) / 1)) = -2 := by
    rw [ite_eq_right (show ¬ (0:ℝ) ≤ -2 by norm_num)]
    norm_num
  rw [e]
  have h : HasDerivAt (fun s : ℝ => 2 - 2 * s) (-(2 * 1)) (0:ℝ) :=
    ((hasDerivAt_id' (0:ℝ)).const_mul 2).const_sub 2
  simpa using h

/-- Northern-polar budget at the southern-sinking instance (donor `S1 = 1`, rate `1`). -/
private theorem south_h3 :
    HasDerivAt (fun s : ℝ => s)
      (((|(-2:ℝ)| * ((if (0:ℝ) ≤ -2 then (2 - 2 * (0:ℝ)) else (1 + 0)) - 0) - 1 * 1) / 1)) (0:ℝ) := by
  have e : (((|(-2:ℝ)| * ((if (0:ℝ) ≤ -2 then (2 - 2 * (0:ℝ)) else (1 + 0)) - 0) - 1 * 1) / 1)) = 1 := by
    rw [ite_eq_right (show ¬ (0:ℝ) ≤ -2 by norm_num)]
    norm_num
  rw [e]
  exact hasDerivAt_id' (0:ℝ)

/-- Northern sinking (`q = 2`): thermal-plus-haline split of the transport. -/
example : (2:ℝ) = 1 * 1 * ((1:ℝ) - 0) + 1 * 1 * ((1 + 0) - 0) :=
  (EarthScience.rooth_three_box_salinity_equations
    1 1 1 1 0 1 1 1 1 1 (-2) 1 2 0
    (fun s : ℝ => s) (fun s : ℝ => 2 - 2 * s) (fun s : ℝ => 1 + s)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) north_hF2 north_hq north_h1 north_h2 north_h3).1

/-- Northern sinking (`q = 2`): the three regime equations give the nonzero rates `1, -2, 1`,
matching the linear salinities. -/
example : HasDerivAt (fun s : ℝ => s) (1:ℝ) (0:ℝ) ∧
    HasDerivAt (fun s : ℝ => 2 - 2 * s) (-2:ℝ) (0:ℝ) ∧ HasDerivAt (fun s : ℝ => 1 + s) (1:ℝ) (0:ℝ) := by
  obtain ⟨e1, e2, e3⟩ := (EarthScience.rooth_three_box_salinity_equations
    1 1 1 1 0 1 1 1 1 1 (-2) 1 2 0
    (fun s : ℝ => s) (fun s : ℝ => 2 - 2 * s) (fun s : ℝ => 1 + s)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) north_hF2 north_hq north_h1 north_h2 north_h3).2.1
    (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨e1.congr_deriv ?_, e2.congr_deriv ?_, e3.congr_deriv ?_⟩ <;> norm_num

/-- Northern sinking (`q = 2`): volume-weighted total salt has derivative `0` because the
nonzero rates `1, -2, 1` cancel. -/
example : HasDerivAt
    (fun s => (1:ℝ) * (fun s : ℝ => s) s + 1 * (fun s : ℝ => 2 - 2 * s) s +
      1 * (fun s : ℝ => 1 + s) s) (0:ℝ) (0:ℝ) :=
  (EarthScience.rooth_three_box_salinity_equations
    1 1 1 1 0 1 1 1 1 1 (-2) 1 2 0
    (fun s : ℝ => s) (fun s : ℝ => 2 - 2 * s) (fun s : ℝ => 1 + s)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) north_hF2 north_hq north_h1 north_h2 north_h3).2.2.2

/-- Southern sinking (`q = -2`): `|q| = -q` and the thermal-plus-haline split. -/
example : |(-2:ℝ)| = -(-2) ∧ (-2:ℝ) = 1 * 1 * ((0:ℝ) - 1) + 1 * 1 * (0 - (1 + 0)) := by
  have happ := EarthScience.rooth_three_box_salinity_equations
    1 1 1 0 1 1 1 1 1 1 (-2) 1 (-2) 0
    (fun s : ℝ => 1 + s) (fun s : ℝ => 2 - 2 * s) (fun s : ℝ => s)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) south_hF2 south_hq south_h1 south_h2 south_h3
  refine ⟨((happ.2.2.1) (show (-2:ℝ) < 0 by norm_num)).1, happ.1⟩

/-- Southern sinking (`q = -2`): the three regime equations give the nonzero rates `1, -2, 1`,
matching the linear salinities. -/
example : HasDerivAt (fun s : ℝ => 1 + s) (1:ℝ) (0:ℝ) ∧
    HasDerivAt (fun s : ℝ => 2 - 2 * s) (-2:ℝ) (0:ℝ) ∧ HasDerivAt (fun s : ℝ => s) (1:ℝ) (0:ℝ) := by
  obtain ⟨-, e1, e2, e3⟩ := (EarthScience.rooth_three_box_salinity_equations
    1 1 1 0 1 1 1 1 1 1 (-2) 1 (-2) 0
    (fun s : ℝ => 1 + s) (fun s : ℝ => 2 - 2 * s) (fun s : ℝ => s)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) south_hF2 south_hq south_h1 south_h2 south_h3).2.2.1
    (show (-2:ℝ) < 0 by norm_num)
  refine ⟨e1.congr_deriv ?_, e2.congr_deriv ?_, e3.congr_deriv ?_⟩ <;> norm_num

/-- Southern sinking (`q = -2`): volume-weighted total salt has derivative `0` because the
nonzero rates `1, -2, 1` cancel. -/
example : HasDerivAt
    (fun s => (1:ℝ) * (fun s : ℝ => 1 + s) s + 1 * (fun s : ℝ => 2 - 2 * s) s +
      1 * (fun s : ℝ => s) s) (0:ℝ) (0:ℝ) :=
  (EarthScience.rooth_three_box_salinity_equations
    1 1 1 0 1 1 1 1 1 1 (-2) 1 (-2) 0
    (fun s : ℝ => 1 + s) (fun s : ℝ => 2 - 2 * s) (fun s : ℝ => s)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) south_hF2 south_hq south_h1 south_h2 south_h3).2.2.2

end PhyslibExtTest.EarthScience.RoothThreeBoxModel
