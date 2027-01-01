/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.ParabolicAffineArc
import Mathlib.Tactic.NormNum

/-!
# Tests for the equi-affine arc length of a parabolic arc

The parabolic arc from $c_0 = (0, 1/2)$ to $c_2 = (1/2, 0)$ whose end tangents meet at
$c_1 = (0, 0)$ has support triangle of area $1/8$, so its equi-affine arc length is
$2 (1/8)^{1/3} = 1$. Splitting it at $u = 1/2$ gives two parabolic arcs whose support triangles
have area $1/64$; their equi-affine arc lengths add up to $1$.
-/

namespace DomainsTest.Biology.ParabolicAffineArc

open MathlibExt.Interpolation.Bezier WantedExt.Biology.OneThirdPowerLawWanted
open Domains.Biology.Neuroscience.ParabolicAffineArc

/-- The control points `(0, 1/2)`, `(0, 0)` and `(1/2, 0)`. -/
private noncomputable def cEx : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 1 / 2]
  | 1 => !₂[0, 0]
  | _ => !₂[1 / 2, 0]

private theorem planarDet_triangle : planarDet (cEx 1 - cEx 0) (cEx 2 - cEx 0) = 1 / 4 := by
  rw [show planarDet (cEx 1 - cEx 0) (cEx 2 - cEx 0) =
      (cEx 1 - cEx 0) 0 * (cEx 2 - cEx 0) 1 - (cEx 1 - cEx 0) 1 * (cEx 2 - cEx 0) 0 from
      Matrix.det_fin_two_of _ _ _ _]
  simp [cEx]
  norm_num

private theorem eighth_rpow_third : ((1 : ℝ) / 8) ^ (1 / 3 : ℝ) = 1 / 2 := by
  rw [show (1 : ℝ) / 8 = (1 / 2) ^ (3 : ℕ) by norm_num,
    show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

/-- The parabolic arc with support triangle `(0, 1/2), (0, 0), (1/2, 0)` has equi-affine arc
length `1`. -/
theorem equiAffineLength_example : equiAffineLength (curve 2 cEx) 0 1 1 = 1 := by
  rw [equiAffineLength_curve_two, planarDet_triangle,
    show |(1 : ℝ) / 4| / 2 = 1 / 8 by norm_num, eighth_rpow_third]
  norm_num

/-- Splitting the arc at `u = 1/2`: the first support triangle has area `1/64`, and the
equi-affine arc lengths of the two parts add up to `1`. -/
theorem split_example :
    |planarDet ((1 - 1 / 2 : ℝ) • cEx 0 + (1 / 2 : ℝ) • cEx 1 - cEx 0)
        (curve 2 cEx (1 / 2) - cEx 0)| / 2 = 1 / 64 ∧
      equiAffineLength (curve 2 fun j => deCasteljau (1 / 2) cEx j) 0 1 1 +
        equiAffineLength (curve 2 fun j => deCasteljau (1 / 2) (fun i => cEx (i + j)) (2 - j))
          0 1 1 = 1 := by
  obtain ⟨-, -, harea, -, -, hlen⟩ :=
    curve_two_split cEx ((1 - 1 / 2 : ℝ) • cEx 0 + (1 / 2 : ℝ) • cEx 1)
      ((1 - 1 / 2 : ℝ) • cEx 1 + (1 / 2 : ℝ) • cEx 2) (curve 2 cEx (1 / 2)) (1 / 2)
      (by norm_num) (by norm_num) rfl rfl rfl
  refine ⟨?_, ?_⟩
  · rw [harea, planarDet_triangle]
    norm_num
  · rw [hlen, equiAffineLength_example]

end DomainsTest.Biology.ParabolicAffineArc
