/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShortWeierstrassTorsionIntegral
import Mathlib.Tactic.NormNum

open WeierstrassCurve WeierstrassCurve.Affine

-- On y² = x³ + 4x − 1, (1/4, 1/8) cannot be torsion.
private abbrev E : WeierstrassCurve ℚ := ⟨0, 0, 0, 4, -1⟩

example : ¬ IsOfFinAddOrder (Point.some (W' := E.toAffine) (1 / 4) (1 / 8)
    (by norm_num [E, nonsingular_iff, equation_iff])) := by
  intro ht
  let : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by norm_num [E, Δ, b₂, b₄, b₆, b₈])⟩
  have hns : E.toAffine.Nonsingular (1 / 4) (1 / 8) := by
    norm_num [E, nonsingular_iff, equation_iff]
  let P := Point.some _ _ hns
  have hne : addOrderOf P ≠ 1 := fun hh ↦ Point.some_ne_zero hns
    (by simpa [hh] using addOrderOf_nsmul_eq_zero P)
  have hpos := ht.addOrderOf_pos
  change 0 < addOrderOf P at hpos
  obtain ⟨a, _, ha, _⟩ := MetaMathlibExt.short_weierstrass_torsion_integral E 4 (-1)
    rfl rfl rfl (by norm_num [E]) (by norm_num [E]) _ _ hns (by change 2 ≤ addOrderOf P; omega)
  have : 0 < a := by exact_mod_cast (ha ▸ (by norm_num : 0 < (1 / 4 : ℚ)))
  have : a < 1 := by exact_mod_cast (ha ▸ (by norm_num : (1 / 4 : ℚ) < 1))
  omega
