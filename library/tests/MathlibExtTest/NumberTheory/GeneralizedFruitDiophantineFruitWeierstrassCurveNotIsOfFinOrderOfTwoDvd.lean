/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedFruitDiophantineFruitWeierstrassCurveNotIsOfFinOrderOfTwoDvd

/-! # Consequences for torsion orders with even integral coordinates

The prime-power conclusion gives a prime base and positive exponent, and excludes order six.
-/

open NumberField MetaMathlibExt

section

variable (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    (hT : (twoUnramifiedDegreeOnePrimes K).Nonempty) (α : 𝓞 K)
    (hα : α ^ 8 + 5 * α ^ 6 - 432 * α ^ 4 - 4320 * α ^ 2 - 10800 ≠ 0)
    (x : 𝓞 K) (y : K)
    (h : (fruitWeierstrassCurve (algebraMap (𝓞 K) K α)).toAffine.Nonsingular
      (algebraMap (𝓞 K) K x) y) (hx : 2 ∣ x)
    (hfin : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some _ _ h))

example : ∃ p n : ℕ, p.Prime ∧ 0 < n ∧
    p ^ n = addOrderOf (WeierstrassCurve.Affine.Point.some _ _ h) := by
  exact (isPrimePow_nat_iff _).mp
    (fruitWeierstrassCurve_not_isOfFinOrder_of_two_dvd K hT α hα x y h hx hfin)

example : addOrderOf (WeierstrassCurve.Affine.Point.some _ _ h) ≠ 6 := by
  intro horder
  have hp := fruitWeierstrassCurve_not_isOfFinOrder_of_two_dvd K hT α hα x y h hx hfin
  rw [horder] at hp
  exact (by decide : ¬ IsPrimePow (6 : ℕ)) hp

end
