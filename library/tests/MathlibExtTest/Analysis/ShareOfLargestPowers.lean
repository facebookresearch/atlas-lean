/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ShareOfLargestPowers

/-!
# The share of the largest weights: examples

* Equal weights: the share of a set is its size over the number of points for every power, and
  the inequality is an equality.
* One point: the share of the whole set is `1`.
* The weights `2, 1`: the share of the larger weight is `1/2` for the power `0` and `2/3` for the
  power `1`, as the strict inequality says.
* The weights `2, 1, 1`: the share of the second point, which is not a set of largest weights,
  falls from `1/3` to `1/4`.
-/

namespace MathlibExtTest.ShareOfLargestPowers

open MathlibExt Finset

/-! ### Equal weights -/

-- Under equal weights every point has the share `1/3`, whatever the power.
example (β : ℝ) (y : Fin 3) : powerLaw (fun _ ↦ (2 : ℝ)) β y = 1 / 3 := by
  simp only [powerLaw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (0 : ℝ) < 2 ^ β := Real.rpow_pos_of_pos (by norm_num) β
  field_simp
  norm_num

-- Under equal weights every set holds largest weights, and the theorem gives the inequality.
example (S : Finset (Fin 3)) (β β' : ℝ) (h : β ≤ β') :
    ∑ y ∈ S, powerLaw (fun _ ↦ (2 : ℝ)) β y ≤ ∑ y ∈ S, powerLaw (fun _ ↦ (2 : ℝ)) β' y :=
  (top_set_share_mono (fun _ ↦ by norm_num) (fun _ _ _ _ ↦ le_rfl) h).1

/-! ### One point -/

-- With one point, its share is `1`.
example (β : ℝ) : ∑ y ∈ (Finset.univ : Finset (Fin 1)), powerLaw (fun _ ↦ (5 : ℝ)) β y = 1 := by
  simp only [powerLaw, Finset.univ_unique, Finset.sum_singleton]
  exact div_self (Real.rpow_pos_of_pos (by norm_num) β).ne'

/-! ### A strict increase -/

-- The weights `2, 1`.
private def w : Fin 2 → ℝ := ![2, 1]

-- The share of the larger weight at the power `0` is `1/2`.
private theorem share_zero : ∑ y ∈ ({0} : Finset (Fin 2)), powerLaw w 0 y = 1 / 2 := by
  simp [powerLaw, w]

-- The share of the larger weight at the power `1` is `2/3`.
private theorem share_one : ∑ y ∈ ({0} : Finset (Fin 2)), powerLaw w 1 y = 2 / 3 := by
  simp [powerLaw, w, Fin.sum_univ_two]
  norm_num

-- The theorem gives the strict increase `1/2 < 2/3`.
example : (1 : ℝ) / 2 < 2 / 3 := by
  have hp : ∀ y, 0 < w y := fun y ↦ by fin_cases y <;> simp [w]
  have hS : IsTopSet w {0} := by
    intro y hy z hz
    rw [Finset.mem_singleton] at hy hz
    subst hy
    fin_cases z
    · exact absurd rfl hz
    · simp [w]
  have h := (top_set_share_mono hp hS (zero_le_one' ℝ)).2 zero_lt_one
    (Finset.singleton_nonempty 0) (fun h ↦ by simpa using congrArg (fun s ↦ (1 : Fin 2) ∈ s) h)
    ⟨0, 1, by simp [w]⟩
  rwa [share_zero, share_one] at h

/-! ### A set that does not hold largest weights -/

-- The weights `2, 1, 1`.
private def v : Fin 3 → ℝ := ![2, 1, 1]

-- The share of the second point falls from `1/3` at the power `0` to `1/4` at the power `1`.
example : ∑ y ∈ ({1} : Finset (Fin 3)), powerLaw v 1 y <
    ∑ y ∈ ({1} : Finset (Fin 3)), powerLaw v 0 y := by
  simp [powerLaw, v, Fin.sum_univ_three]
  norm_num

end MathlibExtTest.ShareOfLargestPowers
