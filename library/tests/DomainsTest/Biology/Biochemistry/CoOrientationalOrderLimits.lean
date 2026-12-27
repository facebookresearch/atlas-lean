/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.CoOrientationalOrderLimits

/-!
# Tests for the reference values of co-orientational order
-/

open Real
open scoped BigOperators
open Domains.Biology.Biochemistry.CoOrientationalOrder

-- The four pairings of two perpendicular directions give independent orientations.
example : coOrientationalOrderParameter ![0, 0, π / 2, π / 2] ![0, π / 2, 0, π / 2] = 0 := by
  let p := ![0, 0, π / 2, π / 2]
  let q := ![0, π / 2, 0, π / 2]
  have hp : orientationalOrderParameter p = 0 := by
    rw [orientationalOrderParameter_eq_sqrt]
    simp [p, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ, show 2 * (π / 2) = π by ring]
  have hq : orientationalOrderParameter q = 0 := by
    rw [orientationalOrderParameter_eq_sqrt]
    simp [q, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ, show 2 * (π / 2) = π by ring]
  have h := (coOrientationalOrderParameter_reference_limits p q).1
  have hind : ∀ f g : ℝ → ℝ, Function.Periodic f π → Function.Periodic g π →
      (𝔼 i, f (p i) * g (q i)) = (𝔼 i, f (p i)) * (𝔼 i, g (q i)) := by
    intro f g _ _
    simp [p, q, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ]
    ring
  suffices coOrientationalOrderParameter p q =
      orientationalOrderParameter p * orientationalOrderParameter q by
    simpa only [hp, zero_mul] using this
  refine (h hind ?_ ?_ ?_ ?_).2.2 <;>
    simp [hp, hq, p, q, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ,
      show 2 * (π / 2) = π by ring]

-- Noise of ±π/6 on a perfectly ordered family gives the nontrivial ratio 1/2.
example : coOrientationalOrderParameter ![0, 0] ![π / 6, -(π / 6)] = 1 / 2 := by
  have hp : orientationalOrderParameter ![0, 0] = 1 :=
    (orientationalOrderParameter_eq_one_iff _).2 ⟨0, fun i ↦ ⟨0, by fin_cases i <;> simp⟩⟩
  have hq : orientationalOrderParameter ![π / 6, -(π / 6)] = 1 / 2 := by
    rw [orientationalOrderParameter_eq_sqrt, sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, show 2 * (π / 6) = π / 3 by ring,
      cos_pi_div_three, mul_neg]
  have h := (coOrientationalOrderParameter_reference_limits ![0, 0] ![π / 6, -(π / 6)]).2.1
  specialize h (by rw [hp]; norm_num) (by
    intro f g _ _
    simp [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]
    ring)
  rw [h.2, hp, hq]
  norm_num
