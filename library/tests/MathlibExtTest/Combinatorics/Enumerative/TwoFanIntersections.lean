/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TwoFanIntersections
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MetaMathlibExt Real

private def offAxis (m n : ℕ) : Set (ℝ × ℝ) := {X | X.2 ≠ 0 ∧
  ∃ s < m, ∃ t < n, ∃ r u : ℝ, 0 ≤ r ∧ 0 ≤ u ∧
    X = (-1 + r * cos (π - 2 * π * s / m), r * sin (π - 2 * π * s / m)) ∧
    X = (1 + u * cos (2 * π * t / n), u * sin (2 * π * t / n))}

-- The two off-axis intersections for three rays per fan are (0, ±√3).
example : offAxis 3 3 = ({(0, √3), (0, -√3)} : Set (ℝ × ℝ)) := by
  have h1 : π - 2 * π * (1 : ℝ) / 3 = π / 3 := by ring
  have h2 : π - 2 * π * (2 : ℝ) / 3 = -(π / 3) := by ring
  have h3 : 2 * π * (1 : ℝ) / 3 = π - π / 3 := by ring
  have h4 : 2 * π * (2 : ℝ) / 3 = π - -(π / 3) := by ring
  have hpos : 0 < √(3 : ℝ) := by positivity
  have hcoeff : 0 < √(3 : ℝ) / 2 := by positivity
  have same (r u : ℝ) (hy : r * (√3 / 2) = u * (√3 / 2)) : r = u :=
    mul_right_cancel₀ hcoeff.ne' hy
  have opp (r u : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u)
      (hy : r * (√3 / 2) = -(u * (√3 / 2))) : r = 0 := by
    have hprod : (r + u) * (√3 / 2) = 0 := by rw [add_mul, hy, neg_add_cancel]
    have hr' := (mul_eq_zero.mp hprod).resolve_right hcoeff.ne'
    linarith
  ext X
  constructor
  · rintro ⟨hX, s, hs, t, ht, r, u, hr, hu, hP, hQ⟩
    have hx := congrArg Prod.fst (hP.symm.trans hQ)
    have hy := congrArg Prod.snd (hP.symm.trans hQ)
    interval_cases s <;> interval_cases t <;>
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, h3, h4,
        mul_zero, zero_div, sub_zero, sin_zero, sin_pi,
        cos_neg, sin_neg, cos_pi_sub, sin_pi_sub, cos_pi_div_three, sin_pi_div_three,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hP hQ ⊢ <;>
      try (exfalso; apply hX; first | exact congrArg Prod.snd hP | exact congrArg Prod.snd hQ)
    · have hru : r = u := same r u hy
      have hr2 : r = 2 := by linarith only [hx, hru]
      left
      rw [hP, hr2]
      congr 1 <;> ring
    · have hr0 : r = 0 := opp r u hr hu (by simpa only [mul_neg] using hy)
      exact (hX (by rw [hP, hr0]; simp)).elim
    · have hr0 : r = 0 := opp r u hr hu (by
        simpa only [mul_neg, neg_neg] using congrArg Neg.neg hy)
      exact (hX (by rw [hP, hr0]; simp)).elim
    · have hru : r = u := same r u (by simpa only [mul_neg, neg_inj] using hy)
      have hr2 : r = 2 := by linarith only [hx, hru]
      right
      rw [hP, hr2]
      congr 1 <;> ring
  · intro h
    rcases Set.mem_insert_iff.mp h with rfl | h
    · refine ⟨hpos.ne', 1, by decide, 1, by decide, 2, 2, by norm_num, by norm_num, ?_, ?_⟩
      · simp only [Nat.cast_one, Nat.cast_ofNat]
        rw [h1, cos_pi_div_three, sin_pi_div_three]
        congr 1 <;> ring
      · simp only [Nat.cast_one, Nat.cast_ofNat]
        rw [h3, cos_pi_sub, sin_pi_sub, cos_pi_div_three, sin_pi_div_three]
        congr 1 <;> ring
    · rw [Set.mem_singleton_iff] at h
      subst X
      refine ⟨(neg_lt_zero.mpr hpos).ne, 2, by decide, 2, by decide,
        2, 2, by norm_num, by norm_num, ?_, ?_⟩
      · simp only [Nat.cast_ofNat]
        rw [h2, cos_neg, sin_neg, cos_pi_div_three, sin_pi_div_three]
        congr 1 <;> ring
      · simp only [Nat.cast_ofNat]
        rw [h4, cos_pi_sub, sin_pi_sub, cos_neg, sin_neg, cos_pi_div_three, sin_pi_div_three]
        congr 1 <;> ring

-- For four rays per fan, off-axis rays stay on the two distinct vertical lines.
example : offAxis 4 4 = ∅ := by
  ext X
  constructor
  · rintro ⟨hX, s, hs, t, ht, r, u, -, -, hP, hQ⟩
    have h1 : π - 2 * π * (1 : ℝ) / 4 = π / 2 := by ring
    have h2 : π - 2 * π * (2 : ℝ) / 4 = 0 := by ring
    have h3 : π - 2 * π * (3 : ℝ) / 4 = -(π / 2) := by ring
    have h4 : 2 * π * (1 : ℝ) / 4 = π / 2 := by ring
    have h5 : 2 * π * (2 : ℝ) / 4 = π := by ring
    have h6 : 2 * π * (3 : ℝ) / 4 = π + π / 2 := by ring
    have hzP : X.1 = -1 := by
      interval_cases s <;> simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, h1, h2, h3,
        mul_zero, zero_div, sub_zero, cos_pi_div_two, cos_neg, sin_pi, sin_zero, add_zero] at hP
      · exact (hX (congrArg Prod.snd hP)).elim
      · exact congrArg Prod.fst hP
      · exact (hX (congrArg Prod.snd hP)).elim
      · exact congrArg Prod.fst hP
    have hzQ : X.1 = 1 := by
      interval_cases t <;> simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, h4, h5, h6,
        mul_zero, zero_div, sin_zero, sin_pi, cos_pi_div_two, cos_add, cos_pi, zero_mul, add_zero,
        sub_zero] at hQ
      · exact (hX (congrArg Prod.snd hQ)).elim
      · exact congrArg Prod.fst hQ
      · exact (hX (congrArg Prod.snd hQ)).elim
      · exact congrArg Prod.fst hQ
    exact (by linarith only [hzP, hzQ] : False).elim
  · simp

-- A client can specialize the public count without any auxiliary fan definitions.
example :
    let rayP : ℕ → Set (ℝ × ℝ) := fun s => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (-1 + r * cos (π - 2 * π * s / 3), r * sin (π - 2 * π * s / 3))}
    let rayQ : ℕ → Set (ℝ × ℝ) := fun t => {X | ∃ r : ℝ, 0 ≤ r ∧
      X = (1 + r * cos (2 * π * t / 3), r * sin (2 * π * t / 3))}
    (({(-1, 0), (1, 0)} : Set (ℝ × ℝ)) ∪
      {X | X.2 ≠ 0 ∧ ∃ s < 3, ∃ t < 3, X ∈ rayP s ∧ X ∈ rayQ t}).ncard = 4 := by
  dsimp only
  have h := two_fan_ray_intersection_count 3 3 (by decide) (by decide)
  dsimp only at h
  have hi : Finset.Icc 1 (((3 : ℕ) - 1) / 2) = {1} := by decide
  rw [ite_eq_left (show Odd (3 : ℕ) by decide), hi, Finset.sum_singleton] at h
  have hc : ⌈(((3 : ℕ) : ℚ) * ((1 : ℕ) : ℚ)) / (3 : ℕ) - 1 / 2⌉ = 1 := by
    rw [Int.ceil_eq_iff]
    norm_num
  rw [hc] at h
  exact_mod_cast h
