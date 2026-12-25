/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The star with countably many rays

A point of the star with rays indexed by `B` is a family `x : B → ℝ` of non-negative numbers with at
most one non-zero coordinate, together with its height `h`, the value of that coordinate
(`ValueDistribution.IsStarPoint x h`). The signed pairing `ValueDistribution.starPairing` of two
points equals the product of the heights if the points lie on the same ray and minus this product
otherwise; it is the substitute for an inner product, and
`h ^ 2 + k ^ 2 - 2 * starPairing x h y k` is the squared distance of the star, a metric tree.

## Main results

* `ValueDistribution.IsStarPoint.starPairing_add_sub_le`: the four-point inequality of the star.
-/

@[expose] public section

namespace ValueDistribution

variable {B : Type*}

/-- `x : B → ℝ` is a point of height `h ≥ 0` of the star with rays indexed by `B`: either `h = 0`
and all coordinates vanish, or the coordinate at one index is `h` and all others vanish. -/
def IsStarPoint (x : B → ℝ) (h : ℝ) : Prop :=
  0 ≤ h ∧ ((h = 0 ∧ ∀ b, x b = 0) ∨ ∃ b, x b = h ∧ ∀ c, c ≠ b → x c = 0)

/-- The signed pairing of the points `x` of height `h` and `y` of height `k` of the star. -/
noncomputable def starPairing (x : B → ℝ) (h : ℝ) (y : B → ℝ) (k : ℝ) : ℝ :=
  2 * ∑' b, x b * y b - h * k

/-- The squared distance of the points `x` of height `h` and `y` of height `k` of the star. -/
noncomputable def starDistSq (x : B → ℝ) (h : ℝ) (y : B → ℝ) (k : ℝ) : ℝ :=
  h ^ 2 + k ^ 2 - 2 * starPairing x h y k

variable {x y x₁ x₂ y₁ y₂ : B → ℝ} {h k h₁ h₂ k₁ k₂ : ℝ}

theorem starPairing_comm (x : B → ℝ) (h : ℝ) (y : B → ℝ) (k : ℝ) :
    starPairing x h y k = starPairing y k x h := by
  simp only [starPairing, mul_comm]

theorem starDistSq_comm (x : B → ℝ) (h : ℝ) (y : B → ℝ) (k : ℝ) :
    starDistSq x h y k = starDistSq y k x h := by
  simp only [starDistSq, starPairing_comm x h y k]
  ring

theorem starPairing_eq_of_forall_ne {b : B} (hb : x b = h) (hc : ∀ c, c ≠ b → x c = 0) :
    starPairing x h y k = h * (2 * y b - k) := by
  have : ∑' c, x c * y c = x b * y b :=
    tsum_eq_single b fun c hcb ↦ by rw [hc c hcb, zero_mul]
  rw [starPairing, this, hb]
  ring

theorem starPairing_eq_zero_of_forall (hx : ∀ b, x b = 0) (hh : h = 0) :
    starPairing x h y k = 0 := by
  simp [starPairing, hx, hh]

theorem starDistSq_eq_of_forall_ne {b : B} (hb : x b = h) (hc : ∀ c, c ≠ b → x c = 0)
    (hy : (k - 2 * y b) ^ 2 = k ^ 2) :
    starDistSq x h y k = ((k - 2 * y b) - (h - 2 * x b)) ^ 2 := by
  rw [starDistSq, starPairing_eq_of_forall_ne hb hc, hb]
  linear_combination -hy

theorem starDistSq_eq_of_forall (hx : ∀ b, x b = 0) (hh : h = 0) :
    starDistSq x h y k = (k - h) ^ 2 := by
  rw [starDistSq, starPairing_eq_zero_of_forall hx hh, hh]
  ring

theorem IsStarPoint.nonneg (hx : IsStarPoint x h) : 0 ≤ h := hx.1

-- A point of height `h` is a point of the ray `b` (`x b = h`), of another ray (`x b = 0`), or the
-- centre; in each case `(h - 2 * x b) ^ 2 = h ^ 2`.
theorem IsStarPoint.eq_or_eq_zero (hx : IsStarPoint x h) (b : B) : x b = h ∨ x b = 0 := by
  obtain ⟨-, ⟨-, h0⟩ | ⟨c, hc, hc'⟩⟩ := hx
  · exact .inr (h0 b)
  · rcases eq_or_ne b c with rfl | hbc
    · exact .inl hc
    · exact .inr (hc' b hbc)

theorem IsStarPoint.sub_two_mul_sq (hx : IsStarPoint x h) (b : B) :
    (h - 2 * x b) ^ 2 = h ^ 2 := by
  rcases hx.eq_or_eq_zero b with hb | hb <;> rw [hb] <;> ring

theorem IsStarPoint.coord_nonneg (hx : IsStarPoint x h) (b : B) : 0 ≤ x b := by
  rcases hx.eq_or_eq_zero b with hb | hb <;> rw [hb]
  exact hx.1

theorem IsStarPoint.coord_le (hx : IsStarPoint x h) (b : B) : x b ≤ h := by
  rcases hx.eq_or_eq_zero b with hb | hb <;> rw [hb]
  exact hx.1

theorem IsStarPoint.abs_starPairing_le (hx : IsStarPoint x h) (hy : IsStarPoint y k) :
    |starPairing x h y k| ≤ h * k := by
  have hh := hx.nonneg
  have hk := hy.nonneg
  obtain ⟨-, ⟨h0, hx0⟩ | ⟨b, hb, hb'⟩⟩ := hx
  · rw [starPairing_eq_zero_of_forall hx0 h0, h0]
    simp
  · rw [starPairing_eq_of_forall_ne hb hb', abs_mul, abs_of_nonneg hh]
    refine mul_le_mul_of_nonneg_left ?_ hh
    rcases hy.eq_or_eq_zero b with hy | hy <;> rw [hy, abs_le] <;> constructor <;> linarith

theorem IsStarPoint.sub_sq_le_starDistSq (hx : IsStarPoint x h) (hy : IsStarPoint y k) :
    (h - k) ^ 2 ≤ starDistSq x h y k := by
  have := (abs_le.1 (hx.abs_starPairing_le hy)).2
  rw [starDistSq]
  nlinarith

theorem IsStarPoint.starDistSq_nonneg (hx : IsStarPoint x h) (hy : IsStarPoint y k) :
    0 ≤ starDistSq x h y k :=
  (sq_nonneg _).trans (hx.sub_sq_le_starDistSq hy)

-- Two points of the star lie on a common ray, or the squared distance is the square of the sum of
-- the heights.
theorem IsStarPoint.exists_or_starDistSq_eq (hx : IsStarPoint x h) (hy : IsStarPoint y k) :
    (∃ b, x b = h ∧ y b = k ∧ (∀ c, c ≠ b → x c = 0) ∧ ∀ c, c ≠ b → y c = 0) ∨
      starDistSq x h y k = (h + k) ^ 2 := by
  obtain ⟨-, ⟨h0, hx0⟩ | ⟨b, hb, hb'⟩⟩ := id hx
  · right
    rw [starDistSq_eq_of_forall hx0 h0, h0]
    ring
  · rcases eq_or_ne (y b) 0 with hyb | hyb
    · right
      rw [starDistSq, starPairing_eq_of_forall_ne hb hb', hyb]
      ring
    · left
      obtain ⟨-, ⟨k0, hy0⟩ | ⟨c, hc, hc'⟩⟩ := id hy
      · exact absurd (hy0 b) hyb
      · have : b = c := by
          by_contra hbc
          exact hyb (hc' b hbc)
        subst this
        exact ⟨b, hb, hc, hb', hc'⟩

-- The signed heights along a ray are `1`-Lipschitz for the distance of the star.
theorem IsStarPoint.sub_two_mul_sub_sq_le (hx : IsStarPoint x h) (hy : IsStarPoint y k) (b : B) :
    ((h - 2 * x b) - (k - 2 * y b)) ^ 2 ≤ starDistSq x h y k := by
  rcases hx.exists_or_starDistSq_eq hy with ⟨c, hc₁, hc₂, hc₁', hc₂'⟩ | hxy
  · refine le_trans (le_of_eq ?_) (hx.sub_sq_le_starDistSq hy)
    rcases eq_or_ne b c with rfl | hbc
    · rw [hc₁, hc₂]
      ring
    · rw [hc₁' b hbc, hc₂' b hbc]
      ring
  · rw [hxy]
    have := hx.nonneg
    have := hy.nonneg
    rcases hx.eq_or_eq_zero b with h1 | h1 <;> rcases hy.eq_or_eq_zero b with h2 | h2 <;>
      rw [h1, h2] <;> nlinarith

-- The pairing with a fixed point of height `h` is `h`-Lipschitz for the distance of the star.
theorem IsStarPoint.starPairing_sub_sq_le (hx : IsStarPoint x h) (hy₁ : IsStarPoint y₁ k₁)
    (hy₂ : IsStarPoint y₂ k₂) :
    (starPairing x h y₁ k₁ - starPairing x h y₂ k₂) ^ 2 ≤ h ^ 2 * starDistSq y₁ k₁ y₂ k₂ := by
  obtain ⟨-, ⟨h0, hx0⟩ | ⟨b, hb, hb'⟩⟩ := id hx
  · rw [starPairing_eq_zero_of_forall hx0 h0, starPairing_eq_zero_of_forall hx0 h0, h0]
    simp
  · rw [starPairing_eq_of_forall_ne hb hb', starPairing_eq_of_forall_ne hb hb']
    have h1 := hy₁.sub_two_mul_sub_sq_le hy₂ b
    calc _ = h ^ 2 * ((k₁ - 2 * y₁ b) - (k₂ - 2 * y₂ b)) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- **Four-point inequality of the star**: the mixed second difference of the signed pairing at the
points `x₁, x₂` and `y₁, y₂` is at most the mean of the squared distances of `x₁, x₂` and of
`y₁, y₂`. -/
theorem IsStarPoint.starPairing_add_sub_le (hx₁ : IsStarPoint x₁ h₁) (hx₂ : IsStarPoint x₂ h₂)
    (hy₁ : IsStarPoint y₁ k₁) (hy₂ : IsStarPoint y₂ k₂) :
    starPairing x₁ h₁ y₁ k₁ + starPairing x₂ h₂ y₂ k₂ - starPairing x₁ h₁ y₂ k₂ -
      starPairing x₂ h₂ y₁ k₁ ≤ (starDistSq x₁ h₁ x₂ h₂ + starDistSq y₁ k₁ y₂ k₂) / 2 := by
  have e11 := abs_le.1 (hx₁.abs_starPairing_le hy₁)
  have e22 := abs_le.1 (hx₂.abs_starPairing_le hy₂)
  have e12 := abs_le.1 (hx₁.abs_starPairing_le hy₂)
  have e21 := abs_le.1 (hx₂.abs_starPairing_le hy₁)
  rcases hx₁.exists_or_starDistSq_eq hx₂ with ⟨b, hb₁, hb₂, hb₁', hb₂'⟩ | hx
  · have hD : (h₁ - h₂) ^ 2 ≤ starDistSq x₁ h₁ x₂ h₂ := hx₁.sub_sq_le_starDistSq hx₂
    rw [starPairing_eq_of_forall_ne hb₁ hb₁', starPairing_eq_of_forall_ne hb₂ hb₂',
      starPairing_eq_of_forall_ne hb₁ hb₁', starPairing_eq_of_forall_ne hb₂ hb₂']
    -- the squared distance dominates the squared difference of the signed heights along the ray `b`
    have key : ((2 * y₁ b - k₁) - (2 * y₂ b - k₂)) ^ 2 ≤ starDistSq y₁ k₁ y₂ k₂ :=
      (le_of_eq (by ring)).trans (hy₁.sub_two_mul_sub_sq_le hy₂ b)
    nlinarith [sq_nonneg ((h₁ - h₂) - ((2 * y₁ b - k₁) - (2 * y₂ b - k₂)))]
  · rcases hy₁.exists_or_starDistSq_eq hy₂ with ⟨b, hb₁, hb₂, hb₁', hb₂'⟩ | hy
    · have hD : (k₁ - k₂) ^ 2 ≤ starDistSq y₁ k₁ y₂ k₂ := hy₁.sub_sq_le_starDistSq hy₂
      rw [starPairing_comm x₁, starPairing_comm x₂, starPairing_comm x₁, starPairing_comm x₂,
        starPairing_eq_of_forall_ne hb₁ hb₁', starPairing_eq_of_forall_ne hb₂ hb₂',
        starPairing_eq_of_forall_ne hb₂ hb₂', starPairing_eq_of_forall_ne hb₁ hb₁', hx]
      have := hx₁.nonneg
      have := hx₂.nonneg
      have key : ((2 * x₁ b - h₁) - (2 * x₂ b - h₂)) ^ 2 ≤ (h₁ + h₂) ^ 2 := by
        rcases hx₁.eq_or_eq_zero b with h1 | h1 <;> rcases hx₂.eq_or_eq_zero b with h2 | h2 <;>
          rw [h1, h2] <;> nlinarith
      nlinarith [sq_nonneg ((k₁ - k₂) - ((2 * x₁ b - h₁) - (2 * x₂ b - h₂)))]
    · rw [hx, hy]
      nlinarith [sq_nonneg ((h₁ + h₂) - (k₁ + k₂))]

end ValueDistribution
