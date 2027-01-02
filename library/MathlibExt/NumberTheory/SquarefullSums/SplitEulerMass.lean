/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.QuadraticIdealCounts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocal mass from disjoint boxes

Use boxes of width r · 2^j and height 2^j, where r is the ceiling
of the square root of the prime radicand. Taking the width as a
multiple of the height keeps the counts exact.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open NumberField Finset Filter Real

namespace Imaginary

private def box (r j : ℕ) : Finset (ℕ × ℕ) :=
  Ioc (r * 2 ^ j) (r * 2 ^ (j + 1)) ×ˢ range (2 ^ j)

private theorem box_card (r j : ℕ) : #(box r j) = r * (2 ^ j) ^ 2 := by
  rw [box, card_product, Nat.card_Ioc, card_range, pow_succ, ← mul_assoc]
  rw [show r * 2 ^ j * 2 - r * 2 ^ j = r * 2 ^ j by omega]
  ring

private theorem box_disjoint (r J : ℕ) :
    (range J : Set ℕ).PairwiseDisjoint (box r) := by
  have ha {i j : ℕ} (h : i < j) : Disjoint (box r i) (box r j) := by
    apply disjoint_left.mpr
    intro a hi hj
    have hu := (mem_Ioc.mp (mem_product.mp hi).1).2
    have hl := (mem_Ioc.mp (mem_product.mp hj).1).1
    exact (not_lt_of_ge (hu.trans (Nat.mul_le_mul_left r
      (Nat.pow_le_pow_right (by decide : 0 < 2) h)))) hl
  intro i _ j _ hij
  exact (lt_or_gt_of_ne hij).elim (fun h => ha h) (fun h => (ha h).symm)

variable {p r j : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

omit [Fact p.Prime] in
private theorem point_bound (hr : p ≤ r ^ 2) {a : ℕ × ℕ} (ha : a ∈ box r j) :
    0 < Ideal.absNorm (E.point a) ∧ Ideal.absNorm (E.point a) ≤ 5 * r ^ 2 * (2 ^ j) ^ 2 := by
  obtain ⟨hx, hy⟩ := mem_product.mp ha
  obtain ⟨hx', hx⟩ := mem_Ioc.mp hx
  have hy' := (mem_range.mp hy).le
  have hpos := Nat.zero_lt_of_lt hx'
  rw [E.norm_point]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (r * 2 ^ (j + 1)) ^ 2 + r ^ 2 * (2 ^ j) ^ 2 := by gcongr
    _ = _ := by ring

omit [Fact p.Prime] in
private theorem one_box (hr : p ≤ r ^ 2) (hr' : 0 < r) (j : ℕ) :
    1 ≤ 5 * (r : ℝ) * ∑ a ∈ box r j, (Ideal.absNorm (E.point a) : ℝ)⁻¹ := by
  have hb (a) (ha : a ∈ box r j) :
      (1 : ℝ) ≤ (5 * (r : ℝ) * (r * (2 ^ j : ℝ) ^ 2)) * (Ideal.absNorm (E.point a) : ℝ)⁻¹ := by
    obtain ⟨hn, hl⟩ := E.point_bound hr ha
    rw [← div_eq_mul_inv, one_le_div (by exact_mod_cast hn)]
    convert (show (Ideal.absNorm (E.point a) : ℝ) ≤ 5 * (r : ℝ) ^ 2 * (2 ^ j : ℝ) ^ 2
      by exact_mod_cast hl) using 1
    ring
  have h := sum_le_sum hb
  rw [sum_const, nsmul_eq_mul, box_card, mul_one, ← mul_sum] at h
  push_cast at h
  apply le_of_mul_le_mul_left _ (show 0 < (r : ℝ) * (2 ^ j : ℝ) ^ 2 by positivity)
  convert h using 1 <;> ring

include E in
private theorem mass_boxes (hr : p ≤ r ^ 2) (hr' : 0 < r) {J : ℕ} (hJ : 5 * r ^ 2 ≤ 2 ^ J) :
    (J : ℝ) ≤ 5 * r * (16 * correction ^ 2 * splitMass p (2 ^ (3 * J)) ^ 4) := by
  classical
  let s := (range J).biUnion (box r)
  have hs (I) (hi : I ∈ s.image E.point) : I ≠ 0 ∧ Ideal.absNorm I ≤ 2 ^ (3 * J) := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    obtain ⟨j, hj, h⟩ := mem_biUnion.mp ha
    obtain ⟨hn, hle⟩ := E.point_bound hr h
    refine ⟨fun he => hn.ne' (by rw [he, map_zero]), hle.trans ?_⟩
    have hj' := (mem_range.mp hj).le
    calc
      _ ≤ 2 ^ J * (2 ^ J) ^ 2 := by gcongr
      _ = _ := by ring
  have hu := E.sum_reciprocal_le _ _ hs
  rw [sum_image E.point_injective.injOn] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  dsimp only [s]
  rw [sum_biUnion (box_disjoint r J), mul_sum]
  simpa using sum_le_sum (s := range J) (fun j _ => E.one_box hr hr' j)

include E

/-- For p prime and the quadratic field `E` of discriminant −4p, eventually
in J the split product up to 2^(3J) satisfies a fourth-power lower bound
with an absolute coefficient and explicit dependence on √p. -/
theorem split_mass_lower :
    ∀ᶠ J : ℕ in atTop, (J : ℝ) ≤
      160 * correction ^ 2 * splitMass p (2 ^ (3 * J)) ^ 4 * √p := by
  let r := ⌈√(p : ℝ)⌉₊
  have h1 : 1 ≤ √(p : ℝ) := Real.one_le_sqrt.mpr
    (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have hle : √(p : ℝ) ≤ r := Nat.le_ceil _
  have hr : p ≤ r ^ 2 := by
    have h := pow_le_pow_left₀ (sqrt_nonneg _) hle 2
    rw [sq_sqrt (by positivity)] at h
    exact_mod_cast h
  have hr' : 0 < r := by
    exact_mod_cast (lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) (h1.trans hle))
  have hr2 : (r : ℝ) ≤ 2 * √(p : ℝ) := by
    dsimp [r]
    linarith [Nat.ceil_lt_add_one (sqrt_nonneg (p : ℝ))]
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).eventually
    (eventually_ge_atTop (5 * r ^ 2))] with J hj
  refine (E.mass_boxes hr hr' hj).trans ?_
  calc
    _ ≤ 5 * (2 * √(p : ℝ)) * (16 * correction ^ 2 * splitMass p (2 ^ (3 * J)) ^ 4) := by
      gcongr
    _ = _ := by ring

/-- For p prime and `E` of discriminant −4p, after accounting for the class
number the square of the split-prime product eventually controls √J/p.
The threshold may depend on the field, but the coefficient is absolute. -/
theorem class_mass :
    ∀ᶠ J : ℕ in atTop, √(J : ℝ) * classNumber K ≤
      36 * correction ^ 3 * p * splitMass p (2 ^ (3 * J)) ^ 2 := by
  have hc := correction_pos
  filter_upwards [E.split_mass_lower] with J hj
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right hj (sq_nonneg _)).trans ?_
  let W := splitMass p (2 ^ (3 * J))
  calc
    _ = 160 * correction ^ 2 * W ^ 4 * ((classNumber K : ℝ) ^ 2 * √p) := by ring
    _ ≤ 160 * correction ^ 2 * W ^ 4 * (8 * correction ^ 4 * (p : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left E.classNumber_sq_mul_sqrt_le (by positivity)
    _ = 1280 * (correction ^ 3 * (p : ℝ) * W ^ 2) ^ 2 := by ring
    _ ≤ 1296 * (correction ^ 3 * (p : ℝ) * W ^ 2) ^ 2 := by gcongr; norm_num
    _ = _ := by ring

end Imaginary

end MathlibExt.NumberTheory.SquarefullSums
