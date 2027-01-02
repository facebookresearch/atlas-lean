/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.RoughPairs
import Mathlib.Tactic.FieldSimp

/-!
# Approximating the product cutoff by disjoint rectangles

For `z ≥ 0`, `T > 0`, and `η > 0`, freeze the second coordinate bound at the
left endpoint of each geometric interval for the first coordinate. The resulting
rectangles cover `pairs z T`. All excess pairs have product in `(T, (1 + η) * T]`.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Finset Real

/-- The exponential of `z + j * log (1 + η)`, the left endpoint for index `j`. -/
def left (z η : ℝ) (j : ℕ) := exp (z + j * log (1 + η))

/-- Natural indices below the natural ceiling of `log T / log (1 + η)` for which
`T / left z η j ≥ exp z`. -/
def indices (z T η : ℝ) :=
  (range ⌈log T / log (1 + η)⌉₊).filter fun j => exp z ≤ T / left z η j

/-- Positive integers rough at `⌊exp z⌋₊` in the interval `(left z η j, left z η (j+1)]`. -/
def firstSide (z η : ℝ) (j : ℕ) :=
  (sifted z ⌊left z η (j + 1)⌋₊).filter (fun n : ℕ => left z η j < n)

/-- Integers greater than one rough at `⌊exp z⌋₊` and at most `⌊T / left z η j⌋₊`. -/
def secondSide (z T η : ℝ) (j : ℕ) :=
  (sifted z ⌊T / left z η j⌋₊).filter (1 < ·)

/-- The Cartesian product of the first and second sides at index `j`. -/
def rectangle (z T η : ℝ) (j : ℕ) := firstSide z η j ×ˢ secondSide z T η j

/-- The union of the rectangles over the indices retained for `z`, `T`, and `η`. -/
def cover (z T η : ℝ) := (indices z T η).biUnion (rectangle z T η)

variable {z T η : ℝ} {i j : ℕ}

/-- Every left endpoint is strictly positive. -/
theorem left_pos (z η : ℝ) (j : ℕ) : 0 < left z η j := exp_pos _

private theorem left_mono (z : ℝ) (hη : 0 < η) : Monotone (left z η) := by
  have h : 0 < log (1 + η) := log_pos (by linarith)
  intro i j hij
  unfold left
  gcongr

/-- For `η > 0`, every left endpoint is at least `exp z`. -/
theorem left_lower (z : ℝ) (hη : 0 < η) (j : ℕ) : exp z ≤ left z η j := by
  simpa [left] using left_mono z hη (Nat.zero_le j)

private theorem left_succ (z : ℝ) (hη : 0 < η) (j : ℕ) :
    left z η (j + 1) = (1 + η) * left z η j := by
  unfold left
  push_cast
  rw [show z + (j + 1 : ℝ) * log (1 + η) = log (1 + η) + (z + j * log (1 + η)) by ring,
    exp_add, exp_log (by positivity)]

/-- For `η > 0`, the next left endpoint times `T` divided by the current left endpoint equals
`(1 + η) * T`. -/
theorem side_product (z T : ℝ) (hη : 0 < η) (j : ℕ) :
    left z η (j + 1) * (T / left z η j) = (1 + η) * T := by
  rw [left_succ z hη, mul_assoc, mul_div_cancel₀ _ (left_pos _ _ _).ne']

/-- The first side consists precisely of positive integers rough at `⌊exp z⌋₊`, strictly above the
current left endpoint and at most the next. -/
theorem mem_firstSide {p : ℕ} :
    p ∈ firstSide z η j ↔
      ((0 < p ∧ (p : ℝ) ≤ left z η (j + 1)) ∧ p.IsRough ⌊exp z⌋₊) ∧ left z η j < p := by
  rw [firstSide, mem_filter, mem_sifted, Nat.le_floor_iff (left_pos _ _ _).le]

/-- For `η > 0`, rectangles at distinct indices are disjoint. -/
theorem rectangle_disjoint (z T : ℝ) (hη : 0 < η) :
    Pairwise (Function.onFun Disjoint (rectangle z T η)) := by
  have aux {i j : ℕ} (hij : i < j) : Disjoint (rectangle z T η i) (rectangle z T η j) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have h := (mem_firstSide.mp (mem_product.mp hx).1).1.1.2
    have h' := (mem_firstSide.mp (mem_product.mp hy).1).2
    exact h'.not_ge (h.trans (left_mono z hη (show i + 1 ≤ j from hij)))
  intro i j h
  exact (lt_or_gt_of_ne h).elim aux fun h' => (aux h').symm

/-- For `z ≥ 0`, `T ≥ 0`, and `η > 0`, all pairs in the cover are proper factorizations of rough
numbers at cutoff `⌊exp z⌋₊` with product at most `(1 + η) * T`. -/
theorem cover_subset (hz : 0 ≤ z) (hT : 0 ≤ T) (hη : 0 < η) :
    cover z T η ⊆ pairs z ((1 + η) * T) := by
  intro x hx
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
  obtain ⟨hp, hm⟩ := mem_product.mp hj
  obtain ⟨⟨⟨_, hp⟩, hr⟩, hl⟩ := mem_firstSide.mp hp
  obtain ⟨hm, hm'⟩ := mem_filter.mp hm
  obtain ⟨⟨_, hm⟩, hs⟩ := mem_sifted.mp hm
  have h : 1 < x.1 := by
    exact_mod_cast ((one_le_exp_iff.mpr hz).trans (left_lower z hη j)).trans_lt hl
  refine (mem_pairs (by positivity)).mpr ⟨?_, hr, hs, h, hm'⟩
  rw [← side_product z T hη j]
  have hi := left_pos z η j
  have := (Nat.le_floor_iff (show 0 ≤ T / left z η j by positivity)).mp hm
  exact mul_le_mul hp this (by positivity) (left_pos _ _ _).le

private theorem locate (hz : 0 ≤ z) (hT : 0 < T) (hη : 0 < η)
    {y : ℝ} (hy : exp z < y) (ht : y ≤ T) :
    ∃ j ∈ range ⌈log T / log (1 + η)⌉₊, left z η j < y ∧ y ≤ left z η (j + 1) := by
  let J := ⌈log T / log (1 + η)⌉₊
  have hl : 0 < log (1 + η) := log_pos (by linarith)
  have he : ∃ j, j ≤ J ∧ y ≤ left z η j := by
    refine ⟨J, le_rfl, ht.trans ((log_le_iff_le_exp hT).mp ?_)⟩
    exact (div_le_iff₀ hl).mp (Nat.le_ceil _) |>.trans (le_add_of_nonneg_left hz)
  have hi := Nat.find_spec he
  have h : Nat.find he ≠ 0 := by
    intro h
    rw [h] at hi
    exact hy.not_ge (by simpa [left] using hi.2)
  refine ⟨Nat.find he - 1, mem_range.mpr (by change _ < J; omega), ?_, ?_⟩
  · exact lt_of_not_ge fun h' => Nat.find_min he (by omega : Nat.find he - 1 < Nat.find he)
      ⟨by omega, h'⟩
  · rw [Nat.sub_add_cancel (by omega)]
    exact hi.2

/-- For `z ≥ 0`, `T > 0`, and `η > 0`, the cover contains every proper factorization of each
integer up to `T` rough at `⌊exp z⌋₊`. -/
theorem pairs_subset (hz : 0 ≤ z) (hT : 0 < T) (hη : 0 < η) :
    pairs z T ⊆ cover z T η := by
  intro x hx
  obtain ⟨ht, hp, hm, hp', hm'⟩ := (mem_pairs hT.le).mp hx
  have h1 : (1 : ℝ) ≤ x.2 := by exact_mod_cast hm'.le
  have h2 := (le_mul_of_one_le_right (Nat.cast_nonneg x.1) h1).trans ht
  obtain ⟨j, hj, hl, hu⟩ := locate hz hT hη (rough_lt hp hp') h2
  have hi := left_pos z η j
  have h : (x.2 : ℝ) ≤ T / left z η j := by
    rw [le_div_iff₀ hi, mul_comm]
    exact (mul_le_mul_of_nonneg_right hl.le (by positivity)).trans ht
  refine mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hj, (rough_lt hm hm').le.trans h⟩,
    mem_product.mpr ⟨?_, ?_⟩⟩
  · exact mem_firstSide.mpr ⟨⟨⟨by omega, hu⟩, hp⟩, hl⟩
  · exact mem_filter.mpr ⟨mem_sifted.mpr ⟨⟨by omega, (Nat.le_floor_iff (by positivity)).mpr h⟩,
      hm⟩, hm'⟩

/-- Integers rough at `⌊exp z⌋₊` strictly above `⌊T⌋₊` and at most `⌊(1 + η) * T⌋₊`. -/
def shell (z T η : ℝ) := (Ioc ⌊T⌋₊ ⌊(1 + η) * T⌋₊).filter (fun n : ℕ => n.IsRough ⌊exp z⌋₊)

/-- For `z ≥ 0`, `T > 0`, and `η > 0`, every pair in the cover outside `pairs z T` is a proper
factorization of an element of the shell. -/
theorem excess_subset (hz : 0 ≤ z) (hT : 0 < T) (hη : 0 < η) :
    cover z T η \ pairs z T ⊆ factors (shell z T η) := by
  intro x hx
  obtain ⟨hc, hn⟩ := mem_sdiff.mp hx
  obtain ⟨hl, ha, hb⟩ := mem_factors.mp (cover_subset hz hT.le hη hc)
  obtain ⟨⟨hp, hu⟩, hr⟩ := mem_sifted.mp hl
  refine mem_factors.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge fun he => ?_, hu⟩, hr⟩, ha, hb⟩
  exact hn (mem_factors.mpr ⟨mem_sifted.mpr ⟨⟨hp, he⟩, hr⟩, ha, hb⟩)

end MetaMathlibExt.SemigroupPrimes
