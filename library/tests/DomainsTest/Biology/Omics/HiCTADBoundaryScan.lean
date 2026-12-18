/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.HiCTADBoundaryScan

/-!
# Tests for the generalized likelihood-ratio scan of a TAD boundary

Direct evaluations on a `3 × 3` block: the regions for the boundaries `m = 1` and `m = 2`, block
sums and means of two count arrays `x₀` and `x₁`, the statistic `GLR_{NB,m}` (an exact value and
the value `0` on constant counts), the scan statistic `Z_m` for both boundaries and two null
variances, the maximum `Z̃` for three minimal domain sizes, and the limiting regions and
functional `g_t` on point-mass set functions.
-/

@[expose] public section

open Real Finset
open Domains.Biology.Omics.HiCTADBoundaryScan
open MathlibExt.Probability.Statistics.NegativeBinomialMeanMLE

namespace DomainsTest.Biology.Omics.HiCTADBoundaryScan

/-! ### Regions -/

example : upperTriangle 3 = {(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)} := by decide

/-- Indices start at `1` and satisfy `i ≤ j`. -/
example : (0, 0) ∉ upperTriangle 3 ∧ (2, 1) ∉ upperTriangle 3 ∧ (3, 4) ∉ upperTriangle 3 := by
  decide

/-- The first domain of the `3 × 3` block at `m = 1`. -/
theorem firstDomain_3_1 : firstDomain 3 1 = {(1, 1)} := by decide
/-- The rectangle of the `3 × 3` block at `m = 1`. -/
theorem crossRect_3_1 : crossRect 3 1 = {(1, 2), (1, 3)} := by decide
/-- The second domain of the `3 × 3` block at `m = 1`. -/
theorem secondDomain_3_1 : secondDomain 3 1 = {(2, 2), (2, 3), (3, 3)} := by decide
/-- The first domain of the `3 × 3` block at `m = 2`. -/
theorem firstDomain_3_2 : firstDomain 3 2 = {(1, 1), (1, 2), (2, 2)} := by decide
/-- The rectangle of the `3 × 3` block at `m = 2`. -/
theorem crossRect_3_2 : crossRect 3 2 = {(1, 3), (2, 3)} := by decide
/-- The second domain of the `3 × 3` block at `m = 2`. -/
theorem secondDomain_3_2 : secondDomain 3 2 = {(3, 3)} := by decide
/-- At `m = n` the first domain is the whole triangle. -/
theorem firstDomain_3_3 : firstDomain 3 3 = upperTriangle 3 := by decide
/-- At `m = n` the rectangle is empty. -/
theorem crossRect_3_3 : crossRect 3 3 = ∅ := by decide
/-- The upper triangle of the `3 × 3` block. -/
theorem upperTriangle_3 :
    upperTriangle 3 = {(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)} := by decide

/-- The boundary row `i = m` belongs to the rectangle, the column `j = m` to the first domain. -/
example : (2, 3) ∈ crossRect 3 2 ∧ (2, 2) ∈ firstDomain 3 2 ∧ (2, 2) ∉ secondDomain 3 2 := by
  decide

/-! ### Block sums and means -/

/-- Counts `x₀ (1,1) = 4`, `x₀ (1,2) = 1`, `x₀ (2,2) = 3`, `x₀ (3,3) = 5` and `0` elsewhere. -/
noncomputable def x₀ : ℕ × ℕ → ℝ := fun p =>
  if p = (1, 1) then 4 else if p = (1, 2) then 1 else if p = (2, 2) then 3
  else if p = (3, 3) then 5 else 0

/-- Counts `x₁ (1,1) = 9` and `0` elsewhere. -/
noncomputable def x₁ : ℕ × ℕ → ℝ := fun p => if p = (1, 1) then 9 else 0

/-- Block sums of `x₀` for the boundaries `m = 1` and `m = 2`. -/
theorem sums_x₀ :
    blockSum x₀ (firstDomain 3 1) = 4 ∧ blockSum x₀ (crossRect 3 1) = 1 ∧
      blockSum x₀ (secondDomain 3 1) = 8 ∧ blockSum x₀ (upperTriangle 3) = 13 ∧
      blockSum x₀ (firstDomain 3 2) = 8 ∧ blockSum x₀ (crossRect 3 2) = 0 := by
  simp only [blockSum, firstDomain_3_1, crossRect_3_1, secondDomain_3_1, upperTriangle_3,
    firstDomain_3_2, crossRect_3_2]
  norm_num [x₀]

/-- Block sums of `x₁` for the boundaries `m = 1` and `m = 2`. -/
theorem sums_x₁ :
    blockSum x₁ (firstDomain 3 1) = 9 ∧ blockSum x₁ (crossRect 3 1) = 0 ∧
      blockSum x₁ (upperTriangle 3) = 9 ∧ blockSum x₁ (firstDomain 3 2) = 9 ∧
      blockSum x₁ (crossRect 3 2) = 0 := by
  simp only [blockSum, firstDomain_3_1, crossRect_3_1, upperTriangle_3, firstDomain_3_2,
    crossRect_3_2]
  norm_num [x₁]

example : blockMean x₀ (firstDomain 3 1) = 4 ∧ blockMean x₀ (secondDomain 3 1) = 8 / 3 := by
  refine ⟨?_, ?_⟩
  · rw [blockMean, sums_x₀.1, firstDomain_3_1]
    norm_num
  · rw [blockMean, sums_x₀.2.2.1, secondDomain_3_1]
    norm_num

/-- The empty rectangle at `m = n` has mean `0`. -/
example : blockMean x₀ (crossRect 3 3) = 0 := by
  simp [blockMean, blockSum, crossRect_3_3]

/-! ### The generalized likelihood-ratio statistic -/

/-- Region sizes of the `3 × 3` block for the boundaries `m = 1, 2, 3`. -/
theorem cards :
    (firstDomain 3 1).card = 1 ∧ (crossRect 3 1).card = 2 ∧ (secondDomain 3 1).card = 3 ∧
      (upperTriangle 3).card = 6 ∧ (firstDomain 3 1 ∪ crossRect 3 1).card = 3 ∧
      (firstDomain 3 2).card = 3 ∧ (crossRect 3 2).card = 2 ∧
      (firstDomain 3 2 ∪ crossRect 3 2).card = 5 ∧ (firstDomain 3 3).card = 6 ∧
      (firstDomain 3 3 ∪ crossRect 3 3).card = 6 := by
  decide

/-- On `x₀` with `m = 1` the blocks have sizes and sums `(1, 4)`, `(3, 8)`, `(2, 1)` and the
whole triangle `(6, 13)`. -/
example : glrStatistic 2 x₀ 3 1 =
    nbProfileLogLik 2 1 4 + nbProfileLogLik 2 3 8 + nbProfileLogLik 2 2 1 -
      nbProfileLogLik 2 6 13 := by
  obtain ⟨c1, c2, c3, c4, -⟩ := cards
  obtain ⟨s1, s2, s3, s4, -⟩ := sums_x₀
  rw [glrStatistic, c1, c2, c3, c4, s1, s2, s3, s4]
  norm_num

/-- Constant counts give `GLR_{NB,1} = 0`: the three blocks partition the triangle. -/
example : glrStatistic 1 (fun _ => 2) 3 1 = 0 := by
  obtain ⟨c1, c2, c3, c4, -⟩ := cards
  simp only [glrStatistic, blockSum, sum_const, nsmul_eq_mul, c1, c2, c3, c4]
  norm_num [nbProfileLogLik, nbBlockLogLik]
  ring

/-! ### The scan statistic -/

/-- `Z_1(x₀) = (1/2) (49/6 + 3/2) = 29/6` with `σ2 = 1`. -/
example : scanStatistic x₀ 3 1 1 = 29 / 6 := by
  obtain ⟨c1, -, -, c4, c5, -⟩ := cards
  obtain ⟨s1, s2, -, s4, -⟩ := sums_x₀
  rw [scanStatistic, c1, c4, c5, s1, s2, s4]
  norm_num

/-- The null variance divides: `σ2 = 2` halves the value. -/
example : scanStatistic x₀ 3 1 2 = 29 / 12 := by
  obtain ⟨c1, -, -, c4, c5, -⟩ := cards
  obtain ⟨s1, s2, -, s4, -⟩ := sums_x₀
  rw [scanStatistic, c1, c4, c5, s1, s2, s4]
  norm_num

/-- The boundary `m = 2` gives `Z_2(x₀) = (1/2) (128/15 + 289/30) = 109/12`. -/
example : scanStatistic x₀ 3 2 1 = 109 / 12 := by
  obtain ⟨-, -, -, c4, -, c6, -, c8, -⟩ := cards
  obtain ⟨-, -, -, s4, s5, s6⟩ := sums_x₀
  rw [scanStatistic, c4, c6, c8, s4, s5, s6]
  norm_num

/-- `Z_1(x₁) = (1/2) (54 + 27/2) = 135/4` with `σ2 = 1`. -/
theorem scan_x₁_1 : scanStatistic x₁ 3 1 1 = 135 / 4 := by
  obtain ⟨c1, -, -, c4, c5, -⟩ := cards
  obtain ⟨s1, s2, s3, -⟩ := sums_x₁
  rw [scanStatistic, c1, c4, c5, s1, s2, s3]
  norm_num

/-- `Z_2(x₁) = (1/2) (54/5 + 27/10) = 27/4` with `σ2 = 1`. -/
theorem scan_x₁_2 : scanStatistic x₁ 3 2 1 = 27 / 4 := by
  obtain ⟨-, -, -, c4, -, c6, -, c8, -⟩ := cards
  obtain ⟨-, -, s3, s4, s5⟩ := sums_x₁
  rw [scanStatistic, c4, c6, c8, s3, s4, s5]
  norm_num

/-- At `m = n` both weights are `1`, the denominators vanish and `Z_3 = 0`. -/
theorem scan_x₁_3 : scanStatistic x₁ 3 3 1 = 0 := by
  obtain ⟨-, -, -, c4, -, -, -, -, c9, c10⟩ := cards
  rw [scanStatistic, c4, c9, c10]
  norm_num

/-! ### The maximal scan statistic -/

/-- With `ξ = 1` only `m = 2` is scanned: `Z̃ = Z_2 = 27/4`, not the larger `Z_1 = 135/4`. -/
example : maxScanStatistic x₁ 3 1 1 = 27 / 4 := by
  have h : Set.Ioc 1 (3 - 1) = {2} := by
    ext k
    simp only [Set.mem_Ioc, Set.mem_singleton_iff]
    omega
  rw [maxScanStatistic, h, Set.image_singleton, scan_x₁_2, csSup_singleton]

/-- With `ξ = 0` the boundaries `1, 2, 3` are scanned and `Z̃ = Z_1 = 135/4`. -/
example : maxScanStatistic x₁ 3 0 1 = 135 / 4 := by
  have h : Set.Ioc 0 (3 - 0) = {1, 2, 3} := by
    ext k
    simp only [Set.mem_Ioc, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [maxScanStatistic, h, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
    scan_x₁_1, scan_x₁_2, scan_x₁_3]
  refine IsGreatest.csSup_eq ⟨by simp, ?_⟩
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl <;> norm_num

/-- A negative `σ2` enters through `1 / (2σ2)`: `Z̃ = Z_2 = -27/4` with `ξ = 1` and `σ2 = -1`. -/
example : maxScanStatistic x₁ 3 1 (-1) = -27 / 4 := by
  have h : Set.Ioc 1 (3 - 1) = {2} := by
    ext k
    simp only [Set.mem_Ioc, Set.mem_singleton_iff]
    omega
  have hz : scanStatistic x₁ 3 2 (-1) = -27 / 4 := by
    obtain ⟨-, -, -, c4, -, c6, -, c8, -⟩ := cards
    obtain ⟨-, -, s3, s4, s5⟩ := sums_x₁
    rw [scanStatistic, c4, c6, c8, s3, s4, s5]
    norm_num
  rw [maxScanStatistic, h, Set.image_singleton, hz, csSup_singleton]

/-- An empty range of boundaries gives `Z̃ = 0`. -/
example : maxScanStatistic x₁ 3 2 1 = 0 := by
  have h : Set.Ioc 2 (3 - 2) = ∅ := by
    ext k
    simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    omega
  rw [maxScanStatistic, h, Set.image_empty, Real.sSup_empty]

/-! ### The limiting regions and functional -/

/-- Memberships of the points `(1/4, 3/4)` and `(1/4, 1/4)` in the limiting regions. -/
theorem mem_facts :
    ((1 : ℝ) / 4, (3 : ℝ) / 4) ∉ limitFirstDomain (1 / 2) ∧
      ((1 : ℝ) / 4, (3 : ℝ) / 4) ∈ limitFirstDomain (1 / 2) ∪ limitCrossRect (1 / 2) ∧
      ((1 : ℝ) / 4, (3 : ℝ) / 4) ∈ limitTriangle ∧
      ((1 : ℝ) / 4, (1 : ℝ) / 4) ∈ limitFirstDomain (1 / 2) ∧
      ((1 : ℝ) / 4, (1 : ℝ) / 4) ∈ limitTriangle ∧
      ((1 : ℝ) / 4, (3 : ℝ) / 4) ∉ limitFirstDomain (1 / 3) ∧
      ((1 : ℝ) / 4, (3 : ℝ) / 4) ∈ limitFirstDomain (1 / 3) ∪ limitCrossRect (1 / 3) := by
  simp only [limitFirstDomain, limitCrossRect, limitTriangle, limitSecondDomain, Set.mem_union,
    Set.mem_sdiff, Set.mem_ofPred_eq]
  norm_num

/-- `(3/4, 1/4)` is outside `B`, and `(3/4, 7/8)` lies in `Ã₂`, not in `R̃`. -/
example : ((3 : ℝ) / 4, (1 : ℝ) / 4) ∉ limitTriangle ∧
    ((3 : ℝ) / 4, (7 : ℝ) / 8) ∈ limitSecondDomain (1 / 2) ∧
    ((3 : ℝ) / 4, (7 : ℝ) / 8) ∉ limitCrossRect (1 / 2) := by
  simp only [limitTriangle, limitSecondDomain, limitCrossRect, limitFirstDomain, Set.mem_sdiff,
    Set.mem_ofPred_eq]
  norm_num

/-- A point mass in `R̃` at `t = 1/2`: `g = (1/3)² / (1/6) + (1/4)² / (3/16) = 1`. -/
example : limitScan (fun D => D.indicator (fun _ => (1 : ℝ)) ((1 : ℝ) / 4, (3 : ℝ) / 4))
    (1 / 2) = 1 := by
  obtain ⟨h1, h2, h3, -⟩ := mem_facts
  simp only [limitScan, Set.indicator, h1, h2, h3, ↓reduceIte]
  norm_num

/-- A point mass in `Ã₁` at `t = 1/2`: `g = (2/3)² / (1/6) + (1/4)² / (3/16) = 3`. -/
example : limitScan (fun D => D.indicator (fun _ => (1 : ℝ)) ((1 : ℝ) / 4, (1 : ℝ) / 4))
    (1 / 2) = 3 := by
  obtain ⟨-, -, -, h4, h5, -⟩ := mem_facts
  have h6 : ((1 : ℝ) / 4, (1 : ℝ) / 4) ∈ limitFirstDomain (1 / 2) ∪ limitCrossRect (1 / 2) :=
    Set.mem_union_left _ h4
  simp only [limitScan, Set.indicator, h4, h5, h6, ↓reduceIte]
  norm_num

/-- A point mass in `R̃` at `t = 1/3`: `g = (1/5)² / (4/45) + (4/9)² / (20/81) = 5/4`. -/
example : limitScan (fun D => D.indicator (fun _ => (1 : ℝ)) ((1 : ℝ) / 4, (3 : ℝ) / 4))
    (1 / 3) = 5 / 4 := by
  obtain ⟨-, -, h3, -, -, h7, h8⟩ := mem_facts
  simp only [limitScan, Set.indicator, h3, h7, h8, ↓reduceIte]
  norm_num

/-- The limiting regions stay in the unit triangle: points with a negative coordinate, with a
coordinate above `1`, or below the diagonal are excluded, and `R̃` excludes `Ã₁`. -/
example : ((-1 : ℝ) / 4, (1 : ℝ) / 4) ∉ limitTriangle ∧
    ((1 : ℝ) / 4, (5 : ℝ) / 4) ∉ limitTriangle ∧
    ((-1 : ℝ) / 4, (1 : ℝ) / 4) ∉ limitFirstDomain (1 / 2) ∧
    ((1 : ℝ) / 2, (1 : ℝ) / 4) ∉ limitFirstDomain (1 / 2) ∧
    ((3 : ℝ) / 4, (5 : ℝ) / 4) ∉ limitSecondDomain (1 / 2) ∧
    ((7 : ℝ) / 8, (3 : ℝ) / 4) ∉ limitSecondDomain (1 / 2) ∧
    ((1 : ℝ) / 4, (1 : ℝ) / 4) ∉ limitCrossRect (1 / 2) := by
  simp only [limitTriangle, limitFirstDomain, limitSecondDomain, limitCrossRect, Set.mem_sdiff,
    Set.mem_ofPred_eq]
  norm_num

end DomainsTest.Biology.Omics.HiCTADBoundaryScan
