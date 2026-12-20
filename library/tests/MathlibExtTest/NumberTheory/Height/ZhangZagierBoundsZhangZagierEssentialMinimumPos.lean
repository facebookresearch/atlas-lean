/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.ZhangZagierBoundsZhangZagierEssentialMinimumPos

@[expose] public section

namespace MathlibExtTest.NumberTheory.Height.ZhangZagierBoundsZhangZagierEssentialMinimumPos

open MathlibExt.NumberTheory.Height

/-- The essential minimum is not the junk value `0` of an unbounded supremum. -/
example : zhangZagierEssentialMinimum ≠ 0 :=
  zhangZagierEssentialMinimum_pos.ne'

/-- Some positive threshold has a finite Zhang--Zagier sublevel set. -/
private theorem exists_pos_isZhangZagierFiniteThreshold :
    ∃ H : ℝ, 0 < H ∧ IsZhangZagierFiniteThreshold H := by
  have hne : ({H : ℝ | IsZhangZagierFiniteThreshold H}).Nonempty :=
    ⟨-1, isZhangZagierFiniteThreshold_of_neg (by norm_num)⟩
  obtain ⟨H, hH, hpos⟩ := exists_lt_of_lt_csSup hne zhangZagierEssentialMinimum_pos
  exact ⟨H, hpos, hH⟩

/-- The threshold `0`, which is not covered by `isZhangZagierFiniteThreshold_of_neg`, is finite. -/
example : IsZhangZagierFiniteThreshold 0 := by
  obtain ⟨H, hpos, hH⟩ := exists_pos_isZhangZagierFiniteThreshold
  refine Set.Finite.subset hH fun α hα => ?_
  have h0 : zhangZagierHeight α ≤ 0 := hα
  change zhangZagierHeight α ≤ H
  linarith

/-- Only finitely many algebraic numbers have Zhang--Zagier height zero. -/
example : {α : AlgebraicClosure ℚ | zhangZagierHeight α = 0}.Finite := by
  obtain ⟨H, hpos, hH⟩ := exists_pos_isZhangZagierFiniteThreshold
  refine Set.Finite.subset hH fun α hα => ?_
  have h0 : zhangZagierHeight α = 0 := hα
  change zhangZagierHeight α ≤ H
  linarith

/-- Every threshold below the essential minimum is strictly below some finite threshold. -/
example {H : ℝ} (hH : H < zhangZagierEssentialMinimum) :
    ∃ H' : ℝ, H < H' ∧ IsZhangZagierFiniteThreshold H' := by
  obtain ⟨H', hH', hlt⟩ := exists_lt_of_lt_csSup
    ⟨-1, isZhangZagierFiniteThreshold_of_neg (by norm_num)⟩ hH
  exact ⟨H', hlt, hH'⟩

end MathlibExtTest.NumberTheory.Height.ZhangZagierBoundsZhangZagierEssentialMinimumPos
