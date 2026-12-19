/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.MountainPass
import Mathlib

/-!
# Mountain pass theorem tests

The quartic `x²(x - 2)²` has a mountain range of height and radius `1` between
`0` and `2`. Its bounded sublevel sets imply the Palais–Smale condition.
The mountain pass theorem supplies a critical point with positive value,
distinct from both endpoints.

Source: A. Ambrosetti and P.H. Rabinowitz, 'Dual variational methods in critical point theory and
applications', J. Funct. Anal. 14 (1973) 349–381. Listed as §119 in O. Knill, *Some Fundamental
Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `mountain_pass`.
-/

namespace MathlibExtTest.Analysis.MountainPass

open MathlibExt.Analysis.MountainPassWanted.Analysis.MountainPassProblem

private def quartic (x : ℝ) : ℝ := x ^ 2 * (x - 2) ^ 2

private theorem quartic_contDiff : ContDiff ℝ 1 quartic :=
  (contDiff_id.pow 2).mul ((contDiff_id.sub contDiff_const).pow 2)

private theorem quartic_palaisSmale : PalaisSmale quartic := by
  intro u hb _
  obtain ⟨M, hM⟩ := hb
  have hM0 : 0 ≤ M := (abs_nonneg (quartic (u 0))).trans (hM 0)
  have hmem : ∀ k, u k ∈ Set.Icc (-(2 * M + 7)) (2 * M + 7) := by
    intro k
    have hbound : quartic (u k) ≤ M := (le_abs_self _).trans (hM k)
    have hidentity : quartic (u k) = ((u k - 1) ^ 2 - 1) ^ 2 := by
      dsimp [quartic]
      ring
    rw [hidentity] at hbound
    have hcenter : (u k - 1) ^ 2 ≤ M + 2 := by
      nlinarith [sq_nonneg ((u k - 1) ^ 2 - 3 / 2)]
    have hsquare : (u k) ^ 2 ≤ 2 * M + 6 := by
      nlinarith [sq_nonneg (u k - 2)]
    constructor
    · nlinarith [sq_nonneg (u k + 1)]
    · nlinarith [sq_nonneg (u k - 1)]
  obtain ⟨x, _, φ, hφ, hx⟩ := isCompact_Icc.tendsto_subseq hmem
  exact ⟨x, φ, hφ, hx⟩

private theorem quartic_mountainRange : MountainRange quartic 0 2 1 1 := by
  refine ⟨by norm_num [quartic], zero_lt_one, zero_lt_one, ?_, ?_, ?_⟩
  · intro y hy
    have hnorm : |y| = 1 := by
      simpa only [Metric.mem_sphere, Real.dist_eq, sub_zero] using hy
    rcases (abs_eq zero_le_one).mp hnorm with rfl | rfl
    · norm_num [quartic]
    · norm_num [quartic]
  · norm_num
  · norm_num [quartic]

example : ∃ x : ℝ, IsCriticalPoint quartic x ∧ 0 < quartic x ∧ x ≠ 0 ∧ x ≠ 2 := by
  obtain ⟨x, hx, hlevel, hheight⟩ :=
    mountain_pass quartic quartic_contDiff quartic_palaisSmale quartic_mountainRange
  have hpos : 0 < quartic x := by
    rw [hlevel]
    exact zero_lt_one.trans_le hheight
  refine ⟨x, hx, hpos, ?_, ?_⟩
  · intro h
    subst x
    norm_num [quartic] at hpos
  · intro h
    subst x
    norm_num [quartic] at hpos

end MathlibExtTest.Analysis.MountainPass
