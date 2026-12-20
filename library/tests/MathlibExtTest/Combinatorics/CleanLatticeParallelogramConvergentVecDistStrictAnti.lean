/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CleanLatticeParallelogramConvergentVecDistStrictAnti
import Mathlib.Tactic.NormNum

/-!
# Tests for distances of convergent vectors

The continued fraction of `13/5` exercises the initial estimate, positivity of the last
pretermination distance, both strict-decrease comparisons, and the lattice-point exclusion.
The fraction `8/5` also exercises the initial estimate with integer part one.

Gabriel Khan, Mizan R. Khan, Riaz R. Khan, and Peng Zhao, *A Geometric Relationship between
Continued Fractions and Clean Lattice Parallelograms*, INTEGERS 26 (2026), Article A10
(arXiv:2401.04356).
-/

namespace MathlibExtTest.Combinatorics.CleanLatticeParallelogramConvergentVecDistStrictAnti

open MetaMathlibExt GenContFract

private theorem termination (x : ℚ) (hm : (GenContFract.of x).TerminatedAt 3)
    (h₂ : ((GenContFract.of x).s.get? 2).isSome) :
    IsLeast {k | (GenContFract.of x).TerminatedAt k} 3 := by
  refine ⟨hm, ?_⟩
  intro k hk
  by_contra h
  exact Option.isSome_iff_ne_none.mp h₂ (terminated_stable (by omega : k ≤ 2) hk)

private theorem termination_thirteen :
    IsLeast {k | (GenContFract.of ((13 : ℚ) / 5)).TerminatedAt k} 3 := by
  apply termination
  · change (GenContFract.of ((13 : ℚ) / 5)).s.get? 3 = none
    exact Option.isNone_iff_eq_none.mp (by decide +kernel)
  · decide +kernel

private theorem vectors_thirteen :
    convergentVec ((13 : ℚ) / 5) 0 = (1, 2) ∧
      convergentVec ((13 : ℚ) / 5) 1 = (1, 3) ∧
      convergentVec ((13 : ℚ) / 5) 2 = (2, 5) := by
  let g := GenContFract.of ((13 : ℚ) / 5)
  have h₀ : g.dens 0 = 1 ∧ g.nums 0 = 2 := by decide +kernel
  have h₁ : g.dens 1 = 1 ∧ g.nums 1 = 3 := by decide +kernel
  have h₂ : g.dens 2 = 2 ∧ g.nums 2 = 5 := by decide +kernel
  change (((g.dens 0 : ℝ), (g.nums 0 : ℝ)) = (1, 2)) ∧
    (((g.dens 1 : ℝ), (g.nums 1 : ℝ)) = (1, 3)) ∧
    (((g.dens 2 : ℝ), (g.nums 2 : ℝ)) = (2, 5))
  rw [h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2]
  norm_num

example : 3 / √(194 : ℝ) < 13 / (2 * √194) ∧ 0 < 1 / √(194 : ℝ) := by
  have h := (convergentVec_dist_strictAnti (a := 5) (n := 13) (m := 3)
    (by decide) (by decide) (by decide) termination_thirteen).1 (by decide)
  constructor
  · convert h.1 using 1 <;> norm_num [vectors_thirteen.1]
  · convert h.2 using 1; norm_num [vectors_thirteen.2.2]

example : 1 / √(194 : ℝ) < 2 / √(194 : ℝ) ∧ 2 / √(194 : ℝ) < 3 / √(194 : ℝ) := by
  have h := (convergentVec_dist_strictAnti (a := 5) (n := 13) (m := 3)
    (by decide) (by decide) (by decide) termination_thirteen).2.1
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  norm_num [vectors_thirteen.1, vectors_thirteen.2.1, vectors_thirteen.2.2] at h₀ h₁
  constructor
  · simpa only [one_div] using h₁
  · exact h₀

example : 3 / √(194 : ℝ) < 8 / √(194 : ℝ) ∧
    3 / √(194 : ℝ) < 7 / √(194 : ℝ) := by
  have h := (convergentVec_dist_strictAnti (a := 5) (n := 13) (m := 3)
    (by decide) (by decide) (by decide) termination_thirteen).2.2 1 (by decide) (by decide)
  have h₁ := h 1 1 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [vectors_thirteen.2.1])
    (by norm_num [vectors_thirteen.1]) (by norm_num [vectors_thirteen.2.1])
  have h₄ := h 1 4 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [vectors_thirteen.2.1])
    (by norm_num [vectors_thirteen.1]) (by norm_num [vectors_thirteen.2.1])
  norm_num [vectors_thirteen.1] at h₁ h₄
  exact ⟨h₁, h₄⟩

example : 2 / √(194 : ℝ) < 6 / √(194 : ℝ) ∧
    2 / √(194 : ℝ) < 4 / √(194 : ℝ) := by
  have h := (convergentVec_dist_strictAnti (a := 5) (n := 13) (m := 3)
    (by decide) (by decide) (by decide) termination_thirteen).2.2 2 (by decide) (by decide)
  have h₄ := h 2 4 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [vectors_thirteen.2.2])
    (by norm_num [vectors_thirteen.2.1]) (by norm_num [vectors_thirteen.2.2])
  have h₆ := h 2 6 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [vectors_thirteen.2.2])
    (by norm_num [vectors_thirteen.2.1]) (by norm_num [vectors_thirteen.2.2])
  norm_num [vectors_thirteen.2.1] at h₄ h₆
  exact ⟨h₄, h₆⟩

example : 3 / √(89 : ℝ) < 8 / (2 * √89) := by
  have hm : IsLeast {k | (GenContFract.of ((8 : ℚ) / 5)).TerminatedAt k} 3 := by
    apply termination
    · change (GenContFract.of ((8 : ℚ) / 5)).s.get? 3 = none
      exact Option.isNone_iff_eq_none.mp (by decide +kernel)
    · decide +kernel
  have h := (convergentVec_dist_strictAnti (a := 5) (n := 8) (m := 3)
    (by decide) (by decide) (by decide) hm).1 (by decide)
  norm_num [convergentVec] at h
  exact h.1

end MathlibExtTest.Combinatorics.CleanLatticeParallelogramConvergentVecDistStrictAnti
