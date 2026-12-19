/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LargePinnedDistanceFibers
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Tests for the uniform rarity question for large pinned distance fibers

On the real points `{-1, 0, 1}`, the fiber of `1` at the pin `0` holds both endpoints, while the
fiber of `0` at the pin `1` holds `0` alone. Every quotient in `largeFiberPairDensity` is a
proportion, so its supremum lies in `[0, 1]`.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.LargePinnedDistanceFibers

open scoped Finset
open MathlibExt.Geometry.LargePinnedDistanceFibers

/-- At the pin `0` of `{-1, 0, 1}`, the points at the distance of `1` are `-1` and `1`. -/
theorem pinnedFiberCard_zero_one : pinnedFiberCard ({-1, 0, 1} : Finset ℝ) 0 1 = 2 := by
  classical
  norm_num [pinnedFiberCard, Real.dist_eq, Finset.erase_insert_of_ne, Finset.filter_insert,
    Finset.filter_singleton]

/-- At the pin `1` of `{-1, 0, 1}`, only `0` is at the distance of `0`. -/
theorem pinnedFiberCard_one_zero : pinnedFiberCard ({-1, 0, 1} : Finset ℝ) 1 0 = 1 := by
  classical
  norm_num [pinnedFiberCard, Real.dist_eq, Finset.erase_insert_of_ne, Finset.filter_insert,
    Finset.filter_singleton]

/-- For a pin `x` of `P`, the fiber of `y` at `x` never contains `x`, so it has at most
`#P - 1` points. -/
theorem pinnedFiberCard_le {X : Type*} [MetricSpace X] {P : Finset X} {x : X} (hx : x ∈ P)
    (y : X) : pinnedFiberCard P x y ≤ #P - 1 := by
  classical
  unfold pinnedFiberCard
  exact (Finset.card_filter_le _ _).trans (Finset.card_erase_of_mem hx).le

/-- Every quotient in `largeFiberPairDensity` lies in `[0, 1]`, so the supremum does too. -/
theorem largeFiberPairDensity_mem_Icc (n : ℕ) (s : ℝ) :
    largeFiberPairDensity n s ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hden : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact mul_nonneg (Nat.cast_nonneg n) (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)
  refine ⟨Real.iSup_nonneg fun P => div_nonneg (Nat.cast_nonneg _) hden,
    Real.iSup_le (fun P => div_le_one_of_le₀ ?_ hden) zero_le_one⟩
  calc (#(P.1.offDiag.filter fun p => (n : ℝ) ^ s ≤ pinnedFiberCard P.1 p.1 p.2) : ℝ)
      ≤ (#P.1.offDiag : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    _ = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Finset.offDiag_card, P.2]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]
        ring

end MathlibExtTest.Geometry.LargePinnedDistanceFibers
