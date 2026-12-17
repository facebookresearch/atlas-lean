/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareProductFreeDensityErdosProblem121
import Mathlib.Order.Interval.Finset.Nat

open MathlibExt.NumberTheory.SquareProductFreeDensityErdosProblem121Wanted

-- With only four elements, the entire interval is admissible.
example : maxSquareProductFree 5 4 = 4 := by
  have hgreatest := maxSquareProductFree_five_attained 4
  have hcard : (Finset.Icc 1 4 : Finset ℕ).card = 4 := by decide
  apply le_antisymm
  · obtain ⟨A, hA, _, hsize⟩ := hgreatest.1
    exact hsize ▸ (Finset.card_le_card hA).trans_eq hcard
  · apply hgreatest.2
    refine ⟨Finset.Icc 1 4, Finset.Subset.rfl, ?_, hcard⟩
    intro S hS hfive
    have hle := (Finset.card_le_card hS).trans_eq hcard
    omega

-- At N = 6 the whole interval is not admissible: 1 * 2 * 3 * 4 * 6 = 12².
example : maxSquareProductFree 5 6 < 6 := by
  obtain ⟨A, hA, hfree, hcard⟩ := (maxSquareProductFree_five_attained 6).1
  by_contra! h
  have hIcc : (Finset.Icc 1 6 : Finset ℕ).card = 6 := by decide
  have hEq : A = Finset.Icc 1 6 := Finset.eq_of_subset_of_card_le hA (by
    rw [hIcc, hcard]
    exact h)
  subst A
  let S : Finset ℕ := {1, 2, 3, 4, 6}
  exact hfree S (by decide) (by decide) ⟨12, by decide⟩

example : ¬ fiveProductFreeAlmostFull := fiveProductFreeAlmostFull_refuted

-- The k = 2 obstruction follows directly from the existing size-five result.
example (h : oddProductFreeAlmostFull) : False :=
  fiveProductFreeAlmostFull_refuted h.five

example : ¬ oddProductFreeAlmostFull := oddProductFreeAlmostFull_refuted

-- This seven-element subset of [1,10] has square product, already at a size
-- not covered by the earlier five-factor example.
example : let S : Finset ℕ := {1, 2, 3, 5, 6, 8, 10}
    S.card = 7 ∧ S ⊆ Finset.Icc 1 10 ∧ ∏ n ∈ S, n = 120 ^ 2 := by decide +kernel

-- In particular the theorem supplies one positive deficit that works at *every*
-- interval length beyond the threshold, not merely at arbitrarily large lengths.
example : ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ N ≥ M,
    (maxSquareProductFree 7 N : ℝ) ≤ (1 - c) * N := by
  obtain ⟨c, hc, h⟩ := oddProductFreeBoundedAwayFromFull_holds 3 (by decide)
  exact ⟨c, hc, Filter.eventually_atTop.mp h⟩
