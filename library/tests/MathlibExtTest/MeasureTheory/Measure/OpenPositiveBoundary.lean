/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.OpenPositiveBoundary

open OpenPositiveBoundary Set MeasureTheory

-- Repeated points cause no problem, even with a much smaller budget than one half.
example : ∃ a b : ℕ → ℝ, (∀ n, (1/3 : ℝ) ∈ Ioo (a n) (b n)) ∧
    (∑' n, (b n - a n)) < 1/100 := by
  obtain ⟨a, b, h, -, hsum⟩ := exists_short_intervals (fun _ => (1/3 : ℝ))
    (fun _ => by norm_num) (ε := 1/100) (by norm_num)
  exact ⟨a, b, fun n => (h n).1, hsum⟩

private lemma sparse_union : ∃ U : Set ℝ, IsOpen U ∧ U ⊆ Ioo 0 1 ∧
    frontier U = Icc 0 1 \ U ∧ 0 < volume (frontier U) := by
  let Q := Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)
  have hc : Q.Countable := (countable_range ((↑) : ℚ → ℝ)).mono inter_subset_right
  have hn : Q.Nonempty := ⟨1/2, by norm_num, (1/2 : ℚ), by norm_num⟩
  obtain ⟨r, hr⟩ := hc.exists_eq_range hn
  have hmem (n) : r n ∈ Q := hr.symm ▸ mem_range_self n
  obtain ⟨a, b, h, hs, hsum⟩ := exists_short_intervals r (fun n => (hmem n).1)
    (ε := 1/4) (by norm_num)
  have hcov : Q ⊆ ⋃ n, Ioo (a n) (b n) := by
    rw [hr]; rintro _ ⟨n, rfl⟩; exact mem_iUnion.mpr ⟨n, (h n).1⟩
  have sub := fun n => (h n).2
  obtain ⟨ho, -, hf, hp⟩ := frontier_of_small_rational_cover a b
    (fun n => (h n).1.1.trans (h n).1.2) sub hs (by linarith) hcov
  exact ⟨_, ho, iUnion_subset sub, hf, hp⟩

-- Both excluded endpoints are on the boundary of the constructed union.
example : ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ frontier U ∧ 1 ∈ frontier U ∧
    0 < volume (frontier U) := by
  obtain ⟨U, ho, hU, hf, hp⟩ := sparse_union
  refine ⟨U, ho, ?_, ?_, hp⟩
  · rw [hf]; exact ⟨by norm_num, fun h => (lt_irrefl 0) (hU h).1⟩
  · rw [hf]; exact ⟨by norm_num, fun h => (lt_irrefl 1) (hU h).2⟩

-- The upper band belongs to the same connected witness as the positive-area boundary.
example : ∃ W : Set (ℝ × ℝ), IsOpen W ∧ IsConnected W ∧ ((1/2, 3/2) : ℝ × ℝ) ∈ W ∧
    0 < volume (frontier W) := by
  obtain ⟨U, ho, hU, -, hp⟩ := sparse_union
  obtain ⟨hW, -, hc, hv⟩ := connected_strips_positive_frontier ho hU hp
  exact ⟨_, hW, hc, Or.inr (by norm_num), hv⟩

-- The final existential theorem contradicts the assertion that all such domains have null boundary.
example (h : ∀ W : Set (ℝ × ℝ), IsOpen W → Bornology.IsBounded W → IsConnected W →
    volume (frontier W) = 0) : False := by
  obtain ⟨W, ho, hb, hc, hp⟩ := exists_bounded_connected_open_positive_frontier
  exact hp.ne' (h W ho hb hc)
