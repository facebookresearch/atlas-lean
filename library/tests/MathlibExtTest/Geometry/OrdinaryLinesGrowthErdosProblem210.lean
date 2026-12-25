/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OrdinaryLinesGrowthErdosProblem210

namespace MathlibExt.Geometry.OrdinaryLinesGrowthErdosProblem210Wanted

open Classical

variable {p q r : EuclideanSpace ℝ (Fin 2)}

example : ordinaryLines {p} = ∅ := by
  ext L
  simp [ordinaryLines]

example (hne : p ≠ q) : line[ℝ, p, q] ∈ ordinaryLines {p, q} := by
  refine ⟨p, by simp, q, by simp, hne, rfl, fun x hx _ => ?_⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hx

example (hp : r ≠ p) (hq : r ≠ q) (hr : r ∈ line[ℝ, p, q]) :
    line[ℝ, p, q] ∉ ordinaryLines {p, q, r} := by
  rintro ⟨a, -, b, -, -, -, h⟩
  have hsub : ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ {a, b} := by
    intro x hx
    apply Finset.mem_insert.2
    rw [Finset.mem_singleton]
    apply h x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
    · exact hr
  have hpq : p ≠ q := by
    rintro rfl
    exact hp (by simpa using hr)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_eq_three.2 ⟨p, q, r, hpq, hp.symm, hq.symm, rfl⟩] at hc
  exact absurd (hc.trans Finset.card_le_two) (by decide)

example : ∃ N : ℕ, ∀ s : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ s.card →
    ¬ Collinear ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) → s.card ≤ 2 * (ordinaryLines s).ncard :=
  ordinaryLinesAtLeastHalf_holds

end MathlibExt.Geometry.OrdinaryLinesGrowthErdosProblem210Wanted
