/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.RichLinesSzemerediTrotter

/-!
# Tests for the rich-line bound

A singleton determines no line, while two distinct points determine a 2-rich line.
The bound also applies at the upper endpoint `k² = |P|`.
-/

namespace MathlibExt.Geometry.RichLinesSzemerediTrotterErdosProblem1069Wanted

example (p : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : richLines {p} k = ∅ := by
  ext ℓ
  simp [richLines]

open Classical in
example (p q : EuclideanSpace ℝ (Fin 2)) (hpq : p ≠ q) : line[ℝ, p, q] ∈ richLines {p, q} 2 := by
  refine ⟨⟨p, by simp, q, by simp, hpq, rfl⟩, ?_⟩
  rw [Set.inter_eq_left.mpr ?_, Set.ncard_coe_finset, Finset.card_pair hpq]
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact left_mem_affineSpan_pair ℝ _ _
  · obtain rfl := Finset.mem_singleton.mp hx
    exact right_mem_affineSpan_pair ℝ _ _

example : ∃ C : ℝ, ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ),
    2 ≤ k → P.card = k ^ 2 →
    ((richLines P k).ncard : ℝ) ≤ C * (P.card : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
  obtain ⟨C, hC⟩ := richLinesBound_holds
  refine ⟨C, fun P k hk hcard => hC P k hk ?_⟩
  rw [hcard, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]

end MathlibExt.Geometry.RichLinesSzemerediTrotterErdosProblem1069Wanted
