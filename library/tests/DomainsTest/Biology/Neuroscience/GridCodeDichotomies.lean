/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.GridCodeDichotomies

/-!
# Tests of the grid-code dichotomy results

Checks membership in `gridPatterns` for two vectors of the code with periods `(2, 3)`, checks that
the empty set and the set of all patterns are realizable dichotomies of every code, and instantiates
the counting, dimension, zero-threshold and affine-dependence results on the codes with periods
`(2, 2)`, `(2, 3)` and `(2, 2, 2)`.
-/

namespace DomainsTest.Biology.Neuroscience.GridCodeDichotomies

open Domains.Biology.Neuroscience.GridCodeDichotomies

/-- The vector of the code with periods `(2, 3)` whose active cells are cell `1` of the first module
and cell `2` of the second is a pattern. -/
example : (Fin.cons (α := fun m : Fin 2 => Fin (![2, 3] m) → ℝ) (Pi.single 1 1 : Fin 2 → ℝ)
    (Fin.cons (Pi.single 2 1 : Fin 3 → ℝ) finZeroElim)) ∈ gridPatterns ![2, 3] :=
  mem_gridPatterns_iff.2 (Fin.forall_fin_two.2 ⟨⟨(1 : Fin 2), rfl⟩, ⟨(2 : Fin 3), rfl⟩⟩)

/-- The vector of the code with periods `(2, 3)` with every entry equal to `1` is not a pattern. -/
example : (fun _ _ => (1 : ℝ) : ∀ m : Fin 2, Fin (![2, 3] m) → ℝ) ∉ gridPatterns ![2, 3] := by
  rw [gridPatterns_def]
  intro h
  have := h.2 0
  norm_num [Finset.card_univ] at this

/-- For every code, the empty set is a realizable dichotomy. -/
example {M : ℕ} (ℓ : Fin M → ℕ) : ∅ ∈ realizableDichotomies ℓ := by
  rw [realizableDichotomies_def]
  exact ⟨0, 0, by ext c; simp⟩

/-- For every code, the set of all patterns is a realizable dichotomy. -/
example {M : ℕ} (ℓ : Fin M → ℕ) : gridPatterns ℓ ∈ realizableDichotomies ℓ := by
  rw [realizableDichotomies_def]
  exact ⟨0, -1, by ext c; simp⟩

/-- The code with periods `(2, 2)` has `4` realizable dichotomies with exactly two patterns. -/
example : {S | S ∈ realizableDichotomies ![2, 2] ∧ S.ncard = 2}.ncard = 4 := by
  rw [ncard_realizableDichotomies_two_active]
  decide

/-- The code with periods `(2, 3)` has `6` patterns and `9` realizable dichotomies with exactly two
patterns. -/
example : (gridPatterns ![2, 3]).ncard = 6 ∧
    {S | S ∈ realizableDichotomies ![2, 3] ∧ S.ncard = 2}.ncard = 9 := by
  rw [ncard_gridPatterns, ncard_realizableDichotomies_two_active]
  decide

/-- The code with periods `(2, 2, 2)` has `12` realizable dichotomies with exactly two patterns. -/
example : {S | S ∈ realizableDichotomies ![2, 2, 2] ∧ S.ncard = 2}.ncard = 12 := by
  rw [ncard_realizableDichotomies_two_active]
  decide

/-- The patterns of the code with periods `(2, 3)` span a space of dimension `4`. -/
example : Module.finrank ℝ (Submodule.span ℝ (gridPatterns ![2, 3])) = 4 := by
  rw [finrank_span_gridPatterns (by norm_num) (by decide)]
  decide

/-- The affine span of the convex hull of the patterns of the code with periods `(2, 2, 2)` has
dimension `3`. -/
example : Module.finrank ℝ
    (affineSpan ℝ (convexHull ℝ (gridPatterns ![2, 2, 2]))).direction = 3 := by
  rw [finrank_direction_affineSpan_convexHull_gridPatterns (by decide)]
  decide

/-- For the code with periods `(2, 3)`, the set of all patterns is cut out by some weights with
threshold `0`. -/
example : ∃ w : ∀ m : Fin 2, Fin (![2, 3] m) → ℝ,
    gridPatterns ![2, 3] = {c | c ∈ gridPatterns ![2, 3] ∧ 0 < ∑ m, ∑ i, w m i * c m i} :=
  exists_zero_threshold_of_mem_realizableDichotomies (by norm_num)
    (by rw [realizableDichotomies_def]; exact ⟨0, -1, by ext c; simp⟩)

/-- The code with periods `(2, 2)` has four distinct patterns that are affinely dependent. -/
example : ∃ p : Fin 2 × Fin 2 → (∀ m : Fin 2, Fin (![2, 2] m) → ℝ), Function.Injective p ∧
    (∀ k, p k ∈ gridPatterns ![2, 2]) ∧ ¬ AffineIndependent ℝ p :=
  not_affineIndependent_gridPatterns (m₁ := 0) (m₂ := 1) (by decide) (by decide) le_rfl le_rfl

end DomainsTest.Biology.Neuroscience.GridCodeDichotomies
