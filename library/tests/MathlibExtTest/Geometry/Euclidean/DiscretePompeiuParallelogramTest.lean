/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.DiscretePompeiuParallelogram

/-! Client and boundary tests for the discrete Pompeiu property. -/

open scoped BigOperators

-- The unit square with base point 1 and edges 1 and I has four distinct vertices.
private theorem translatedUnitSquare (f : ℂ → ℂ)
    (hf : ∀ x u : ℂ, ‖u‖ = 1 →
      f (x + u) + f (x + u * 2) + f (x + u * (1 + Complex.I)) +
        f (x + u * (2 + Complex.I)) = 0) :
    ∀ z : ℂ, f z = 0 := by
  have hpar : (1 : ℂ).re * Complex.I.im - (1 : ℂ).im * Complex.I.re ≠ 0 := by simp
  apply Complex.parallelogram_discrete_pompeiu 1 1 Complex.I hpar f
  simpa only [mul_one, one_add_one_eq_two] using hf

-- The cancellation hypothesis is satisfiable for this square.
private theorem translatedUnitSquareWitness :
    ∃ f : ℂ → ℂ, ∀ x u : ℂ, ‖u‖ = 1 →
      f (x + u) + f (x + u * 2) + f (x + u * (1 + Complex.I)) +
        f (x + u * (2 + Complex.I)) = 0 := by
  exact ⟨fun _ => 0, by simp⟩

-- The identity function cancels on every rotation of a centered square at translation zero.
private theorem rotationsAloneInsufficient :
    ∃ f : ℂ → ℂ, f 1 ≠ 0 ∧ ∀ u : ℂ, ‖u‖ = 1 →
      f (u * (-(1 + Complex.I) / 2)) + f (u * (-(1 + Complex.I) / 2 + 1)) +
        f (u * (-(1 + Complex.I) / 2 + Complex.I)) +
        f (u * (-(1 + Complex.I) / 2 + 1 + Complex.I)) = 0 := by
  refine ⟨id, one_ne_zero, ?_⟩
  intro u _
  dsimp
  ring

-- A zero edge repeats both vertices. Each has multiplicity two in the indexed sum.
private theorem repeatedVerticesChangeTheSum :
    ∃ f : ℂ → ℂ,
      (∑ z ∈ ({0, 0 + 0, 0 + 1, 0 + 0 + 1} : Finset ℂ), f z) ≠
        f 0 + f (0 + 0) + f (0 + 1) + f (0 + 0 + 1) := by
  classical
  refine ⟨fun _ => 1, ?_⟩
  norm_num [Finset.sum_insert]
