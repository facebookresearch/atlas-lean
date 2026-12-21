/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.FriedrichsSymmetricHyperbolic
import Mathlib.Algebra.Order.Star.Real

/-!
# Tests for Friedrichs symmetric hyperbolic first-order systems

* Identity coefficients `Aʲ = I` and `A⁰ = I` satisfy both predicates of `symmetricHyperbolic`,
  the second with `θ = 1/2`.
* A non-symmetric flux matrix breaks the first predicate, and the time coefficient `A⁰ = 0`
  breaks the second, as no `θ > 0` has `-θI` positive semidefinite.
* For `T < 0` the strip `[0, T]` is empty and the general predicates hold for any coefficients:
  data that `symmetricHyperbolic`, which needs `0 < T`, cannot take.
-/

@[expose] public section

open MathlibExt.Analysis.PDE.FriedrichsSymmetricHyperbolicWanted

namespace MathlibExtTest.Analysis.PDE.FriedrichsSymmetricHyperbolic

/-- Identity coefficients `Aʲ = I` and `A⁰ = I` satisfy both predicates of
`symmetricHyperbolic`; the second holds with `θ = 1/2`, as `I - I/2 = I/2`. -/
example (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (T : ℝ) (hT : 0 < T) :
    (symmetricHyperbolic n m hn hm T hT (fun _ _ _ => 1) (fun _ _ => 1)).1.1 ∧
      (symmetricHyperbolic n m hn hm T hT (fun _ _ _ => 1) (fun _ _ => 1)).1.2 := by
  have half : (1 : Matrix (Fin m) (Fin m) ℝ) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 := by
    module
  refine ⟨(symmetricHyperbolic n m hn hm T hT _ _).2.1.2 fun _ _ _ _ => Matrix.isSymm_one,
    (symmetricHyperbolic n m hn hm T hT _ _).2.2.2 ⟨fun _ _ _ => Matrix.isSymm_one,
      fun _ _ _ _ => Matrix.isSymm_one, 1 / 2, by norm_num, fun _ _ _ => ?_⟩⟩
  rw [half]
  exact Matrix.PosSemidef.one.smul (by norm_num)

/-- A flux matrix with entries `1` above and `0` below the diagonal is not symmetric, so the
system with it is not symmetric hyperbolic. -/
example : ¬ IsSymmetricHyperbolic (n := 1) (m := 2) 1 (fun _ _ _ => !![0, 1; 0, 0]) := fun h =>
  absurd ((h 0 0 0 ⟨le_rfl, zero_le_one⟩).apply 0 1) (by simp)

/-- The time coefficient `A⁰ = 0` fails the uniform positivity: `-θI` has the negative diagonal
entry `-θ` for every `θ > 0`. -/
example : ¬ IsSymmetricHyperbolicWithTimeCoeff (n := 1) (m := 1) 1 (fun _ _ _ => 1)
    (fun _ _ => 0) := by
  rintro ⟨-, -, θ, hθ, h⟩
  have := (h 0 0 ⟨le_rfl, zero_le_one⟩).diag_nonneg (i := 0)
  simp at this
  linarith

/-- For `T < 0` the strip `[0, T]` is empty, so any coefficients are symmetric hyperbolic in
both senses, here with `θ = 1`. -/
example (n m : ℕ) (A : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (A₀ : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ) :
    IsSymmetricHyperbolic (-1) A ∧ IsSymmetricHyperbolicWithTimeCoeff (-1) A A₀ := by
  have empty : ∀ t : ℝ, t ∉ Set.Icc 0 (-1) := fun t ht => by
    have := ht.1.trans ht.2
    norm_num at this
  exact ⟨fun _ _ t ht => absurd ht (empty t),
    fun _ t ht => absurd ht (empty t), fun _ _ t ht => absurd ht (empty t),
    1, one_pos, fun _ t ht => absurd ht (empty t)⟩

end MathlibExtTest.Analysis.PDE.FriedrichsSymmetricHyperbolic
