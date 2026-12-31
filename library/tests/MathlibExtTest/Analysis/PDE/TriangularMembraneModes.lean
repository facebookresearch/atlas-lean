/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.PDE.TriangularMembraneModes

/-! # Tests for triangular membrane eigenmodes -/

open Real MathlibExt.Analysis.PDE.TriangularMembraneModes

-- Check exact Dirichlet mode (p = 1, q = 2): PDE, boundary values, diagonal vanishing, and
-- existence of a nonzero interior point.
example :
    let u (x y : ℝ) := sin (1 * x) * sin (2 * y) - sin (2 * x) * sin (1 * y)
    (∀ x y : ℝ, 0 < y → y < x → x < π →
      ∃ a b : ℝ, HasDerivAt (deriv fun s => u s y) a x ∧
        HasDerivAt (deriv (u x)) b y ∧ -(a + b) = 5 * u x y) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) π, u r 0 = 0 ∧ u π r = 0) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) π, u r r = 0) ∧
    (∃ x y : ℝ, 0 < y ∧ y < x ∧ x < π ∧ u x y ≠ 0) := by
  have h := (triangularMembrane_modes false).1 1 2 (by norm_num)
  dsimp only at h
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat] at h
  have h5 : (1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 = 5 := by norm_num
  rw [h5] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩

-- Check exact Neumann diagonal mode (p = 1, q = 1): eigenvalue 2, zero normal derivative on
-- x = y, and nonzero interior witness.
example :
    let u (x y : ℝ) := sin (1 * x) * sin (1 * y) + sin (1 * x) * sin (1 * y)
    (∀ x y : ℝ, 0 < y → y < x → x < π →
      ∃ a b : ℝ, HasDerivAt (deriv fun s => u s y) a x ∧
        HasDerivAt (deriv (u x)) b y ∧ -(a + b) = 2 * u x y) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) π, u r 0 = 0 ∧ u π r = 0) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) π, HasDerivAt (fun t => u (r - t / √2) (r + t / √2)) 0 0) ∧
    (∃ x y : ℝ, 0 < y ∧ y < x ∧ x < π ∧ u x y ≠ 0) := by
  have h := (triangularMembrane_modes true).1 1 1 (by norm_num)
  dsimp only at h
  simp only [↓reduceIte, Nat.cast_one] at h
  have h2 : (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 2 := by norm_num
  rw [h2] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩

-- Check degenerate eigenvalue linear combination for Neumann modes (1, 7) and (5, 5), both
-- having eigenvalue 50 = 1² + 7² = 5² + 5².
example (c₁ c₂ : ℝ) :
    let mode (p q : ℕ) (x y : ℝ) := sin (p * x) * sin (q * y) + sin (q * x) * sin (p * y)
    let u (x y : ℝ) := c₁ * mode 1 7 x y + c₂ * mode 5 5 x y
    (∀ x y : ℝ, 0 < y → y < x → x < π →
      ∃ a b : ℝ, HasDerivAt (deriv fun s => u s y) a x ∧
        HasDerivAt (deriv (u x)) b y ∧ -(a + b) = 50 * u x y) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) π, u r 0 = 0 ∧ u π r = 0) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) π,
      HasDerivAt (fun t => u (r - t / √2) (r + t / √2)) 0 0) := by
  let s : Finset (ℕ × ℕ) := {(1, 7), (5, 5)}
  let c : ℕ × ℕ → ℝ := fun i => if i = (1, 7) then c₁ else c₂
  have h := (triangularMembrane_modes true).2 50 s c (by
    intro i hi
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num)
  have hne : ((1, 7) : ℕ × ℕ) ≠ (5, 5) := by decide
  have hu (x y : ℝ) : ∑ i ∈ s, c i *
      (sin (i.1 * x) * sin (i.2 * y) + sin (i.2 * x) * sin (i.1 * y)) =
      c₁ * (sin (1 * x) * sin (7 * y) + sin (7 * x) * sin (1 * y)) +
        c₂ * (sin (5 * x) * sin (5 * y) + sin (5 * x) * sin (5 * y)) := by
    simp [s, c, Finset.sum_pair hne]
  dsimp only at h ⊢
  simp only [↓reduceIte, Nat.cast_one, Nat.cast_ofNat, hu] at h ⊢
  exact h

-- Check direct evaluation of Dirichlet mode (1, 2) at (π/2, π/4) gives 1.
example : sin (1 * (π / 2)) * sin (2 * (π / 4)) -
    sin (2 * (π / 2)) * sin (1 * (π / 4)) = 1 := by
  have h1 : (1 : ℝ) * (π / 2) = π / 2 := by ring
  have h2 : (2 : ℝ) * (π / 4) = π / 2 := by ring
  have h3 : (2 : ℝ) * (π / 2) = π := by ring
  rw [h1, h2, h3, Real.sin_pi_div_two, Real.sin_pi]
  ring
