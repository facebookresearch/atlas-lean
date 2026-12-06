/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SymmetricGroupRandomWalkShared
import Mathlib.Data.Fintype.Perm

namespace SymmetricGroupRandomWalkSharedTest

open MathlibExt.Probability.SymmetricGroupRandomWalkShared

/-- The walk whose step is always the identity stays put: its transition matrix is the identity
matrix. -/
example {G : Type*} [Group G] [DecidableEq G] :
    walkMatrix (fun g : G => if g = 1 then (1 : ℝ) else 0) = 1 := by
  ext x y
  simp [walkMatrix, Matrix.one_apply, inv_mul_eq_one]

/-- On one point every pair gives the identity permutation, which therefore has probability `1`. -/
example (f : Fin 1 × Fin 1 → Equiv.Perm (Fin 1)) : pairStepLaw f 1 = 1 := by
  have hf : ∀ ij, f ij = 1 := fun _ => Subsingleton.elim _ _
  simp [pairStepLaw, hf]

/-- The walk on the trivial group is already uniform. -/
example (μ : Unit → ℝ) (t : ℕ) (hμ : μ () = 1) : walkDistToUniform μ t = 0 := by
  have hP : walkMatrix μ = 1 := by
    ext x y
    simp [walkMatrix, hμ]
  simp [walkDistToUniform, hP, MathlibExt.Probability.MarkovMixing.tvDist]

end SymmetricGroupRandomWalkSharedTest

namespace MathlibExtTest.SymmetricGroupRandomWalkShared

open MathlibExt.Probability.SymmetricGroupRandomWalkShared
open MathlibExt.Probability.MarkovMixing

/-- At `n = 0` there are no pairs, so `pairStepLaw` is identically zero. -/
private theorem test_pair_zero (f : Fin 0 × Fin 0 → Equiv.Perm (Fin 0))
    (σ : Equiv.Perm (Fin 0)) : pairStepLaw f σ = 0 := by
  have hempty : (Finset.univ : Finset (Fin 0 × Fin 0)) = ∅ := by simp
  unfold pairStepLaw
  rw [hempty]
  simp

#print axioms test_pair_zero

/-- Swap map on two positions: identity mass is one half. -/
private theorem test_pair_two_id :
    pairStepLaw (fun ij : Fin 2 × Fin 2 => Equiv.swap ij.1 ij.2) 1 = 1 / 2 := by
  have hcard :
      (Finset.univ.filter
        (fun ij : Fin 2 × Fin 2 => Equiv.swap ij.1 ij.2 = 1)).card = 2 := by
    decide
  unfold pairStepLaw
  simp only [hcard]
  norm_num

#print axioms test_pair_two_id

/-- Swap map on two positions: swap mass is one half. -/
private theorem test_pair_two_swap :
    pairStepLaw (fun ij : Fin 2 × Fin 2 => Equiv.swap ij.1 ij.2)
      (Equiv.swap (0 : Fin 2) 1) = 1 / 2 := by
  have hcard :
      (Finset.univ.filter
        (fun ij : Fin 2 × Fin 2 =>
          Equiv.swap ij.1 ij.2 = Equiv.swap (0 : Fin 2) 1)).card = 2 := by
    decide
  unfold pairStepLaw
  simp only [hcard]
  norm_num

#print axioms test_pair_two_swap

/-- `walkMatrix` uses `x⁻¹ * y` for general inputs. -/
private theorem test_walk_rfl {G : Type*} [Group G] (μ : G → ℝ) (x y : G) :
    walkMatrix μ x y = μ (x⁻¹ * y) := rfl

#print axioms test_walk_rfl

/-- A 3-cycle `x` and a transposition `y`: the point mass at `x⁻¹ * y` gives the entry `1`, and the
point mass at `x * y⁻¹`, the left-multiplication convention, gives `0`, so the test tells the two
conventions apart (they agree when `x` is an involution). -/
private theorem test_walk_noncomm :
    walkMatrix
        (fun σ : Equiv.Perm (Fin 3) =>
          if σ = (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)⁻¹ * Equiv.swap (0 : Fin 3) 1
          then (1 : ℝ) else 0)
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) (Equiv.swap (0 : Fin 3) 1) = 1 ∧
      walkMatrix
        (fun σ : Equiv.Perm (Fin 3) =>
          if σ = Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 * (Equiv.swap (0 : Fin 3) 1)⁻¹
          then (1 : ℝ) else 0)
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) (Equiv.swap (0 : Fin 3) 1) = 0 := by
  have h : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)⁻¹ * Equiv.swap (0 : Fin 3) 1 ≠
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 * (Equiv.swap (0 : Fin 3) 1)⁻¹ := by
    decide
  constructor
  · simp [walkMatrix]
  · simp only [walkMatrix, h, ↓reduceIte]

#print axioms test_walk_noncomm

/-- At zero steps the walk is the identity row, for any step law. -/
private theorem test_dist_zero_generic {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (μ : G → ℝ) :
    walkDistToUniform μ 0 =
      tvDist (fun y => (1 : Matrix G G ℝ) 1 y)
        (fun _ => 1 / (Fintype.card G : ℝ)) := by
  unfold walkDistToUniform
  rw [pow_zero]

#print axioms test_dist_zero_generic

/-- Zero-step distance from uniform on a two-element group is one half. -/
private theorem test_dist_zero_two (μ : Equiv.Perm (Fin 2) → ℝ) :
    walkDistToUniform μ 0 = 1 / 2 := by
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
  have huniv :
      (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
        {1, Equiv.swap (0 : Fin 2) 1} := by
    decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap (0 : Fin 2) 1 := by decide
  have hcardR : (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) = (2 : ℝ) := by
    simp [hcard]
  unfold walkDistToUniform tvDist
  simp only [pow_zero, hcardR]
  rw [huniv]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp [hne]
  norm_num

#print axioms test_dist_zero_two

end MathlibExtTest.SymmetricGroupRandomWalkShared
