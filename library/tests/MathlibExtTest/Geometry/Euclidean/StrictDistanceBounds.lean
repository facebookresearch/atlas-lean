/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.StrictDistanceBounds

/-!
# Tests for strict bounds on distance matrices

On two vertices in the line, the same strict upper bounds allow infinitely many distance
matrices without an edge, but just one with the edge. The lower endpoints may be `⊥`.
-/

open MathlibExt.Geometry.Rigidity MathlibExt.Geometry.BarJointRigidityWanted

namespace MathlibExtTest.Geometry.Euclidean.StrictDistanceBounds

example : ∃ ρ : Bool → EuclideanSpace ℝ (Fin 1), IsGenericConfiguration ρ ∧
    ((fun q : Bool → EuclideanSpace ℝ (Fin 1) ↦ fun i j ↦ dist (q i) (q j)) ''
      {q | IsEquivalentFramework ⊥ ρ q ∧ ∀ i j, (⊥ : EReal) < dist (q i) (q j) ∧
        (dist (q i) (q j) : EReal) < ((dist (ρ i) (ρ j) + 1 : ℝ) : EReal)}).Infinite := by
  obtain ⟨ρ, hρ⟩ := exists_isGenericConfiguration (V := Bool) 1
  refine ⟨ρ, hρ, fun h ↦ ?_⟩
  have hf := (finite_distanceMatrices_strict_iff ⊥ ρ hρ (fun _ _ ↦ ⊥)
    (fun i j ↦ (dist (ρ i) (ρ j) + 1 : ℝ))
    (fun _ _ ↦ ⟨EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (lt_add_one _)⟩)).mp h
  let q (n : ℕ) (i : Bool) : EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 fun _ ↦ if i then n else 0
  have hd (n : ℕ) : dist (q n true) (q n false) ^ 2 = (n : ℝ) ^ 2 := by
    simp [EuclideanSpace.dist_sq_eq, q]
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ)))
  apply (hf.image fun M ↦ M true false).subset
  rintro _ ⟨n, rfl⟩
  refine ⟨_, ⟨q n, fun _ _ h ↦ False.elim h, rfl⟩, ?_⟩
  exact (pow_left_inj₀ dist_nonneg (Nat.cast_nonneg n) two_ne_zero).mp (hd n)

example (ρ : Bool → EuclideanSpace ℝ (Fin 1)) (hρ : IsGenericConfiguration ρ) :
    ((fun q : Bool → EuclideanSpace ℝ (Fin 1) ↦ fun i j ↦ dist (q i) (q j)) ''
      {q | IsEquivalentFramework ⊤ ρ q ∧ ∀ i j, (⊥ : EReal) < dist (q i) (q j) ∧
        (dist (q i) (q j) : EReal) < ((dist (ρ i) (ρ j) + 1 : ℝ) : EReal)}).Finite := by
  apply (finite_distanceMatrices_strict_iff ⊤ ρ hρ (fun _ _ ↦ ⊥)
    (fun i j ↦ (dist (ρ i) (ρ j) + 1 : ℝ))
    (fun _ _ ↦ ⟨EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (lt_add_one _)⟩)).mpr
  apply (Set.finite_singleton fun i j ↦ dist (ρ i) (ρ j)).subset
  rintro _ ⟨q, hq, rfl⟩
  funext i j
  exact congruent_iff_dist_eq.mp (isGloballyRigid_top ρ q hq) i j

end MathlibExtTest.Geometry.Euclidean.StrictDistanceBounds
