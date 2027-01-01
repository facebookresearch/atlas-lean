/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.BraidMonoid

/-! # Tests for the monoid of positive braids -/

open Relation CoxeterMatrix CoxeterMatrix.ArtinMonoid

/-- Boundary case: with one strand, the full twist is trivial. -/
example : fullTwist 0 = 1 := by simp [fullTwist]

/-- With two strands, the full twist is the square of the generator. -/
example : fullTwist 1 = of (CoxeterMatrix.A 1) 0 ^ 2 := by simp [fullTwist]

/-- With three strands, the full twist is `(σ₀ σ₁) ^ 3`. -/
example : fullTwist 2 = (of (CoxeterMatrix.A 2) 0 * of (CoxeterMatrix.A 2) 1) ^ 3 := by
  simp [fullTwist]

/-- The full twist on `m + 1` strands has `m (m + 1)` crossings. -/
example (m : ℕ) : length (fullTwist m) = m * (m + 1) := by
  have hpow (x : (CoxeterMatrix.A m).ArtinMonoid) (k : ℕ) : length (x ^ k) = k * length x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, length_mul, ih]; ring
  have h : List.ofFn (of (CoxeterMatrix.A m)) = (List.finRange m).map (of _) :=
    List.ofFn_eq_map
  rw [fullTwist, hpow, h, length_prod_map_of, List.length_finRange, mul_comm]

/-- The reduction lemma for adjacent generators: `σ₀ x = σ₁ y` has no solution with `x = 1`. -/
private theorem of_zero_ne (y : (CoxeterMatrix.A 2).ArtinMonoid) :
    of (CoxeterMatrix.A 2) 0 ≠ of (CoxeterMatrix.A 2) 1 * y := by
  intro h
  rcases garside_reduction (x := 1) (by simpa using h) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, z, h, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · have := congrArg length h
    simp only [length_one, length_mul, length_of] at this
    omega

/-- The generators of the braid group on three strands are different. -/
example : ArtinGroup.of (CoxeterMatrix.A 2) 0 ≠ ArtinGroup.of (CoxeterMatrix.A 2) 1 := by
  intro h
  exact of_zero_ne 1 (toArtinGroup_A_injective 2 (by simpa using h))

/-- The least common multiple of `σ₀` and `σ₁` divides their common multiple `σ₀ σ₁ σ₀`. -/
example : ∃ z, of (CoxeterMatrix.A 2) 0 ∣ z ∧ of (CoxeterMatrix.A 2) 1 ∣ z ∧
    z ∣ of (CoxeterMatrix.A 2) 0 * of (CoxeterMatrix.A 2) 1 * of (CoxeterMatrix.A 2) 0 := by
  obtain ⟨z, h₀, h₁, h⟩ := exists_lcm_A (of (CoxeterMatrix.A 2) 0) (of (CoxeterMatrix.A 2) 1)
  refine ⟨z, h₀, h₁, h _ ⟨_, mul_assoc _ _ _⟩ ?_⟩
  rw [of_mul_of_mul_of_A (by decide)]
  exact ⟨_, mul_assoc _ _ _⟩

/-- Conjugate positive braids have the same length, by the criterion for conjugacy. -/
private theorem length_eq_of_isConj {m : ℕ} {x y : (CoxeterMatrix.A m).ArtinMonoid}
    (h : IsConj (toArtinGroup _ x) (toArtinGroup _ y)) : length x = length y := by
  have key : ∀ a b : (CoxeterMatrix.A m).ArtinMonoid,
      EqvGen (fun a b => ∃ c d, a = c * d ∧ b = d * c) a b → length a = length b := by
    intro a b h
    induction h with
    | rel a b h => obtain ⟨c, d, rfl, rfl⟩ := h; simp [add_comm]
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  simpa using key _ _ ((isConj_toArtinGroup_A_iff x y).1 h)

/-- A generator is not conjugate to its square. -/
example {m : ℕ} (i : Fin m) : ¬ IsConj (ArtinGroup.of (CoxeterMatrix.A m) i)
    (ArtinGroup.of (CoxeterMatrix.A m) i ^ 2) := by
  intro h
  have := length_eq_of_isConj (x := of _ i) (y := of _ i ^ 2) (by simpa using h)
  simp [pow_two] at this
