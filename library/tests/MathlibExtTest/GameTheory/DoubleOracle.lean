/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.DoubleOracle
public import MathlibExt.GameTheory.SupportEnumeration

/-!
# Double oracle: tests

* The ladder game on the strategies `0, 1, 2`: every exact run from `{0}` reaches all three
  strategies after two steps, and its stopping test fails at the first two steps.
* Matching pennies from one pure strategy each: the stopping test fails at the first step, since
  the column best response to the first row is the second column, and every run passes the test
  within two steps, also a run that adds every strategy at once.
-/

public section

namespace MathlibExtTest.GameTheory.DoubleOracle

open Matrix Convexity Finset MathlibExt.GameTheory.DoubleOracle
open MathlibExt.GameTheory.SupportEnumeration (realMatrix matchingPenniesA)

-- The ladder game on three strategies: two steps, and every strategy is visited.
example (X Y : ℕ → Finset (Fin 3)) (p q : ℕ → StdSimplex ℝ (Fin 3)) (a b : ℕ → Fin 3)
    (hX0 : X 0 = {0}) (hY0 : Y 0 = {0})
    (heq : ∀ k, IsRestrictedEquilibrium (ladderGame 2) (X k) (Y k) (p k) (q k))
    (ha : ∀ k i, (ladderGame 2 *ᵥ (q k).weights) i ≤ (ladderGame 2 *ᵥ (q k).weights) (a k))
    (hb : ∀ k j, ((p k).weights ᵥ* ladderGame 2) (b k) ≤ ((p k).weights ᵥ* ladderGame 2) j)
    (hX : ∀ k, X (k + 1) = insert (a k) (X k)) (hY : ∀ k, Y (k + 1) = insert (b k) (Y k)) :
    X 2 = univ ∧ Y 2 = univ ∧ a 0 ∉ X 0 ∧ a 1 ∉ X 1 := by
  obtain ⟨hsets, hnew⟩ := (double_oracle_ladder 2).2.2 X Y p q a b hX0 hY0 heq ha hb hX hY
  obtain ⟨hX2, hY2⟩ := hsets 2 le_rfl
  have hall : (univ.filter fun i : Fin 3 ↦ (i : ℕ) ≤ 2) = univ := by decide
  exact ⟨hX2.trans hall, hY2.trans hall, (hnew 0 (by norm_num)).1, (hnew 1 (by norm_num)).1⟩

/-- Matching pennies, with real payoffs. -/
noncomputable def pennies : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (realMatrix matchingPenniesA)

-- Matching pennies from one pure strategy each: the first test fails, and some test within two
-- steps succeeds.
example (X Y : ℕ → Finset (Fin 2)) (p q : ℕ → StdSimplex ℝ (Fin 2)) (a b : ℕ → Fin 2)
    (hX0 : X 0 = {0}) (hY0 : Y 0 = {0})
    (heq : ∀ k, IsRestrictedEquilibrium pennies (X k) (Y k) (p k) (q k))
    (ha : ∀ k i, (pennies *ᵥ (q k).weights) i ≤ (pennies *ᵥ (q k).weights) (a k))
    (hb : ∀ k j, ((p k).weights ᵥ* pennies) (b k) ≤ ((p k).weights ᵥ* pennies) j)
    (hX : ∀ k, insert (a k) (X k) ⊆ X (k + 1)) (hY : ∀ k, insert (b k) (Y k) ⊆ Y (k + 1)) :
    b 0 ∉ Y 0 ∧ ∃ k ≤ 2, a k ∈ X k ∧ b k ∈ Y k := by
  refine ⟨?_, ?_⟩
  · -- the first row strategy is pure, and the second column is its only best response
    have hp1 : (p 0).weights 1 = 0 := (heq 0).1 1 (by rw [hX0]; decide)
    have hp0 : (p 0).weights 0 = 1 := by
      have := StdSimplex.total_of_fintype (p 0)
      rw [Fin.sum_univ_two, hp1, add_zero] at this
      exact this
    have hrow : ∀ j, ((p 0).weights ᵥ* pennies) j = pennies 0 j := fun j ↦ by
      simp [vecMul, dotProduct, Fin.sum_univ_two, hp0, hp1]
    have h := hb 0 1
    rw [hrow, hrow] at h
    rw [hY0, Finset.mem_singleton]
    intro h0
    rw [h0] at h
    simp [pennies, realMatrix, matchingPenniesA] at h
    norm_num at h
  · obtain ⟨k, hk, hak, hbk, -⟩ := (double_oracle pennies).2.2 X Y p q a b heq ha hb hX hY
    refine ⟨k, ?_, hak, hbk⟩
    rw [hX0, hY0] at hk
    simpa using hk

-- A run that adds every strategy at once, `X_{k+1} = Y_{k+1} = univ`, also passes the test within
-- two steps.
example (X Y : ℕ → Finset (Fin 2)) (p q : ℕ → StdSimplex ℝ (Fin 2)) (a b : ℕ → Fin 2)
    (hX0 : X 0 = {0}) (hY0 : Y 0 = {0}) (hXu : ∀ k, X (k + 1) = univ)
    (hYu : ∀ k, Y (k + 1) = univ)
    (heq : ∀ k, IsRestrictedEquilibrium pennies (X k) (Y k) (p k) (q k))
    (ha : ∀ k i, (pennies *ᵥ (q k).weights) i ≤ (pennies *ᵥ (q k).weights) (a k))
    (hb : ∀ k j, ((p k).weights ᵥ* pennies) (b k) ≤ ((p k).weights ᵥ* pennies) j) :
    ∃ k ≤ 2, a k ∈ X k ∧ b k ∈ Y k := by
  obtain ⟨k, hk, hak, hbk, -⟩ := (double_oracle pennies).2.2 X Y p q a b heq ha hb
    (fun k ↦ by rw [hXu]; exact Finset.subset_univ _)
    (fun k ↦ by rw [hYu]; exact Finset.subset_univ _)
  refine ⟨k, ?_, hak, hbk⟩
  rw [hX0, hY0] at hk
  simpa using hk

end MathlibExtTest.GameTheory.DoubleOracle
