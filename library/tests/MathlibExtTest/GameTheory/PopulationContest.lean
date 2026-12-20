/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PopulationContest
import Mathlib.Tactic

/-! Tests for `MathlibExt.GameTheory.PopulationContest`:

* **a contest without advantages**: with `adv = 0` on the positive reals, every profile is a
  Nash equilibrium and every positive real is an equilibrium strategy, so the hypotheses of the
  characterization are satisfiable with `W = ⊤`;
* **sums**: the sum of the equilibrium strategies `1` and `2` of that contest is one;
* **the pooled population** of the other players and its invariance under a deviation;
* **a contest with a nonzero advantage**: on pairs `x = (x.1, x.2)` with `0 ≤ x.2 ≤ x.1` and
  `0 < x.1`, with mass `x.1 + x.2` and the alternating advantage `x.2 * y.1 - x.1 * y.2` (the
  discrete competitive-ability game with two abilities), the unbeatable populations are those
  with `x.1 = x.2`: `(2, 2)` is an equilibrium strategy, `(2, 1)` is not, and `((1, 1), (3, 3))`
  is a Nash equilibrium. -/

namespace MathlibExtTest.GameTheory.PopulationContest

open MathlibExt.GameTheory MathlibExt.GameTheory.PopulationContest

private instance : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩

private lemma ioi_add : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), x + y ∈ Set.Ioi 0 :=
  fun _ hx _ hy ↦ add_pos hx hy

private lemma ioi_mass : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < (LinearMap.id : ℝ →ₗ[ℝ] ℝ) x :=
  fun _ hx ↦ hx

private lemma zero_adv : (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).IsAlt := fun _ ↦ rfl

private lemma zero_unbeatable : ∀ O ∈ Set.Ioi (0 : ℝ),
    IsUnbeatable (Set.Ioi 0) (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) O ↔ O ∈ (⊤ : Submodule ℝ ℝ) :=
  fun _ _ ↦ ⟨fun _ ↦ Submodule.mem_top, fun _ _ _ ↦ le_rfl⟩

/-- Without advantages, every profile of three players is a Nash equilibrium. -/
example (σ : Fin 3 → Set.Ioi (0 : ℝ)) :
    (game (Set.Ioi 0) LinearMap.id (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 3).IsNash σ :=
  (isNash_iff_forall_mem ioi_add ioi_mass zero_adv ⊤ zero_unbeatable (by norm_num) σ).mpr
    fun _ ↦ Submodule.mem_top

/-- Without advantages, `5` is an equilibrium strategy of the two-player game. -/
example : IsEquilibriumStrategy (Set.Ioi (0 : ℝ)) LinearMap.id (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 2 5 :=
  (isEquilibriumStrategy_iff ioi_add ioi_mass zero_adv ⊤ zero_unbeatable le_rfl 5).mpr
    ⟨by norm_num, Submodule.mem_top⟩

/-- Without advantages, `0` is no equilibrium strategy: it is not admissible. -/
example : ¬ IsEquilibriumStrategy (Set.Ioi (0 : ℝ)) LinearMap.id (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 2 0 :=
  fun h ↦ lt_irrefl (0 : ℝ)
    ((isEquilibriumStrategy_iff ioi_add ioi_mass zero_adv ⊤ zero_unbeatable le_rfl 0).mp h).1

/-- The sum of the equilibrium strategies `1` and `2` is an equilibrium strategy. -/
example : IsEquilibriumStrategy (Set.Ioi (0 : ℝ)) LinearMap.id (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 2
    (∑ i ∈ ({1, 2} : Finset ℕ), (i : ℝ)) := by
  refine IsEquilibriumStrategy.sum ioi_add ioi_mass zero_adv ⊤ zero_unbeatable le_rfl
    ⟨1, by simp⟩ fun i hi ↦ ?_
  refine (isEquilibriumStrategy_iff ioi_add ioi_mass zero_adv ⊤ zero_unbeatable le_rfl _).mpr
    ⟨?_, Submodule.mem_top⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> norm_num

/-- The pooled population of the players other than `0` in the profile `(1, 2, 4)`. -/
example : others (![1, 2, 4] : Fin 3 → ℝ) 0 = 6 := by
  simp [others, Finset.sum_erase_eq_sub, Fin.sum_univ_three]
  norm_num

/-- A player's deviation does not change the pooled population of the others. -/
example (σ : Fin 3 → ℝ) (x : ℝ) : others (Function.update σ 1 x) 1 = others σ 1 :=
  Finset.sum_congr rfl fun _ hℓ ↦ Function.update_of_ne (Finset.ne_of_mem_erase hℓ) _ _

/-! ### A contest with a nonzero alternating advantage -/

private def pairs : Set (ℝ × ℝ) := {x | 0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ 0 < x.1}

private instance : Nonempty pairs := ⟨⟨(1, 1), by simp [pairs]⟩⟩

private def pairMass : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ

private def pairAdv : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ x.2 * y.1 - x.1 * y.2)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

private def diagonal : Submodule ℝ (ℝ × ℝ) :=
  LinearMap.ker (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ)

private lemma pairAdv_apply (x y : ℝ × ℝ) : pairAdv x y = x.2 * y.1 - x.1 * y.2 := rfl

private lemma mem_diagonal {x : ℝ × ℝ} : x ∈ diagonal ↔ x.1 = x.2 := by
  simp [diagonal, sub_eq_zero]

private lemma pairs_add : ∀ x ∈ pairs, ∀ y ∈ pairs, x + y ∈ pairs := by
  rintro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩
  exact ⟨by simp only [Prod.snd_add]; linarith, by simp only [Prod.fst_add, Prod.snd_add]; linarith,
    by simp only [Prod.fst_add]; linarith⟩

private lemma pairs_mass : ∀ x ∈ pairs, 0 < pairMass x := by
  rintro x ⟨hx0, -, hx2⟩
  simp only [pairMass, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  linarith

private lemma pairAdv_isAlt : pairAdv.IsAlt := fun x ↦ by rw [pairAdv_apply]; ring

private lemma pairs_unbeatable :
    ∀ O ∈ pairs, IsUnbeatable pairs pairAdv O ↔ O ∈ diagonal := by
  rintro O ⟨hO0, hO1, -⟩
  rw [mem_diagonal]
  constructor
  · intro h
    have := h (1, 1) ⟨zero_le_one, le_rfl, one_pos⟩
    rw [pairAdv_apply] at this
    simp only [one_mul] at this
    linarith
  · intro h x ⟨_, hx1, _⟩
    rw [pairAdv_apply, h]
    nlinarith

/-- With the nonzero advantage, `(2, 2)` is an equilibrium strategy of the two-player game. -/
example : IsEquilibriumStrategy pairs pairMass pairAdv 2 (2, 2) :=
  (isEquilibriumStrategy_iff pairs_add pairs_mass pairAdv_isAlt diagonal pairs_unbeatable le_rfl
    _).mpr ⟨by norm_num [pairs], mem_diagonal.mpr rfl⟩

/-- With the nonzero advantage, `(2, 1)` is admissible but no equilibrium strategy: `(1, 1)` beats
it. -/
example : (2, 1) ∈ pairs ∧ ¬ IsEquilibriumStrategy pairs pairMass pairAdv 2 (2, 1) := by
  refine ⟨by norm_num [pairs], fun h ↦ ?_⟩
  have := mem_diagonal.mp ((isEquilibriumStrategy_iff pairs_add pairs_mass pairAdv_isAlt diagonal
    pairs_unbeatable le_rfl _).mp h).2
  norm_num at this

/-- With the nonzero advantage, the profile `((1, 1), (3, 3))` is a Nash equilibrium. -/
example : (game pairs pairMass pairAdv 2).IsNash
    ![⟨(1, 1), by norm_num [pairs]⟩, ⟨(3, 3), by norm_num [pairs]⟩] := by
  refine (isNash_iff_forall_mem pairs_add pairs_mass pairAdv_isAlt diagonal pairs_unbeatable
    le_rfl _).mpr fun k ↦ ?_
  fin_cases k <;> exact mem_diagonal.mpr rfl

end MathlibExtTest.GameTheory.PopulationContest
