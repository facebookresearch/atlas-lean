/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.AaronsonAmbainis

/-!
# Tests for the Aaronson-Ambainis conjecture

Two corollaries of `Cslib.AaronsonAmbainisWanted.aaronson_ambainis_influence_conjecture`: for a
degree bound `d ≥ 1` and a variance bound `ε > 0`, one `δ > 0` bounds from below the largest
influence of every `[0, 1]`-valued function of degree at most `d` and variance at least `ε`, in
every dimension; and a function of positive variance has a coordinate of positive influence. Both
are applied to the dictator `x ↦ 1_{x₀}`, which has degree `1` and variance `1/4` in every
dimension `n + 1`.
-/

namespace MathlibExtTest.TheoryOfComputation.AaronsonAmbainis

open BooleanCube Cslib.AaronsonAmbainisWanted
open scoped BigOperators

/-- The dictator of the first coordinate, with values in `{0, 1}`. -/
private noncomputable def dictator (n : ℕ) (x : BoolCube (n + 1)) : ℝ := if x 0 then 1 else 0

private theorem dictator_eq (n : ℕ) (x : BoolCube (n + 1)) :
    dictator n x = (1 + cubeChi (n + 1) {0} x) / 2 := by
  rw [cubeChi_singleton]
  cases h : x 0 <;> simp [dictator, h]

private theorem dictator_mem (n : ℕ) (x : BoolCube (n + 1)) :
    dictator n x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold dictator
  split_ifs <;> norm_num

private theorem dictator_degree (n : ℕ) : MultilinearDegreeLE (n + 1) (dictator n) 1 := by
  intro S hS
  have hS0 : S ≠ ∅ := by
    rintro rfl
    simp at hS
  have hS1 : ({0} : Finset (Fin (n + 1))) ≠ S := by
    rintro rfl
    simp at hS
  have : dictator n = fun x => (1 / 2 : ℝ) * (fun _ => (1 : ℝ)) x +
      (1 / 2 : ℝ) * cubeChi (n + 1) {0} x := by
    funext x
    rw [dictator_eq]
    ring
  rw [this, boolFourierCoeff_add, boolFourierCoeff_const_mul, boolFourierCoeff_const_mul,
    boolFourierCoeff_const, boolFourierCoeff_cubeChi]
  simp [hS0, hS1]

private theorem dictator_variance (n : ℕ) : boolVariance (dictator n) = 1 / 4 := by
  have hflip : ∀ x : BoolCube (n + 1), dictator n (flipCoord x 0) = 1 - dictator n x := by
    intro x
    unfold dictator
    cases h : x 0 <;> simp [h]
  have hsum : ∑ x, dictator n x = 2 ^ n := by
    have h1 := sum_comp_flipCoord (dictator n) 0
    simp only [hflip, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_boolCube] at h1
    have h2 : ((2 : ℕ) ^ (n + 1) : ℕ) • (1 : ℝ) = 2 * 2 ^ n := by
      simp only [nsmul_eq_mul, mul_one]
      push_cast
      ring
    rw [h2] at h1
    linarith
  have hmean : 𝔼 y, dictator n y = 1 / 2 := by
    rw [expect_eq_sum_div_two_pow, hsum, pow_succ]
    field_simp
  rw [boolVariance, hmean]
  have hsq : ∀ x : BoolCube (n + 1), (dictator n x - 1 / 2) ^ 2 = 1 / 4 := by
    intro x
    unfold dictator
    split_ifs <;> norm_num
  simp only [hsq]
  rw [Finset.expect_const Finset.univ_nonempty]

/-- **Uniform lower bound.** For every degree bound `d ≥ 1` and variance bound `ε > 0` there is
a `δ > 0`, independent of the dimension, such that every `[0, 1]`-valued function of degree at
most `d` and variance at least `ε` has a coordinate of influence at least `δ`. -/
private theorem exists_uniform_influence_bound (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ), 0 < n → ∀ p : BoolCube n → ℝ,
      (∀ x, p x ∈ Set.Icc (0 : ℝ) 1) → MultilinearDegreeLE n p d → ε ≤ boolVariance p →
        ∃ i : Fin n, δ ≤ boolInfluence p i := by
  obtain ⟨c, C, hc, hC, h⟩ := aaronson_ambainis_influence_conjecture
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨c * (ε / d) ^ C, by positivity, fun n hn p hp hdeg hV => ?_⟩
  obtain ⟨i, hi⟩ := h d hd n hn p hp hdeg
  refine ⟨i, le_trans ?_ hi⟩
  gcongr
  exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hV hd'.le) hC.le

/-- **Positive influence.** A `[0, 1]`-valued function of degree at most `d ≥ 1` with positive
variance has a coordinate of positive influence. -/
private theorem exists_pos_influence {n d : ℕ} (hd : 1 ≤ d) (hn : 0 < n) (p : BoolCube n → ℝ)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (hdeg : MultilinearDegreeLE n p d)
    (hV : 0 < boolVariance p) : ∃ i : Fin n, 0 < boolInfluence p i := by
  obtain ⟨δ, hδ, h⟩ := exists_uniform_influence_bound d hd (boolVariance p) hV
  obtain ⟨i, hi⟩ := h n hn p hp hdeg le_rfl
  exact ⟨i, hδ.trans_le hi⟩

/-- The dictators of all dimensions share one positive lower bound on their largest influence. -/
example : ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∃ i : Fin (n + 1), δ ≤ boolInfluence (dictator n) i := by
  obtain ⟨δ, hδ, h⟩ := exists_uniform_influence_bound 1 le_rfl (1 / 4) (by norm_num)
  exact ⟨δ, hδ, fun n => h (n + 1) n.succ_pos (dictator n) (dictator_mem n)
    (dictator_degree n) (dictator_variance n).ge⟩

/-- The dictator of the first of three coordinates has a coordinate of positive influence. -/
example : ∃ i : Fin 3, 0 < boolInfluence (dictator 2) i :=
  exists_pos_influence le_rfl (by norm_num) (dictator 2) (dictator_mem 2) (dictator_degree 2)
    (by rw [dictator_variance]; norm_num)

end MathlibExtTest.TheoryOfComputation.AaronsonAmbainis
