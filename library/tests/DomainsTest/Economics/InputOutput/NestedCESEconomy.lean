/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.InputOutput.NestedCESEconomy
import Mathlib.Tactic

/-!
# Tests for the nested CES production network economy

Two-sector networks in which every unit puts the weight `1/2` on each good.

* With one unit of each good, the material aggregate is `2` for every elasticity of substitution;
  with `c` units of each, it is `2c`.
* With one unit of the first good only, it is `0` for complements (`σ = 1/2`), `1/2` for
  substitutes (`σ = 2`) and `0` for Cobb–Douglas (`σ = 1`).
* For `σ ∈ {1/2, 1, 2}` the material aggregate is at most the sum of the inputs.
* In the economy with productivities one, `α = 1/2`, consumer weights `1/2` and elasticities in
  `{1/2, 1, 2}`, unit prices and wage, outputs `1`, inputs `1/4`, consumption `1/2` and labor `1/2`
  are a competitive equilibrium; examples give it for two Cobb–Douglas units and for a
  complementary and a substitutable unit.
-/

namespace DomainsTest.Economics.InputOutput.NestedCESEconomy

open Domains.Economics.InputOutput.NestedCESEconomy

-- The input weights `1/2` of a two-sector network.
noncomputable abbrev half : Fin 2 → ℝ := fun _ => 1 / 2

-- With one unit of each good, the material aggregate is `2` for every elasticity.
theorem materials_half_one {σ : ℝ} (hσ : 0 < σ) : materials σ half (fun _ => 1) = 2 := by
  unfold materials
  split_ifs with h1 h2
  · simp only [Fin.prod_univ_two]
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  · obtain ⟨-, j, -, hj⟩ := h2
    norm_num at hj
  · have hσ1 : σ - 1 ≠ 0 := sub_ne_zero.2 h1
    have hexp : 1 + -(1 / σ) = (σ - 1) / σ := by
      field_simp
      ring
    have hsum : (1 / 2 : ℝ) ^ (1 / σ) + (1 / 2) ^ (1 / σ) = (2 : ℝ) ^ ((σ - 1) / σ) := by
      rw [← two_mul, one_div (2 : ℝ), Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_one_add' (by norm_num) (by rw [hexp]; exact div_ne_zero hσ1 hσ.ne'), hexp]
    simp only [Fin.sum_univ_two, half, Real.one_rpow, mul_one]
    rw [hsum, ← Real.rpow_mul (by norm_num)]
    have : (σ - 1) / σ * (σ / (σ - 1)) = 1 := by field_simp
    rw [this, Real.rpow_one]

-- With `c > 0` units of each good, the material aggregate is `2c`.
theorem materials_half_const {σ : ℝ} (hσ : 0 < σ) {c : ℝ} (hc : 0 < c) :
    materials σ half (fun _ => c) = 2 * c := by
  have h := materials_smul hσ (fun _ => by norm_num : ∀ j, 0 ≤ half j)
    (by simp) (fun _ => zero_le_one) hc
  simp only [mul_one] at h
  rw [h, materials_half_one hσ, mul_comm]

-- With one unit of the first good only, complements give nothing.
example : materials (1 / 2) half ![1, 0] = 0 := by
  unfold materials
  split_ifs with h1 h2
  · norm_num at h1
  · rfl
  · exact absurd ⟨by norm_num, 1, by norm_num, rfl⟩ h2

-- With one unit of the first good only, substitutes give `1/2`.
example : materials 2 half ![1, 0] = 1 / 2 := by
  unfold materials
  split_ifs with h1 h2
  · norm_num at h1
  · norm_num at h2
  · norm_num [Fin.sum_univ_two, half]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num

-- With one unit of the first good only, Cobb–Douglas gives nothing.
example : materials 1 half ![1, 0] = 0 := by
  simp [materials, Fin.prod_univ_two, half]

-- For `σ ∈ {1/2, 1, 2}`, the material aggregate is at most the sum of the inputs.
theorem materials_half_le {σ : ℝ} (hσ : σ = 1 / 2 ∨ σ = 1 ∨ σ = 2) {x : Fin 2 → ℝ}
    (hx : ∀ j, 0 ≤ x j) : materials σ half x ≤ x 0 + x 1 := by
  have h0 := hx 0
  have h1 := hx 1
  rcases hσ with rfl | rfl | rfl
  · unfold materials
    split_ifs with h2 h3
    · norm_num at h2
    · linarith
    · push Not at h3
      have hx0 : 0 < x 0 := lt_of_le_of_ne h0 (h3 (by norm_num) 0 (by norm_num)).symm
      have hx1 : 0 < x 1 := lt_of_le_of_ne h1 (h3 (by norm_num) 1 (by norm_num)).symm
      norm_num [Fin.sum_univ_two, half, Real.rpow_neg_one]
      rw [inv_le_iff_one_le_mul₀' (by positivity)]
      field_simp
      nlinarith [sq_nonneg (x 0 - x 1)]
  · simp only [materials, ↓reduceIte, Fin.prod_univ_two, half]
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 2) (w₂ := 1 / 2)
      (p₁ := x 0 / (1 / 2)) (p₂ := x 1 / (1 / 2)) (by norm_num) (by norm_num) (by positivity)
      (by positivity) (by norm_num)
    rw [← Real.mul_rpow (by positivity) (by positivity)] at h
    linarith
  · unfold materials
    split_ifs with h2 h3
    · norm_num at h2
    · norm_num at h3
    · norm_num [Fin.sum_univ_two, half]
      rw [← Real.rpow_natCast]
      simp only [← Real.sqrt_eq_rpow, Nat.cast_ofNat]
      rw [Real.rpow_two]
      nlinarith [Real.sq_sqrt h0, Real.sq_sqrt h1, Real.sq_sqrt (show (0 : ℝ) ≤ 2⁻¹ by norm_num),
        sq_nonneg (Real.sqrt (x 0) - Real.sqrt (x 1)), Real.sqrt_nonneg (x 0),
        Real.sqrt_nonneg (x 1), Real.sqrt_nonneg 2⁻¹]

-- The constant of the production functions with `α = 1/2` is `2`.
theorem normalization_half : normalization (1 / 2) = 2 := by
  rw [normalization, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.rpow_add (by norm_num)]
  norm_num

-- The two-sector economy with productivities one, `α = 1/2`, input and consumer weights `1/2`
-- and elasticities `σ`.
noncomputable def twoSector (σ : Fin 2 → ℝ) (hσ : ∀ i, 0 < σ i) : Economy (Fin 2) where
  Z := fun _ => 1
  Z_pos := fun _ => one_pos
  A := fun _ => half
  A_nonneg := fun _ _ => by norm_num
  rowSum_eq_one := fun _ => by simp
  α := 1 / 2
  α_nonneg := by norm_num
  α_lt_one := by norm_num
  σ := σ
  σ_pos := hσ
  β := half
  β_nonneg := fun _ => by norm_num
  sum_β_eq_one := by simp

-- The output is `2 √l √M`, where `M` is the material aggregate.
theorem twoSector_output (σ : Fin 2 → ℝ) (hσ : ∀ i, 0 < σ i) (i : Fin 2) (l : ℝ)
    (x : Fin 2 → ℝ) :
    (twoSector σ hσ).output i l x = 2 * Real.sqrt l * Real.sqrt (materials (σ i) half x) := by
  simp only [Economy.output, twoSector, normalization_half, Real.sqrt_eq_rpow]
  norm_num

-- When the material aggregate is at most the sum of the inputs, the profit at unit prices and wage
-- is at most `0`.
theorem twoSector_profit_le (σ : Fin 2 → ℝ) (hσ : ∀ i, 0 < σ i) (i : Fin 2) {l : ℝ}
    {x : Fin 2 → ℝ} (hl : 0 ≤ l) (hx : ∀ j, 0 ≤ x j) (hM : materials (σ i) half x ≤ x 0 + x 1) :
    (twoSector σ hσ).profit (fun _ => 1) 1 i l x ≤ 0 := by
  have hM0 := materials_nonneg (σ i) (fun _ => by norm_num : ∀ j, 0 ≤ half j) hx
  simp only [Economy.profit, twoSector_output, Fin.sum_univ_two, one_mul]
  nlinarith [sq_nonneg (Real.sqrt l - Real.sqrt (materials (σ i) half x)), Real.sq_sqrt hl,
    Real.sq_sqrt hM0, Real.sqrt_nonneg l, Real.sqrt_nonneg (materials (σ i) half x)]

-- Unit prices and wage, outputs `1`, inputs `1/4`, consumption `1/2` and labor `1/2` are a
-- competitive equilibrium when every elasticity is `1/2`, `1` or `2`.
theorem twoSector_isCompetitiveEquilibrium (σ : Fin 2 → ℝ) (hσ : ∀ i, 0 < σ i)
    (hσ' : ∀ i, σ i = 1 / 2 ∨ σ i = 1 ∨ σ i = 2) :
    (twoSector σ hσ).IsCompetitiveEquilibrium (fun _ => 1) 1 (fun _ => 1) (fun _ _ => 1 / 4)
      (fun _ => 1 / 2) (fun _ => 1 / 2) := by
  have hout : ∀ i, (twoSector σ hσ).output i (1 / 2) (fun _ => 1 / 4) = 1 := by
    intro i
    rw [twoSector_output, materials_half_const (hσ i) (by norm_num),
      show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num, mul_assoc, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hplan : ∀ i, (twoSector σ hσ).profit (fun _ => 1) 1 i (1 / 2) (fun _ => 1 / 4) = 0 := by
    intro i
    simp only [Economy.profit, hout, Fin.sum_univ_two]
    norm_num
  have hprofits : ∑ i, (twoSector σ hσ).profit (fun _ => 1) 1 i ((fun _ => (1 / 2 : ℝ)) i)
      ((fun _ _ => (1 / 4 : ℝ)) i) = 0 := by
    simp only [hplan, Finset.sum_const_zero]
  refine ⟨fun i => ⟨⟨by norm_num, fun _ => by norm_num, fun l' x' hl' hx' => ?_⟩, (hout i).symm⟩,
    ⟨⟨fun _ => by norm_num, ?_⟩, fun C' ⟨hC', hbud⟩ => ?_⟩, fun i => ?_, ?_⟩
  · rw [hplan]
    exact twoSector_profit_le σ hσ i hl' hx' (materials_half_le (hσ' i) hx')
  · rw [hprofits, dotProduct, Fin.sum_univ_two]
    norm_num
  · rw [hprofits, dotProduct, Fin.sum_univ_two] at hbud
    have hC0 := hC' 0
    have hC1 := hC' 1
    simp only [Economy.utility, MathlibExt.Economics.Producer.cobbDouglas, twoSector,
      Fin.prod_univ_two, one_mul, half]
    have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 2) (w₂ := 1 / 2) (p₁ := C' 0)
      (p₂ := C' 1) (by norm_num) (by norm_num) hC0 hC1 (by norm_num)
    rw [← Real.rpow_add (by norm_num)]
    norm_num at hbud ⊢
    linarith
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]

-- Two Cobb–Douglas units.
example : (twoSector (fun _ => 1) fun _ => one_pos).IsCompetitiveEquilibrium (fun _ => 1) 1
    (fun _ => 1) (fun _ _ => 1 / 4) (fun _ => 1 / 2) (fun _ => 1 / 2) :=
  twoSector_isCompetitiveEquilibrium _ _ fun _ => Or.inr (Or.inl rfl)

-- A complementary unit, `σ₀ = 1/2`, and a substitutable unit, `σ₁ = 2`.
example : (twoSector ![1 / 2, 2] (by intro i; fin_cases i <;> norm_num)).IsCompetitiveEquilibrium
    (fun _ => 1) 1 (fun _ => 1) (fun _ _ => 1 / 4) (fun _ => 1 / 2) (fun _ => 1 / 2) :=
  twoSector_isCompetitiveEquilibrium _ _ (by intro i; fin_cases i <;> simp)

end DomainsTest.Economics.InputOutput.NestedCESEconomy
