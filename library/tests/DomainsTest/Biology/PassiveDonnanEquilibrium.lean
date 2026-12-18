/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PassiveDonnanEquilibrium

/-! # Tests for the passive Donnan equilibrium

Three concrete passive two-compartment instances. The first has bath concentrations
`[Na]_e = 140`, `[K]_e = 5`, `[Cl]_e = 110`, impermeant solute `Y = 35` of
valence `-1` and osmolarity `O_e = 290`, fixed amounts `X = 1`, impermeant
valences `1` (compartment A, the `z_j² = 1` branch) and `2` (compartment B,
the `z_j² ≠ 1` branch with `z_j² > 1`), unit conductances and permeabilities
and zero pump rates. The tests apply `passive_donnan_equilibrium`, check
`ξ₀ = 35`, `D₀ = 290` and that the equilibrium chloride and sodium in A are
`145` and `3080 / 29`, and derive that the two equilibrium chloride
concentrations differ. The second has bath concentrations `[Na]_e = 40`,
`[K]_e = 9`, `[Cl]_e = 9`, impermeant solute `Y = 40` of valence `-1` and
osmolarity `O_e = 98`, fixed amounts `X = 1`, impermeant valences `0`
(compartment A, the `z_j² < 1` branch) and `2` (compartment B, the
`z_j² > 1` branch), unit conductances and permeabilities and zero pump rates.
It checks `ξ₀ = 56`, `D₀ = 42`, the three ion concentrations in A (`21`,
`120 / 7`, `27 / 7`) and potential `log (7 / 3) ≠ 0`, and `ξ₁ = 28`,
`D₁ = 126`, the three ion concentrations in B (`63`, `40 / 7`, `9 / 7`) and
potential `log 7 ≠ 0`. The third has bath concentrations `(1, 1, 4)`, `Y = 4`,
`zY = 1 / 2`, `O_e = 10`, fixed amounts `X = 1`, unit conductances and
permeabilities and zero pumps. Its valences `-1` and `-1 / 2` exercise the
negative monovalent and fractional branches, with `ξ = 17 / 5` and `4`,
`D = 16 / 5` and `4`, and potentials `log (2 / 5)` and `log (1 / 2) ≠ 0`.
No checked compartment reproduces the bath.
-/

namespace DomainsTest.Biology.PassiveDonnanEquilibrium

open WantedExt.Biology.PassiveDonnanEquilibriumWanted
open scoped BigOperators

/-- A concrete passive two-compartment instance exercising the `z_j² = 1` branch. -/
private def testParams : Parameters where
  R := 1
  T := 1
  F := 1
  bath := fun i => if i = 0 then 140 else if i = 1 then 5 else 110
  Y := 35
  zY := -1
  O := 290
  X := fun _ => 1
  z := fun j => if j = 0 then 1 else 2
  g := fun _ _ => 1
  ν := fun _ => 1
  pumpRate := fun _ => 0

private theorem test_ionValence_zero : ionValence 0 = (1 : ℝ) :=
  ite_eq_right (by decide)
private theorem test_ionValence_one : ionValence 1 = (1 : ℝ) :=
  ite_eq_right (by decide)
private theorem test_ionValence_two : ionValence 2 = (-1 : ℝ) := ite_eq_left rfl

private theorem test_bath0 : testParams.bath 0 = (140 : ℝ) := by
  have h : testParams.bath 0
      = (if (0 : Fin 3) = 0 then (140 : ℝ) else if (0 : Fin 3) = 1 then 5 else 110) :=
    rfl
  rw [h, ite_eq_left rfl]
private theorem test_bath1 : testParams.bath 1 = (5 : ℝ) := by
  have h : testParams.bath 1
      = (if (1 : Fin 3) = 0 then (140 : ℝ) else if (1 : Fin 3) = 1 then 5 else 110) :=
    rfl
  rw [h, ite_eq_right (by decide : (1 : Fin 3) ≠ 0), ite_eq_left rfl]
private theorem test_bath2 : testParams.bath 2 = (110 : ℝ) := by
  have h : testParams.bath 2
      = (if (2 : Fin 3) = 0 then (140 : ℝ) else if (2 : Fin 3) = 1 then 5 else 110) :=
    rfl
  rw [h, ite_eq_right (by decide : (2 : Fin 3) ≠ 0),
    ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
private theorem test_Y : testParams.Y = (35 : ℝ) := rfl
private theorem test_zY : testParams.zY = (-1 : ℝ) := rfl
private theorem test_O : testParams.O = (290 : ℝ) := rfl
private theorem test_z0 : testParams.z 0 = (1 : ℝ) := by
  have h : testParams.z 0 = (if (0 : Fin 2) = 0 then (1 : ℝ) else 2) := rfl
  rw [h, ite_eq_left rfl]
private theorem test_z1 : testParams.z 1 = (2 : ℝ) := by
  have h : testParams.z 1 = (if (1 : Fin 2) = 0 then (1 : ℝ) else 2) := rfl
  rw [h, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

/-- The bath concentrations are positive. -/
private theorem test_bath_pos : ∀ i, 0 < testParams.bath i := by
  intro i
  fin_cases i
  · change 0 < testParams.bath 0
    rw [test_bath0]
    norm_num
  · change 0 < testParams.bath 1
    rw [test_bath1]
    norm_num
  · change 0 < testParams.bath 2
    rw [test_bath2]
    norm_num

/-- The bath is electroneutral: `140 + 5 - 110 - 35 = 0`. -/
private theorem test_neutral :
    (∑ i, ionValence i * testParams.bath i) + testParams.zY * testParams.Y = 0 := by
  rw [Fin.sum_univ_three, test_ionValence_zero, test_ionValence_one,
    test_ionValence_two, test_bath0, test_bath1, test_bath2, test_zY, test_Y]
  norm_num

/-- The bath osmolarity is the sum of its solutes: `290 = 140 + 5 + 110 + 35`. -/
private theorem test_osmolarity :
    testParams.O = (∑ i, testParams.bath i) + testParams.Y := by
  rw [test_O, Fin.sum_univ_three, test_bath0, test_bath1, test_bath2, test_Y]
  norm_num

/-- The fixed amounts are positive. -/
private theorem test_X_pos : ∀ j, 0 < testParams.X j := by
  intro j
  have h : testParams.X j = (1 : ℝ) := rfl
  rw [h]
  norm_num

/-- The bath impermeant concentration is positive. -/
private theorem test_Y_pos : 0 < testParams.Y := by
  rw [test_Y]
  norm_num

/-- The instance is passive: zero pumps, unit conductances and permeabilities. -/
private theorem test_passive : Passive testParams := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have h : testParams.pumpRate j = (0 : ℝ) := rfl
    exact h
  · intro i k
    have h : testParams.g i k = (1 : ℝ) := rfl
    rw [h]
    norm_num
  · intro i
    have h0 : testParams.g i 0 = (1 : ℝ) := rfl
    have h1 : testParams.g i 1 = (1 : ℝ) := rfl
    unfold TwoPositive
    refine Or.inl ⟨?_, ?_⟩
    · rw [h0]
      norm_num
    · rw [h1]
      norm_num
  · intro k
    have h : testParams.ν k = (1 : ℝ) := rfl
    rw [h]
    norm_num
  · have h0 : testParams.ν 0 = (1 : ℝ) := rfl
    have h1 : testParams.ν 1 = (1 : ℝ) := rfl
    unfold TwoPositive
    refine Or.inl ⟨?_, ?_⟩
    · rw [h0]
      norm_num
    · rw [h1]
      norm_num

/-- The theorem applies to the concrete instance. -/
private theorem test_applies :
    4 * ceqSq testParams < testParams.O ^ 2
      ∧ (∀ j, 0 < xi testParams j)
      ∧ ∃ sEq : State, IsEquilibrium testParams sEq ∧ ∀ j : Fin 2,
        0 < denominator testParams j
          ∧ testParams.X j / volume sEq j = xi testParams j
          ∧ concentration sEq j 2 = denominator testParams j / 2
          ∧ concentration sEq j 0
            = 2 * testParams.bath 0 * testParams.bath 2 / denominator testParams j
          ∧ concentration sEq j 1
            = 2 * testParams.bath 1 * testParams.bath 2 / denominator testParams j
          ∧ volume sEq j = testParams.X j / xi testParams j
          ∧ potential sEq j = testParams.R * testParams.T / testParams.F *
            Real.log (denominator testParams j / (2 * testParams.bath 2)) :=
  passive_donnan_equilibrium testParams one_pos one_pos one_pos test_bath_pos
    test_Y_pos test_neutral test_osmolarity test_X_pos test_passive

/-- In compartment A (`z = 1`), `ξ` takes the `z_j² = 1` branch. -/
private theorem test_xi_branch1 : xi testParams 0
    = (testParams.O ^ 2 - 4 * ceqSq testParams) / (2 * testParams.O) := by
  have hsq : testParams.z 0 ^ 2 = 1 := by
    rw [test_z0]
    norm_num
  unfold xi
  rw [ite_eq_left hsq]

/-- In compartment B (`z = 2`), `ξ` takes the `z_j² ≠ 1` branch. -/
private theorem test_xi_branch2 : xi testParams 1
    = (testParams.O
        - Real.sqrt (4 * (1 - testParams.z 1 ^ 2) * ceqSq testParams
          + testParams.z 1 ^ 2 * testParams.O ^ 2)) / (1 - testParams.z 1 ^ 2) := by
  have hsq : testParams.z 1 ^ 2 ≠ 1 := by
    rw [test_z1]
    norm_num
  unfold xi
  rw [ite_eq_right hsq]

/-- `C_eq² = 110 * (140 + 5) = 15950` on the instance. -/
private theorem test_ceqSq : ceqSq testParams = 15950 := by
  have h : ceqSq testParams
      = testParams.bath 2 * (testParams.bath 0 + testParams.bath 1) := rfl
  rw [h, test_bath0, test_bath1, test_bath2]
  norm_num

/-- On the instance, `ξ₀ = (290² - 4 * 15950) / 580 = 35`. -/
private theorem test_xi0 : xi testParams 0 = 35 := by
  rw [test_xi_branch1, test_O, test_ceqSq]
  norm_num

/-- On the instance, `D₀ = 290 + (1 - 1) * 35 = 290`. -/
private theorem test_denominator0 : denominator testParams 0 = 290 := by
  have hDeq : denominator testParams 0
      = testParams.O + (testParams.z 0 - 1) * xi testParams 0 := rfl
  rw [hDeq, test_O, test_z0, test_xi0]
  norm_num

/-- The equilibrium chloride and sodium in A are `145` and `3080 / 29`. -/
private theorem test_eq_values_A : ∃ sEq : State,
    IsEquilibrium testParams sEq
      ∧ concentration sEq 0 2 = 145 ∧ concentration sEq 0 0 = 3080 / 29 := by
  obtain ⟨-, -, sEq, hEq, hj⟩ := test_applies
  obtain ⟨-, -, hcCl, hcNa, -, -, -⟩ := hj 0
  refine ⟨sEq, hEq, ?_, ?_⟩
  · rw [hcCl, test_denominator0]
    norm_num
  · rw [hcNa, test_bath0, test_bath2, test_denominator0]
    norm_num

/-- The two compartments genuinely differ: with `ξ₁ > 0`,
`D₀ = 290 < 290 + ξ₁ = D₁`, so the equilibrium chloride concentrations differ. -/
private theorem test_chloride_differ : ∃ sEq : State,
    IsEquilibrium testParams sEq
      ∧ concentration sEq 0 2 < concentration sEq 1 2 := by
  obtain ⟨-, hξ, sEq, hEq, hj⟩ := test_applies
  have hD0 : denominator testParams 0 = 290 + (1 - 1) * xi testParams 0 := by
    have hDeq : denominator testParams 0
        = testParams.O + (testParams.z 0 - 1) * xi testParams 0 := rfl
    rw [hDeq, test_O, test_z0]
  have hD1 : denominator testParams 1 = 290 + (2 - 1) * xi testParams 1 := by
    have hDeq : denominator testParams 1
        = testParams.O + (testParams.z 1 - 1) * xi testParams 1 := rfl
    rw [hDeq, test_O, test_z1]
  have hξ0 := hξ 0
  have hξ1 := hξ 1
  have hlt : denominator testParams 0 < denominator testParams 1 := by
    rw [hD0, hD1]
    linarith
  obtain ⟨-, -, hc0, -, -, -, -⟩ := hj 0
  obtain ⟨-, -, hc1, -, -, -, -⟩ := hj 1
  refine ⟨sEq, hEq, ?_⟩
  rw [hc0, hc1]
  linarith

/-- A second passive instance with `z = 0` (`z_j² < 1`) and `z = 2` (`z_j² > 1`). -/
private def testParams2 : Parameters where
  R := 1
  T := 1
  F := 1
  bath := fun i => if i = 0 then 40 else if i = 1 then 9 else 9
  Y := 40
  zY := -1
  O := 98
  X := fun _ => 1
  z := fun j => if j = 0 then 0 else 2
  g := fun _ _ => 1
  ν := fun _ => 1
  pumpRate := fun _ => 0

private theorem test2_bath0 : testParams2.bath 0 = (40 : ℝ) := by
  have h : testParams2.bath 0
      = (if (0 : Fin 3) = 0 then (40 : ℝ) else if (0 : Fin 3) = 1 then 9 else 9) :=
    rfl
  rw [h, ite_eq_left rfl]
private theorem test2_bath1 : testParams2.bath 1 = (9 : ℝ) := by
  have h : testParams2.bath 1
      = (if (1 : Fin 3) = 0 then (40 : ℝ) else if (1 : Fin 3) = 1 then 9 else 9) :=
    rfl
  rw [h, ite_eq_right (by decide : (1 : Fin 3) ≠ 0), ite_eq_left rfl]
private theorem test2_bath2 : testParams2.bath 2 = (9 : ℝ) := by
  have h : testParams2.bath 2
      = (if (2 : Fin 3) = 0 then (40 : ℝ) else if (2 : Fin 3) = 1 then 9 else 9) :=
    rfl
  rw [h, ite_eq_right (by decide : (2 : Fin 3) ≠ 0),
    ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
private theorem test2_Y : testParams2.Y = (40 : ℝ) := rfl
private theorem test2_zY : testParams2.zY = (-1 : ℝ) := rfl
private theorem test2_O : testParams2.O = (98 : ℝ) := rfl
private theorem test2_R : testParams2.R = (1 : ℝ) := rfl
private theorem test2_T : testParams2.T = (1 : ℝ) := rfl
private theorem test2_F : testParams2.F = (1 : ℝ) := rfl
private theorem test2_z0 : testParams2.z 0 = (0 : ℝ) := by
  have h : testParams2.z 0 = (if (0 : Fin 2) = 0 then (0 : ℝ) else 2) := rfl
  rw [h, ite_eq_left rfl]
private theorem test2_z1 : testParams2.z 1 = (2 : ℝ) := by
  have h : testParams2.z 1 = (if (1 : Fin 2) = 0 then (0 : ℝ) else 2) := rfl
  rw [h, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

/-- Compartment A has `z² = 0 < 1`. -/
private theorem test2_z0_sq_lt : (testParams2.z 0) ^ 2 < 1 := by
  rw [test2_z0]
  norm_num

/-- Compartment B has `z² = 4 > 1`. -/
private theorem test2_z1_sq_gt : 1 < (testParams2.z 1) ^ 2 := by
  rw [test2_z1]
  norm_num

/-- The second bath concentrations are positive. -/
private theorem test2_bath_pos : ∀ i, 0 < testParams2.bath i := by
  intro i
  fin_cases i
  · change 0 < testParams2.bath 0
    rw [test2_bath0]
    norm_num
  · change 0 < testParams2.bath 1
    rw [test2_bath1]
    norm_num
  · change 0 < testParams2.bath 2
    rw [test2_bath2]
    norm_num

/-- The second bath is electroneutral: `40 + 9 - 9 - 40 = 0`. -/
private theorem test2_neutral :
    (∑ i, ionValence i * testParams2.bath i) + testParams2.zY * testParams2.Y = 0 := by
  rw [Fin.sum_univ_three, test_ionValence_zero, test_ionValence_one,
    test_ionValence_two, test2_bath0, test2_bath1, test2_bath2, test2_zY, test2_Y]
  norm_num

/-- The second bath osmolarity: `98 = 40 + 9 + 9 + 40`. -/
private theorem test2_osmolarity :
    testParams2.O = (∑ i, testParams2.bath i) + testParams2.Y := by
  rw [test2_O, Fin.sum_univ_three, test2_bath0, test2_bath1, test2_bath2, test2_Y]
  norm_num

/-- The second fixed amounts are positive. -/
private theorem test2_X_pos : ∀ j, 0 < testParams2.X j := by
  intro j
  have h : testParams2.X j = (1 : ℝ) := rfl
  rw [h]
  norm_num

/-- The second bath impermeant concentration is positive. -/
private theorem test2_Y_pos : 0 < testParams2.Y := by
  rw [test2_Y]
  norm_num

/-- The second instance is passive. -/
private theorem test2_passive : Passive testParams2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have h : testParams2.pumpRate j = (0 : ℝ) := rfl
    exact h
  · intro i k
    have h : testParams2.g i k = (1 : ℝ) := rfl
    rw [h]
    norm_num
  · intro i
    have h0 : testParams2.g i 0 = (1 : ℝ) := rfl
    have h1 : testParams2.g i 1 = (1 : ℝ) := rfl
    unfold TwoPositive
    refine Or.inl ⟨?_, ?_⟩
    · rw [h0]
      norm_num
    · rw [h1]
      norm_num
  · intro k
    have h : testParams2.ν k = (1 : ℝ) := rfl
    rw [h]
    norm_num
  · have h0 : testParams2.ν 0 = (1 : ℝ) := rfl
    have h1 : testParams2.ν 1 = (1 : ℝ) := rfl
    unfold TwoPositive
    refine Or.inl ⟨?_, ?_⟩
    · rw [h0]
      norm_num
    · rw [h1]
      norm_num

/-- The theorem applies to the second instance. -/
private theorem test2_applies :
    4 * ceqSq testParams2 < testParams2.O ^ 2
      ∧ (∀ j, 0 < xi testParams2 j)
      ∧ ∃ sEq : State, IsEquilibrium testParams2 sEq ∧ ∀ j : Fin 2,
        0 < denominator testParams2 j
          ∧ testParams2.X j / volume sEq j = xi testParams2 j
          ∧ concentration sEq j 2 = denominator testParams2 j / 2
          ∧ concentration sEq j 0
            = 2 * testParams2.bath 0 * testParams2.bath 2 / denominator testParams2 j
          ∧ concentration sEq j 1
            = 2 * testParams2.bath 1 * testParams2.bath 2 / denominator testParams2 j
          ∧ volume sEq j = testParams2.X j / xi testParams2 j
          ∧ potential sEq j = testParams2.R * testParams2.T / testParams2.F *
            Real.log (denominator testParams2 j / (2 * testParams2.bath 2)) :=
  passive_donnan_equilibrium testParams2 one_pos one_pos one_pos test2_bath_pos
    test2_Y_pos test2_neutral test2_osmolarity test2_X_pos test2_passive

/-- In second compartment A (`z = 0`), `ξ` takes the `z_j² ≠ 1` branch. -/
private theorem test2_xi0_branch : xi testParams2 0
    = (testParams2.O
        - Real.sqrt (4 * (1 - testParams2.z 0 ^ 2) * ceqSq testParams2
          + testParams2.z 0 ^ 2 * testParams2.O ^ 2)) / (1 - testParams2.z 0 ^ 2) := by
  have hsq : testParams2.z 0 ^ 2 ≠ 1 := by
    rw [test2_z0]
    norm_num
  unfold xi
  rw [ite_eq_right hsq]

/-- In second compartment B (`z = 2`), `ξ` takes the `z_j² ≠ 1` branch. -/
private theorem test2_xi1_branch : xi testParams2 1
    = (testParams2.O
        - Real.sqrt (4 * (1 - testParams2.z 1 ^ 2) * ceqSq testParams2
          + testParams2.z 1 ^ 2 * testParams2.O ^ 2)) / (1 - testParams2.z 1 ^ 2) := by
  have hsq : testParams2.z 1 ^ 2 ≠ 1 := by
    rw [test2_z1]
    norm_num
  unfold xi
  rw [ite_eq_right hsq]

/-- `C_eq² = 9 * (40 + 9) = 441` on the second instance. -/
private theorem test2_ceqSq : ceqSq testParams2 = 441 := by
  have h : ceqSq testParams2
      = testParams2.bath 2 * (testParams2.bath 0 + testParams2.bath 1) := rfl
  rw [h, test2_bath0, test2_bath1, test2_bath2]
  norm_num

/-- `√1764 = 42`. -/
private theorem test2_sqrt0 : Real.sqrt 1764 = (42 : ℝ) := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
  norm_num

/-- `√33124 = 182`. -/
private theorem test2_sqrt1 : Real.sqrt 33124 = (182 : ℝ) := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
  norm_num

/-- On the second instance, `ξ₀ = 98 - 42 = 56`. -/
private theorem test2_xi0 : xi testParams2 0 = 56 := by
  have hdisc : (4 * (1 - (0 : ℝ) ^ 2) * (441 : ℝ) + (0 : ℝ) ^ 2 * (98 : ℝ) ^ 2)
      = 1764 := by norm_num
  rw [test2_xi0_branch, test2_z0, test2_O, test2_ceqSq, hdisc, test2_sqrt0]
  norm_num

/-- On the second instance, `ξ₁ = (98 - 182) / (1 - 4) = 28`. -/
private theorem test2_xi1 : xi testParams2 1 = 28 := by
  have hdisc : (4 * (1 - (2 : ℝ) ^ 2) * (441 : ℝ) + (2 : ℝ) ^ 2 * (98 : ℝ) ^ 2)
      = 33124 := by norm_num
  rw [test2_xi1_branch, test2_z1, test2_O, test2_ceqSq, hdisc, test2_sqrt1]
  norm_num

/-- On the second instance, `D₀ = 98 + (0 - 1) * 56 = 42`. -/
private theorem test2_denominator0 : denominator testParams2 0 = 42 := by
  have hDeq : denominator testParams2 0
      = testParams2.O + (testParams2.z 0 - 1) * xi testParams2 0 := rfl
  rw [hDeq, test2_O, test2_z0, test2_xi0]
  norm_num

/-- On the second instance, `D₁ = 98 + (2 - 1) * 28 = 126`. -/
private theorem test2_denominator1 : denominator testParams2 1 = 126 := by
  have hDeq : denominator testParams2 1
      = testParams2.O + (testParams2.z 1 - 1) * xi testParams2 1 := rfl
  rw [hDeq, test2_O, test2_z1, test2_xi1]
  norm_num

/-- The three equilibrium concentrations in second compartment A. -/
private theorem test2_eq_values_0 : ∃ sEq : State,
    IsEquilibrium testParams2 sEq
      ∧ concentration sEq 0 2 = 21 ∧ concentration sEq 0 0 = 120 / 7
      ∧ concentration sEq 0 1 = 27 / 7 := by
  obtain ⟨-, -, sEq, hEq, hj⟩ := test2_applies
  obtain ⟨-, -, hcCl, hcNa, hcK, -, -⟩ := hj 0
  refine ⟨sEq, hEq, ?_, ?_, ?_⟩
  · rw [hcCl, test2_denominator0]
    norm_num
  · rw [hcNa, test2_bath0, test2_bath2, test2_denominator0]
    norm_num
  · rw [hcK, test2_bath1, test2_bath2, test2_denominator0]
    norm_num

/-- The equilibrium potential in second compartment A is `log (7 / 3) ≠ 0`. -/
private theorem test2_potential_0 : ∃ sEq : State,
    IsEquilibrium testParams2 sEq ∧ potential sEq 0 = Real.log (7 / 3)
      ∧ potential sEq 0 ≠ 0 := by
  obtain ⟨-, -, sEq, hEq, hj⟩ := test2_applies
  obtain ⟨-, -, -, -, -, -, hV⟩ := hj 0
  have hratio : (42 : ℝ) / (2 * 9) = 7 / 3 := by norm_num
  have hval : potential sEq 0 = Real.log (7 / 3) := by
    rw [hV, test2_R, test2_T, test2_F, test2_denominator0, test2_bath2, hratio]
    norm_num
  refine ⟨sEq, hEq, hval, ?_⟩
  rw [hval]
  rw [Real.log_ne_zero]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- The three equilibrium concentrations in second compartment B. -/
private theorem test2_eq_values_1 : ∃ sEq : State,
    IsEquilibrium testParams2 sEq
      ∧ concentration sEq 1 2 = 63 ∧ concentration sEq 1 0 = 40 / 7
      ∧ concentration sEq 1 1 = 9 / 7 := by
  obtain ⟨-, -, sEq, hEq, hj⟩ := test2_applies
  obtain ⟨-, -, hcCl, hcNa, hcK, -, -⟩ := hj 1
  refine ⟨sEq, hEq, ?_, ?_, ?_⟩
  · rw [hcCl, test2_denominator1]
    norm_num
  · rw [hcNa, test2_bath0, test2_bath2, test2_denominator1]
    norm_num
  · rw [hcK, test2_bath1, test2_bath2, test2_denominator1]
    norm_num

/-- The equilibrium potential in second compartment B is `log 7 ≠ 0`. -/
private theorem test2_potential_1 : ∃ sEq : State,
    IsEquilibrium testParams2 sEq ∧ potential sEq 1 = Real.log 7
      ∧ potential sEq 1 ≠ 0 := by
  obtain ⟨-, -, sEq, hEq, hj⟩ := test2_applies
  obtain ⟨-, -, -, -, -, -, hV⟩ := hj 1
  have hratio : (126 : ℝ) / (2 * 9) = 7 := by norm_num
  have hval : potential sEq 1 = Real.log 7 := by
    rw [hV, test2_R, test2_T, test2_F, test2_denominator1, test2_bath2, hratio]
    norm_num
  refine ⟨sEq, hEq, hval, ?_⟩
  rw [hval]
  rw [Real.log_ne_zero]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Negative compartment valences with a bath impermeant valence of `1 / 2`. -/
private noncomputable def testParams3 : Parameters where
  R := 1
  T := 1
  F := 1
  bath := fun i => if i = 2 then 4 else 1
  Y := 4
  zY := 1 / 2
  O := 10
  X := fun _ => 1
  z := fun j => if j = 0 then -1 else -1 / 2
  g := fun _ _ => 1
  ν := fun _ => 1
  pumpRate := fun _ => 0

private theorem test3_bath_pos : ∀ i, 0 < testParams3.bath i := by
  intro i
  fin_cases i <;> norm_num [testParams3]

private theorem test3_neutral :
    (∑ i, ionValence i * testParams3.bath i) + testParams3.zY * testParams3.Y = 0 := by
  norm_num [Fin.sum_univ_three, ionValence, testParams3]

private theorem test3_osmolarity :
    testParams3.O = (∑ i, testParams3.bath i) + testParams3.Y := by
  norm_num [Fin.sum_univ_three, testParams3]

private theorem test3_passive : Passive testParams3 := by
  norm_num [Passive, TwoPositive, testParams3]

private theorem test3_applies :
    4 * ceqSq testParams3 < testParams3.O ^ 2
      ∧ (∀ j, 0 < xi testParams3 j)
      ∧ ∃ sEq : State, IsEquilibrium testParams3 sEq ∧ ∀ j : Fin 2,
        0 < denominator testParams3 j
          ∧ testParams3.X j / volume sEq j = xi testParams3 j
          ∧ concentration sEq j 2 = denominator testParams3 j / 2
          ∧ concentration sEq j 0
            = 2 * testParams3.bath 0 * testParams3.bath 2 / denominator testParams3 j
          ∧ concentration sEq j 1
            = 2 * testParams3.bath 1 * testParams3.bath 2 / denominator testParams3 j
          ∧ volume sEq j = testParams3.X j / xi testParams3 j
          ∧ potential sEq j = testParams3.R * testParams3.T / testParams3.F *
            Real.log (denominator testParams3 j / (2 * testParams3.bath 2)) :=
  passive_donnan_equilibrium testParams3 one_pos one_pos one_pos test3_bath_pos
    (by norm_num [testParams3]) test3_neutral test3_osmolarity
    (by intro j; norm_num [testParams3]) test3_passive

private theorem test3_xi0 : xi testParams3 0 = 17 / 5 := by
  norm_num [xi, ceqSq, testParams3]

private theorem test3_xi1 : xi testParams3 1 = 4 := by
  have hsqrt : Real.sqrt 49 = (7 : ℝ) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  norm_num [xi, ceqSq, testParams3, hsqrt]

private theorem test3_denominator0 :
    denominator testParams3 0 = 4 * ceqSq testParams3 / testParams3.O
      ∧ denominator testParams3 0 = 16 / 5 := by
  rw [denominator, test3_xi0]
  norm_num [ceqSq, testParams3]

private theorem test3_denominator1 : denominator testParams3 1 = 4 := by
  rw [denominator, test3_xi1]
  norm_num [testParams3]

/-- The theorem's equilibrium values for the negative monovalent compartment. -/
private theorem test3_eq_values_0 : ∃ sEq : State,
    IsEquilibrium testParams3 sEq
      ∧ testParams3.X 0 / volume sEq 0 = 17 / 5
      ∧ concentration sEq 0 2 = 8 / 5
      ∧ concentration sEq 0 0 = 5 / 2
      ∧ concentration sEq 0 1 = 5 / 2
      ∧ potential sEq 0 = Real.log (2 / 5) := by
  obtain ⟨-, -, sEq, hEq, hj⟩ := test3_applies
  obtain ⟨-, hX, hcCl, hcNa, hcK, -, hV⟩ := hj 0
  refine ⟨sEq, hEq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hX, test3_xi0]
  · rw [hcCl, test3_denominator0.2]
    norm_num
  · rw [hcNa, test3_denominator0.2]
    norm_num [testParams3]
  · rw [hcK, test3_denominator0.2]
    norm_num [testParams3]
  · rw [hV, test3_denominator0.2]
    norm_num [testParams3]

/-- The theorem's equilibrium values for `z = -1 / 2`, whose quarter-discriminant is `49`. -/
private theorem test3_eq_values_1 : ∃ sEq : State,
    IsEquilibrium testParams3 sEq
      ∧ testParams3.X 1 / volume sEq 1 = 4
      ∧ concentration sEq 1 2 = 2
      ∧ concentration sEq 1 0 = 2
      ∧ concentration sEq 1 1 = 2
      ∧ potential sEq 1 = Real.log (1 / 2)
      ∧ potential sEq 1 ≠ 0 := by
  obtain ⟨-, -, sEq, hEq, hj⟩ := test3_applies
  obtain ⟨-, hX, hcCl, hcNa, hcK, -, hV⟩ := hj 1
  have hval : potential sEq 1 = Real.log (1 / 2) := by
    rw [hV, test3_denominator1]
    norm_num [testParams3]
  refine ⟨sEq, hEq, ?_, ?_, ?_, ?_, hval, ?_⟩
  · rw [hX, test3_xi1]
  · rw [hcCl, test3_denominator1]
    norm_num
  · rw [hcNa, test3_denominator1]
    norm_num [testParams3]
  · rw [hcK, test3_denominator1]
    norm_num [testParams3]
  · rw [hval, Real.log_ne_zero]
    norm_num

end DomainsTest.Biology.PassiveDonnanEquilibrium
