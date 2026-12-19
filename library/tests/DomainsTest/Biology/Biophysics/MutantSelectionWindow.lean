/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.MutantSelectionWindow

/-! Tests for the mutant selection window model, through `selection_ranges`,
`window_boundaries_and_times` and the lemmas behind them, on parameter values where the windows
can be computed by hand. -/

namespace DomainsTest.Biology.Biophysics.MutantSelectionWindow

open Set Real MeasureTheory Domains.Biology.Biophysics.MutantSelectionWindow
open MathlibExt.Biology.Biophysics.CompartmentKinetics (amount halfLife)

/-- The wild-type curve agrees with the page's formula: `R₀(2) = 4 / (1 + 2) = 4 / 3` for
`R00 = 4`, `IC50 = 1` and `m = 1`. -/
example : wildTypeR0 4 1 1 2 = 4 / 3 := by
  rw [wildTypeR0_eq one_pos (by norm_num)]
  norm_num

/-- The closed forms for an unchanged slope (`σ = 0`), `R00 = 4`, `IC50 = 1`, `m = 1`,
`s = 1 / 2` and `ρ = 4`: `Dwt = 3`, `Dmut = 4` and `Dx = (1 / 2) / (1 - 1 / 2 - 1 / 4) = 2`, so the
mutant selection window is `Set.Ioo 2 4`; with half-life `1` after the dose `16` the
concentration `16 * 2 ^ (-t)` is in it for `2 < t < 3`, a time `1`, and in the wild-type growth
window from `log₂ (16 / 3)` on. -/
example :
    wildTypeGrowthWindow 4 1 1 = Ico 0 3 ∧
      {D | 0 ≤ D ∧ 1 < mutantR0 4 1 1 (1 / 2) 4 0 D} = Ico 0 4 ∧
      mutantSelectionWindow 4 1 1 (1 / 2) 4 0 = Ioo 2 4 ∧
      {t : ℝ | 0 ≤ t ∧ 16 * 2 ^ (-t / 1) ∈ mutantSelectionWindow 4 1 1 (1 / 2) 4 0} = Ioo 2 3 ∧
      volume {t : ℝ | 0 ≤ t ∧ 16 * 2 ^ (-t / 1) ∈ mutantSelectionWindow 4 1 1 (1 / 2) 4 0} = 1 ∧
      {t : ℝ | 0 ≤ t ∧ 16 * 2 ^ (-t / 1) ∈ wildTypeGrowthWindow 4 1 1} = Ioi (logb 2 (16 / 3)) := by
  have hDwt : (3 : ℝ) = 1 * (4 - 1) ^ (1 / 1 : ℝ) := by norm_num
  have hDmut : (4 : ℝ) = 4 * 1 * (4 * (1 - 1 / 2) - 1) ^ (1 / 1 : ℝ) := by norm_num
  have hDx : (2 : ℝ) = 1 * (1 / 2 / (1 - 1 / 2 - 4 ^ (-1 : ℝ))) ^ (1 / 1 : ℝ) := by norm_num
  obtain ⟨hW, hM, -, -, hMSW, htime, hwgw⟩ := window_boundaries_and_times (by norm_num) one_pos
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hDwt hDmut hDx
  have hc : (4 : ℝ) ^ (-1 : ℝ) < 1 - 1 / 2 := by norm_num
  have h4 : logb 2 (16 / 4) = 2 := by
    rw [show (16 / 4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, logb_rpow two_pos (by norm_num)]
  have h8 : logb 2 (16 / 2) = 3 := by
    rw [show (16 / 2 : ℝ) = 2 ^ (3 : ℝ) by norm_num, logb_rpow two_pos (by norm_num)]
  have h2 : logb 2 (4 / 2) = 1 := by
    rw [show (4 / 2 : ℝ) = 2 by norm_num, logb_self_eq_one one_lt_two]
  obtain ⟨hset, hvol⟩ := htime hc (by norm_num) 1 16 one_pos (by norm_num)
  refine ⟨hW, hM, (hMSW hc).1, ?_, ?_, ?_⟩
  · rw [hset, h4, h8, one_mul, one_mul]
  · rw [hvol, h2, one_mul, ENNReal.ofReal_one]
  · rw [hwgw 1 16 one_pos (by norm_num), one_mul]

/-- The four ranges of the same example: `Set.Icc 0 2` (the wild-type growth window only),
`Set.Ioo 2 3` (both windows), `Set.Ico 3 4` (the mutant selection window only) and `Set.Ici 4`
(neither strain grows, the upper bounds of the mutant selection window). -/
example :
    mutantSelectionWindow 4 1 1 (1 / 2) 4 0 ∩ wildTypeGrowthWindow 4 1 1 = Ioo 2 3 ∧
      mutantSelectionWindow 4 1 1 (1 / 2) 4 0 \ wildTypeGrowthWindow 4 1 1 = Ico 3 4 ∧
      wildTypeGrowthWindow 4 1 1 \ mutantSelectionWindow 4 1 1 (1 / 2) 4 0 = Icc 0 2 ∧
      upperBounds (mutantSelectionWindow 4 1 1 (1 / 2) 4 0) = Ici 4 := by
  have hDwt : (3 : ℝ) = 1 * (4 - 1) ^ (1 / 1 : ℝ) := by norm_num
  have hDmut : (4 : ℝ) = 4 * 1 * (4 * (1 - 1 / 2) - 1) ^ (1 / (1 * (1 + 0)) : ℝ) := by norm_num
  obtain ⟨-, -, -, -, hne, hub, hranges, -, -⟩ := selection_ranges (by norm_num) one_pos one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl hDwt hDmut
  have hne' := hne.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨Dx, -, -, -, -, hS, hdiff, hinter, hdiff', heq, -⟩ := hranges hne'
  have hcross : mutantR0 4 1 1 (1 / 2) 4 0 2 = wildTypeR0 4 1 1 2 := by
    rw [mutantR0_eq, wildTypeR0_eq (by norm_num) (by norm_num),
      wildTypeR0_eq one_pos (by norm_num)]
    norm_num
  obtain rfl : Dx = 2 := ((heq 2 (by norm_num)).mp hcross).symm
  exact ⟨hinter, hdiff, hdiff', (hub hne').trans hS⟩

/-- With `σ = 0` and `1 - s = 1 / 2 ≤ ρ ^ (-m) = 2⁻¹`, the mutant is never fitter, so the mutant
selection window is empty; neither strain grows from `Dwt = 3` on. -/
example :
    mutantSelectionWindow 4 1 1 (1 / 2) 2 0 = ∅ ∧
      {D | 0 ≤ D ∧ wildTypeR0 4 1 1 D ≤ 1 ∧ mutantR0 4 1 1 (1 / 2) 2 0 D ≤ 1} = Ici 3 := by
  have hDwt : (3 : ℝ) = 1 * (4 - 1) ^ (1 / 1 : ℝ) := by norm_num
  obtain ⟨-, -, -, hnever, -⟩ := window_boundaries_and_times (R00 := 4) (IC50 := 1) (m := 1)
    (s := 1 / 2) (ρ := 2) (Dmut := 2) (Dx := 0) (by norm_num) one_pos one_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hDwt (by norm_num) (by norm_num)
  have he := (hnever (by norm_num)).2
  obtain ⟨-, -, -, -, -, -, -, hempty, -⟩ := selection_ranges (Dmut := 2 * 1 *
    (4 * (1 - 1 / 2) - 1) ^ (1 / (1 * (1 + 0)) : ℝ)) (by norm_num) one_pos one_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl hDwt rfl
  exact ⟨he, (hempty he).1⟩

/-- A lower slope (`σ = -1 / 2`) makes the mutant fitter at some concentration whatever its cost
and fold change, here `s = 9 / 10` and `ρ = 2`. -/
example : ∃ D, 0 ≤ D ∧ wildTypeR0 4 1 2 D < mutantR0 4 1 2 (9 / 10) 2 (-1 / 2) D :=
  (exists_fitter_iff (by norm_num) one_pos two_pos (by norm_num) (by norm_num) two_pos
    (by norm_num) (by norm_num)).mpr (Or.inl (by norm_num))

/-- The crossing step: where the ratios are equal (`D = 2` in the first example), the mutant is
fitter at every higher concentration, here `D = 3`. -/
example : wildTypeR0 4 1 1 3 < mutantR0 4 1 1 (1 / 2) 4 0 3 := by
  refine wildTypeR0_lt_mutantR0_of_le (by norm_num) one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl two_pos (by norm_num) (le_of_eq ?_)
  rw [mutantR0_eq, wildTypeR0_eq one_pos (by norm_num),
    wildTypeR0_eq (by norm_num) (by norm_num)]
  norm_num

/-- The trade-off of the half-life in the first example: after the dose `16`, halving the
half-life from `1` (rate `log 2`) to `1 / 2` (rate `2 * log 2`) shortens the time in the mutant
selection window and hastens entry into the wild-type growth window. -/
example :
    volume {t | 0 ≤ t ∧ amount (2 * log 2) 0 16 t ∈ mutantSelectionWindow 4 1 1 (1 / 2) 4 0} <
        volume {t | 0 ≤ t ∧ amount (log 2) 0 16 t ∈ mutantSelectionWindow 4 1 1 (1 / 2) 4 0} ∧
      sInf {t | 0 ≤ t ∧ amount (2 * log 2) 0 16 t ∈ wildTypeGrowthWindow 4 1 1} <
        sInf {t | 0 ≤ t ∧ amount (log 2) 0 16 t ∈ wildTypeGrowthWindow 4 1 1} := by
  have hDwt : (3 : ℝ) = 1 * (4 - 1) ^ (1 / 1 : ℝ) := by norm_num
  have hDmut : (4 : ℝ) = 4 * 1 * (4 * (1 - 1 / 2) - 1) ^ (1 / (1 * (1 + 0)) : ℝ) := by norm_num
  obtain ⟨-, -, -, -, hne, -, -, -, htrade⟩ := selection_ranges (by norm_num) one_pos one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl hDwt hDmut
  have hl : 0 < log 2 := log_pos one_lt_two
  have hT : halfLife (2 * log 2) < halfLife (log 2) := by
    simp only [halfLife]
    rw [div_self hl.ne', div_mul_cancel_right₀ hl.ne']
    norm_num
  obtain ⟨hmsw, hwgw⟩ := htrade (2 * log 2) (log 2) 16 (by positivity) hl hT (by norm_num)
  exact ⟨hmsw (hne.mpr ⟨by norm_num, by norm_num⟩), hwgw⟩

end DomainsTest.Biology.Biophysics.MutantSelectionWindow
