/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import Domains.Biology.Epidemiology.TemperatureDependentReproductionNumber

/-! Tests for the temperature-dependent reproduction number: on a non-degenerate
instance (`D = {0}` with all traits positive), `R0` equals the displayed value, is
positive, factors through the constant `k`, and normalizes into `[0, 1]` attaining
`1`; on a two-temperature domain (`D = {0, 1}`) with a temperature-varying trait,
the normalized curve lies strictly between `0` and `1` off the maximizer and
attains `1` at it; with a vanishing trait (`b = 0`), `R0 = 0`. -/

namespace DomainsTest.Biology.Epidemiology.TemperatureDependentReproductionNumber

open WantedExt.Biology.TemperatureDependentReproductionNumberWanted
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- Formula value on a non-degenerate instance with all traits positive. -/
example : R0 (infectionMatrix 2 3 1 1 2 4 (1/2) 1 10) (removalMatrix 1 1)
    = Real.sqrt (12 * Real.exp (-1/2) / 5) := by
  have h := (R0_temperature_formula {0} (fun _ => 2) (fun _ => 3) (fun _ => 1)
    (fun _ => 1) (fun _ => 2) (fun _ => 4) (fun _ => 1/2) (fun _ => 1) 10 1
    (by norm_num) (by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => ⟨by norm_num, by norm_num⟩) (fun T _ => by norm_num)).1 0 rfl
  have h2 : R0 (infectionMatrix 2 3 1 1 2 4 (1/2) 1 10) (removalMatrix 1 1)
      = Real.sqrt ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/(10*1*1^3)) := h
  have harg : (2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/(10*1*1^3)
      = 12 * Real.exp (-1/2) / 5 := by
    norm_num
    ring
  rw [h2, harg]

/-- Positivity on the non-degenerate instance: every transmission-enabling trait is
positive, so temperature does not preclude transmission. -/
example : 0 < R0 (infectionMatrix 2 3 1 1 2 4 (1/2) 1 10) (removalMatrix 1 1) := by
  have hiff := (R0_temperature_formula {0} (fun _ => 2) (fun _ => 3) (fun _ => 1)
    (fun _ => 1) (fun _ => 2) (fun _ => 4) (fun _ => 1/2) (fun _ => 1) 10 1
    (by norm_num) (by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => ⟨by norm_num, by norm_num⟩) (fun T _ => by norm_num)).2.2.2 0 rfl
  apply hiff.mpr
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- A vanishing trait precludes transmission: with `b = 0`, `R0 = 0`. -/
example : R0 (infectionMatrix 2 0 1 1 2 4 (1/2) 1 10) (removalMatrix 1 1) = 0 := by
  have hthm := R0_temperature_formula {0} (fun _ => 2) (fun _ => 0) (fun _ => 1)
    (fun _ => 1) (fun _ => 2) (fun _ => 4) (fun _ => 1/2) (fun _ => 1) 10 1
    (by norm_num) (by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => ⟨by norm_num, by norm_num⟩) (fun T _ => by norm_num)
  have hneg : ¬ 0 < R0 (infectionMatrix 2 0 1 1 2 4 (1/2) 1 10)
      (removalMatrix 1 1) := by
    intro hR
    exact lt_irrefl 0 ((hthm.2.2.2 0 rfl).mp hR).2.1
  have h1 := hthm.1 0 rfl
  have hnonneg : 0 ≤ R0 (infectionMatrix 2 0 1 1 2 4 (1/2) 1 10)
      (removalMatrix 1 1) := by
    have h2 : R0 (infectionMatrix 2 0 1 1 2 4 (1/2) 1 10) (removalMatrix 1 1)
        = Real.sqrt ((2:ℝ)^2*0*1*Real.exp (-1/2)*4*(1/2)*1/(10*1*1^3)) := h1
    rw [h2]
    exact Real.sqrt_nonneg _
  exact le_antisymm (le_of_not_gt hneg) hnonneg

/-- The `k`-factorization on the non-degenerate instance, with simplified numbers. -/
example : R0 (infectionMatrix 2 3 1 1 2 4 (1/2) 1 10) (removalMatrix 1 1)
    = (1 / Real.sqrt 10) * Real.sqrt (24 * Real.exp (-1/2)) := by
  have h := (R0_temperature_formula {0} (fun _ => 2) (fun _ => 3) (fun _ => 1)
    (fun _ => 1) (fun _ => 2) (fun _ => 4) (fun _ => 1/2) (fun _ => 1) 10 1
    (by norm_num) (by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => ⟨by norm_num, by norm_num⟩) (fun T _ => by norm_num)).2.1.2 0 rfl
  have h2 : R0 (infectionMatrix 2 3 1 1 2 4 (1/2) 1 10) (removalMatrix 1 1)
      = (1 / Real.sqrt (10*1)) * Real.sqrt
        ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3) := h
  have bk : (10 * 1 : ℝ) = 10 := by norm_num
  have bq : (2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3
      = 24 * Real.exp (-1/2) := by
    norm_num
    ring
  rw [h2, bk, bq]

/-- The constant `k` is positive on the instance. -/
example : 0 < (1 : ℝ) / Real.sqrt 10 := by
  have hk := (R0_temperature_formula {0} (fun _ => 2) (fun _ => 3) (fun _ => 1)
    (fun _ => 1) (fun _ => 2) (fun _ => 4) (fun _ => 1/2) (fun _ => 1) 10 1
    (by norm_num) (by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => ⟨by norm_num, by norm_num⟩) (fun T _ => by norm_num)).2.1.1
  have bk : (10 * 1 : ℝ) = 10 := by norm_num
  rw [bk] at hk
  exact hk

/-- The normalized curve lies in `[0, 1]` on the instance. -/
example : Real.sqrt ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3) /
      Real.sqrt ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3) ∈ Set.Icc (0 : ℝ) 1 := by
  have h3 := (R0_temperature_formula {0} (fun _ => 2) (fun _ => 3) (fun _ => 1)
    (fun _ => 1) (fun _ => 2) (fun _ => 4) (fun _ => 1/2) (fun _ => 1) 10 1
    (by norm_num) (by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => ⟨by norm_num, by norm_num⟩) (fun T _ => by norm_num)).2.2.1
  have hM : IsGreatest ((fun _ : ℝ => Real.sqrt
      ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3)) '' {0})
      (Real.sqrt ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3)) := by
    rw [Set.image_singleton]
    exact isGreatest_singleton
  have hMpos : 0 < Real.sqrt
      ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3) := by
    apply Real.sqrt_pos.mpr
    positivity
  exact ((h3 _ hM hMpos).1 0 rfl).2.1

/-- The normalized curve attains `1` on the instance. -/
example : Real.sqrt ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3) /
      Real.sqrt ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3) = 1 := by
  have h3 := (R0_temperature_formula {0} (fun _ => 2) (fun _ => 3) (fun _ => 1)
    (fun _ => 1) (fun _ => 2) (fun _ => 4) (fun _ => 1/2) (fun _ => 1) 10 1
    (by norm_num) (by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => ⟨by norm_num, by norm_num⟩) (fun T _ => by norm_num)).2.2.1
  have hM : IsGreatest ((fun _ : ℝ => Real.sqrt
      ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3)) '' {0})
      (Real.sqrt ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3)) := by
    rw [Set.image_singleton]
    exact isGreatest_singleton
  have hMpos : 0 < Real.sqrt
      ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3) := by
    apply Real.sqrt_pos.mpr
    positivity
  obtain ⟨T, hT, hqT⟩ := (h3 _ hM hMpos).2
  have hT0 : T = 0 := Set.mem_singleton_iff.mp hT
  subst hT0
  exact hqT

/-- The rescaled reproduction number equals `1` at the maximizing temperature. -/
example : R0 (infectionMatrix 2 3 1 1 2 4 (1/2) 1 10) (removalMatrix 1 1) /
      ((1 / Real.sqrt (10*1)) *
        Real.sqrt ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3)) = 1 := by
  have h3 := (R0_temperature_formula {0} (fun _ => 2) (fun _ => 3) (fun _ => 1)
    (fun _ => 1) (fun _ => 2) (fun _ => 4) (fun _ => 1/2) (fun _ => 1) 10 1
    (by norm_num) (by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => ⟨by norm_num, by norm_num⟩) (fun T _ => by norm_num)).2.2.1
  have hM : IsGreatest ((fun _ : ℝ => Real.sqrt
      ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3)) '' {0})
      (Real.sqrt ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3)) := by
    rw [Set.image_singleton]
    exact isGreatest_singleton
  have hMpos : 0 < Real.sqrt
      ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3) := by
    apply Real.sqrt_pos.mpr
    positivity
  have hnorm := h3 _ hM hMpos
  have e1 := (hnorm.1 0 rfl).1
  obtain ⟨T, hT, hqT⟩ := hnorm.2
  have hT0 : T = 0 := Set.mem_singleton_iff.mp hT
  subst hT0
  calc R0 (infectionMatrix 2 3 1 1 2 4 (1/2) 1 10) (removalMatrix 1 1) /
        ((1 / Real.sqrt (10*1)) *
          Real.sqrt ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3))
        = Real.sqrt ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3) /
          Real.sqrt ((2:ℝ)^2*3*1*Real.exp (-1/2)*4*(1/2)*1/1^3) := e1
      _ = 1 := hqT

/-- Off the maximizer of a two-temperature domain, the normalized curve lies strictly
between `0` and `1`. -/
example : 0 < Real.sqrt (8 * Real.exp (-1/2)) / Real.sqrt (24 * Real.exp (-1/2)) ∧
    Real.sqrt (8 * Real.exp (-1/2)) / Real.sqrt (24 * Real.exp (-1/2)) < 1 := by
  have hthm := R0_temperature_formula ({0, 1} : Set ℝ) (fun _ => 2) (fun T => 1 + 2 * T)
    (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 4) (fun _ => 1/2) (fun _ => 1) 10 1
    (by norm_num) (by norm_num)
    (fun T _ => by norm_num)
    (fun T hT => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
      rcases hT with rfl | rfl <;> norm_num)
    (fun T _ => by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => ⟨by norm_num, by norm_num⟩) (fun T _ => by norm_num)
  have hq0 : (fun T : ℝ => Real.sqrt
      ((2:ℝ)^2 * (1 + 2*T) * 1 * Real.exp (-1/2) * 4 * (1/2) * 1 / 1^3)) 0
      = Real.sqrt (8 * Real.exp (-1/2)) := by
    have harg : (2:ℝ)^2 * (1 + 2*(0:ℝ)) * 1 * Real.exp (-1/2) * 4 * (1/2) * 1 / 1^3
        = 8 * Real.exp (-1/2) := by ring
    exact congrArg Real.sqrt harg
  have hq1 : (fun T : ℝ => Real.sqrt
      ((2:ℝ)^2 * (1 + 2*T) * 1 * Real.exp (-1/2) * 4 * (1/2) * 1 / 1^3)) 1
      = Real.sqrt (24 * Real.exp (-1/2)) := by
    have harg : (2:ℝ)^2 * (1 + 2*(1:ℝ)) * 1 * Real.exp (-1/2) * 4 * (1/2) * 1 / 1^3
        = 24 * Real.exp (-1/2) := by ring
    exact congrArg Real.sqrt harg
  have hM : IsGreatest ((fun T : ℝ => Real.sqrt
      ((2:ℝ)^2 * (1 + 2*T) * 1 * Real.exp (-1/2) * 4 * (1/2) * 1 / 1^3)) '' {0, 1})
      (Real.sqrt (24 * Real.exp (-1/2))) := by
    refine ⟨⟨1, by simp, hq1⟩, ?_⟩
    rw [mem_upperBounds]
    intro y hy
    obtain ⟨T, hT, rfl⟩ := hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl
    · rw [hq0]
      have hE : (0:ℝ) < Real.exp (-1/2) := Real.exp_pos _
      have hle : (8:ℝ) * Real.exp (-1/2) ≤ 24 * Real.exp (-1/2) := by linarith
      exact Real.sqrt_le_sqrt hle
    · rw [hq1]
  have hMpos : 0 < Real.sqrt (24 * Real.exp (-1/2)) := by
    apply Real.sqrt_pos.mpr
    positivity
  have h0mem : (0:ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have hnorm := (hthm.2.2.1 _ hM hMpos).1 0 h0mem
  have hR0pos : 0 < R0 (infectionMatrix 2 (1 + 2*(0:ℝ)) 1 1 2 4 (1/2) 1 10)
      (removalMatrix 1 1) :=
    (hthm.2.2.2 0 h0mem).mpr
      ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine ⟨?_, ?_⟩
  · rw [← hq0]
    exact hnorm.2.2.mpr hR0pos
  · rw [div_lt_one hMpos]
    have h8 : (0:ℝ) ≤ 8 * Real.exp (-1/2) := by positivity
    have hlt : (8:ℝ) * Real.exp (-1/2) < 24 * Real.exp (-1/2) := by
      have hE : (0:ℝ) < Real.exp (-1/2) := Real.exp_pos _
      linarith
    exact Real.sqrt_lt_sqrt h8 hlt

/-- On a two-temperature domain, the normalized curve attains `1` at the maximizing
temperature. -/
example : (fun T : ℝ => Real.sqrt
      ((2:ℝ)^2 * (1 + 2*T) * 1 * Real.exp (-1/2) * 4 * (1/2) * 1 / 1^3)) 1 /
      Real.sqrt (24 * Real.exp (-1/2)) = 1 := by
  have hthm := R0_temperature_formula ({0, 1} : Set ℝ) (fun _ => 2) (fun T => 1 + 2 * T)
    (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 4) (fun _ => 1/2) (fun _ => 1) 10 1
    (by norm_num) (by norm_num)
    (fun T _ => by norm_num)
    (fun T hT => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
      rcases hT with rfl | rfl <;> norm_num)
    (fun T _ => by norm_num)
    (fun T _ => by norm_num) (fun T _ => by norm_num) (fun T _ => by norm_num)
    (fun T _ => ⟨by norm_num, by norm_num⟩) (fun T _ => by norm_num)
  have hq0 : (fun T : ℝ => Real.sqrt
      ((2:ℝ)^2 * (1 + 2*T) * 1 * Real.exp (-1/2) * 4 * (1/2) * 1 / 1^3)) 0
      = Real.sqrt (8 * Real.exp (-1/2)) := by
    have harg : (2:ℝ)^2 * (1 + 2*(0:ℝ)) * 1 * Real.exp (-1/2) * 4 * (1/2) * 1 / 1^3
        = 8 * Real.exp (-1/2) := by ring
    exact congrArg Real.sqrt harg
  have hq1 : (fun T : ℝ => Real.sqrt
      ((2:ℝ)^2 * (1 + 2*T) * 1 * Real.exp (-1/2) * 4 * (1/2) * 1 / 1^3)) 1
      = Real.sqrt (24 * Real.exp (-1/2)) := by
    have harg : (2:ℝ)^2 * (1 + 2*(1:ℝ)) * 1 * Real.exp (-1/2) * 4 * (1/2) * 1 / 1^3
        = 24 * Real.exp (-1/2) := by ring
    exact congrArg Real.sqrt harg
  have hM : IsGreatest ((fun T : ℝ => Real.sqrt
      ((2:ℝ)^2 * (1 + 2*T) * 1 * Real.exp (-1/2) * 4 * (1/2) * 1 / 1^3)) '' {0, 1})
      (Real.sqrt (24 * Real.exp (-1/2))) := by
    refine ⟨⟨1, by simp, hq1⟩, ?_⟩
    rw [mem_upperBounds]
    intro y hy
    obtain ⟨T, hT, rfl⟩ := hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl
    · rw [hq0]
      have hE : (0:ℝ) < Real.exp (-1/2) := Real.exp_pos _
      have hle : (8:ℝ) * Real.exp (-1/2) ≤ 24 * Real.exp (-1/2) := by linarith
      exact Real.sqrt_le_sqrt hle
    · rw [hq1]
  have hMpos : 0 < Real.sqrt (24 * Real.exp (-1/2)) := by
    apply Real.sqrt_pos.mpr
    positivity
  obtain ⟨T, hT, hqT⟩ := (hthm.2.2.1 _ hM hMpos).2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
  rcases hT with rfl | rfl
  · exfalso
    have hlt : (fun T : ℝ => Real.sqrt
        ((2:ℝ)^2 * (1 + 2*T) * 1 * Real.exp (-1/2) * 4 * (1/2) * 1 / 1^3)) 0 /
        Real.sqrt (24 * Real.exp (-1/2)) < 1 := by
      rw [hq0, div_lt_one hMpos]
      have h8 : (0:ℝ) ≤ 8 * Real.exp (-1/2) := by positivity
      have hlt8 : (8:ℝ) * Real.exp (-1/2) < 24 * Real.exp (-1/2) := by
        have hE : (0:ℝ) < Real.exp (-1/2) := Real.exp_pos _
        linarith
      exact Real.sqrt_lt_sqrt h8 hlt8
    have hqT0 : (fun T : ℝ => Real.sqrt
        ((2:ℝ)^2 * (1 + 2*T) * 1 * Real.exp (-1/2) * 4 * (1/2) * 1 / 1^3)) 0 /
        Real.sqrt (24 * Real.exp (-1/2)) = 1 := hqT
    rw [hqT0] at hlt
    exact lt_irrefl 1 hlt
  · exact hqT

end DomainsTest.Biology.Epidemiology.TemperatureDependentReproductionNumber
