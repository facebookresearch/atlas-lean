/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PeriodicScreening
import Mathlib.Tactic.NormNum

/-!
# Tests for the detection delay of periodic screening
-/

namespace DomainsTest.Biology.Epidemiology.PeriodicScreening

open Domains.Biology.Epidemiology.PeriodicScreening

-- A function above the threshold `1` exactly on the days `3, …, 7`.
private noncomputable def bump (t : ℤ) : ℝ := if 3 ≤ t ∧ t ≤ 7 then 10 else 0

private theorem mem_positiveDays_bump {t : ℤ} : t ∈ positiveDays bump 1 ↔ 3 ≤ t ∧ t ≤ 7 := by
  by_cases h : 3 ≤ t ∧ t ≤ 7 <;> simp [positiveDays, bump, h]

private theorem isLeast_bump : IsLeast (positiveDays bump 1) 3 :=
  ⟨mem_positiveDays_bump.2 (by norm_num), fun _ ht => (mem_positiveDays_bump.1 ht).1⟩

private theorem run_bump : Set.Ico (3 : ℤ) (3 + ((3 : ℕ) : ℤ)) ⊆ positiveDays bump 1 := by
  intro t ht
  simp only [Set.mem_Ico] at ht
  exact mem_positiveDays_bump.2 (by omega)

-- With period `3`, the phase `1` first tests positive on day `4`.
example : IsFirstPositiveTest bump 1 3 1 4 := by
  refine ⟨⟨mem_positiveDays_bump.2 (by norm_num), show (4 : ℤ) ≡ 1 [ZMOD ((3 : ℕ) : ℤ)] by decide⟩,
    fun t ⟨ht, hm⟩ => ?_⟩
  have h3 := (mem_positiveDays_bump.1 ht).1
  have hm' : t % 3 = 1 % 3 := hm
  omega

-- The theorem: every phase detects, by day `3 + 3 - 1 = 5`.
example (φ : ℤ) (hφ : φ ∈ Set.Ico (0 : ℤ) 3) : Detects bump 1 3 φ :=
  (detection_delay_bound (by norm_num) isLeast_bump run_bump φ hφ).1

example (φ τ : ℤ) (hφ : φ ∈ Set.Ico (0 : ℤ) 3) (h : IsFirstPositiveTest bump 1 3 φ τ) :
    τ ≤ 5 := by
  have := (detection_delay_bound (by norm_num) isLeast_bump run_bump φ hφ).2.1 τ h
  omega

-- With daily testing the first positive test is the first day above the threshold.
example (τ : ℤ) (h : IsFirstPositiveTest bump 1 1 0 τ) : τ = 3 := by
  refine (detection_delay_bound le_rfl isLeast_bump ?_ 0 (by norm_num)).2.2 rfl τ h
  intro t ht
  simp only [Set.mem_Ico] at ht
  exact mem_positiveDays_bump.2 (by omega)

-- Without the run of consecutive days a phase can miss: above the threshold only on day `0`,
-- the phase `1` of period `2` never tests positive.
private noncomputable def spike (t : ℤ) : ℝ := if t = 0 then 10 else 0

example : ¬ Detects spike 1 2 1 := by
  rintro ⟨τ, ⟨hτ, hm⟩, -⟩
  have h0 : τ = 0 := by
    by_contra h
    norm_num [positiveDays, spike, h] at hτ
  have hm' : τ % 2 = 1 % 2 := hm
  omega

end DomainsTest.Biology.Epidemiology.PeriodicScreening
