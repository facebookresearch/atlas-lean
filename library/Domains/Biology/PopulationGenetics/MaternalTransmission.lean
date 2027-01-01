/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Basic

/-!
# Maternal transmission

The model specified here tracks the fraction of infected females at successive censuses.
Only infected mothers transmit the element. The fraction of daughters is independent of
infection, with no further differential survival and no paternal effects. The update is
deterministic; invasion here does not refer to persistence in a finite population.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.MaternalTransmission

open Set

/-- **Parameters of the maternal transmission model.** Constant positive reproductive
weights for infected and uninfected mothers and a transmission failure probability
in `[0, 1)`.

Source: introduced here. -/
structure Parameters where
  /-- Reproductive weight of an infected mother. -/
  wI : ℝ
  /-- Reproductive weight of an uninfected mother. -/
  wU : ℝ
  /-- Fraction of an infected mother's viable offspring that do not inherit the element. -/
  μ : ℝ
  /-- The infected weight is positive. -/
  wI_pos : 0 < wI
  /-- The uninfected weight is positive. -/
  wU_pos : 0 < wU
  /-- Failure is nonnegative and transmission is not completely lost. -/
  μ_mem : μ ∈ Ico (0 : ℝ) 1

variable (p : Parameters)

/-- **Female infection frequency under maternal transmission.** One generation updates
`c ∈ [0, 1]` with positive weights `wI, wU` and failure probability `0 ≤ μ < 1` to
`A c / (wI c + wU (1 - c))`, where `A = (1 - μ) wI` and the denominator is also
`wU + B c` for `B = wI - wU`. The formula extends to all reals by total division.

Source: introduced here. -/
noncomputable def step (c : ℝ) : ℝ :=
  (1 - p.μ) * p.wI * c / (p.wI * c + p.wU * (1 - c))

private theorem step_mapsTo : MapsTo (step p) (Icc 0 1) (Icc 0 1) := by
  intro c hc
  have hI := mul_nonneg p.wI_pos.le hc.1
  have hU := mul_nonneg p.wU_pos.le (sub_nonneg.mpr hc.2)
  have hden : 0 < p.wI * c + p.wU * (1 - c) := by
    rcases hc.1.eq_or_lt with rfl | h
    · simpa using p.wU_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos p.wI_pos h) hU
  unfold step
  rw [mul_assoc]
  exact ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr p.μ_mem.2.le) hI) hden.le,
    (div_le_one hden).mpr ((mul_le_of_le_one_left hI (sub_le_self _ p.μ_mem.1)).trans
      (le_add_of_nonneg_right hU))⟩

/-- **Frequency trajectory under maternal transmission.** The female infection frequency
after `t` iterations of `step` with fixed parameters `p`, starting at `c₀ ∈ [0, 1]`
in generation zero.

Source: introduced here. -/
noncomputable def frequency (c₀ : Icc (0 : ℝ) 1) (t : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨(step p)^[t] c₀, by exact (step_mapsTo p).iterate t c₀.property⟩

/-- **Strict invasion from rarity under maternal transmission.** For some `0 < δ ≤ 1`,
one step with parameters `p` increases every frequency strictly between zero and `δ`.

Source: introduced here. -/
def StrictInvasionFromRarity : Prop :=
  ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ c ∈ Ioo 0 δ, c < step p c

end Domains.Biology.PopulationGenetics.MaternalTransmission
