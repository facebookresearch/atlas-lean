/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.DelayedMalaria.Model
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The endemic state of the delayed malaria model

Page credit: S. Guo, M. He and J.-A. Cui, *Global stability of a time-delayed malaria model
with standard incidence rate*, arXiv:2210.17251 (2022), §3, Lemma 3.1 (not read; unverified).
-/

@[expose] public section

noncomputable section

open Set Real

namespace Domains.Biology.Epidemiology.DelayedMalaria.Parameters

variable (p : Parameters)

/-- Basic reproduction number of the standard-incidence model. -/
def R₀ : ℝ := √(p.c * p.k * p.b / (p.m ^ 2 * p.n))

/-- Limiting host total, with susceptibles taken one delay earlier than infected hosts. -/
def H : ℝ := p.b / p.m

/-- Equilibrium total vector count. -/
def K : ℝ := p.a / p.n

/-- Infected host count at the endemic equilibrium when `R₀ > 1`. -/
def X : ℝ := (p.c * p.k * p.H - p.m * p.n) / (p.k * (p.c + p.m))

/-- Infected fraction of vectors at the endemic equilibrium when `R₀ > 1`. -/
def Y : ℝ := p.k * p.X / (p.n + p.k * p.X)

/-- Endemic state in the supercritical regime. -/
def endemic : State := ![p.H - p.X, p.X, p.K * (1 - p.Y), p.K * p.Y]

/-- All four counts are positive and constant histories give zero rates. -/
def IsEndemic (z : State) : Prop := (∀ i, 0 < z i) ∧ p.field z z = 0

/-- The limiting shifted host total `H = b / m` is positive. -/
theorem H_pos : 0 < p.H := div_pos p.hb p.hm

/-- The limiting vector total `K = a / n` is positive. -/
theorem K_pos : 0 < p.K := div_pos p.ha p.hn

/-- Equilibrium identities for recruitment. -/
theorem recruitment : p.m * p.H = p.b ∧ p.n * p.K = p.a :=
  ⟨mul_div_cancel₀ _ p.hm.ne', mul_div_cancel₀ _ p.hn.ne'⟩

/-- The supercritical infected count is positive and equals its expression in terms of `R₀`. -/
theorem infected_level (hr : 1 < p.R₀) : 0 < p.X ∧
    p.X = p.b * p.n * (p.R₀ ^ 2 - 1) / (p.b * p.k + p.n * p.m * p.R₀ ^ 2) := by
  have hm := p.hm
  have hn := p.hn
  have hc := p.hc
  have hk := p.hk
  have hb := p.hb
  have he : p.R₀ ^ 2 = p.c * p.k * p.b / (p.m ^ 2 * p.n) := Real.sq_sqrt (by positivity)
  have h : 1 < p.R₀ ^ 2 := one_lt_pow₀ hr (by decide)
  have hX : p.X = p.b * p.n * (p.R₀ ^ 2 - 1) / (p.b * p.k + p.n * p.m * p.R₀ ^ 2) := by
    rw [he, X, H]
    field_simp
    ring
  exact ⟨hX.symm ▸ div_pos (mul_pos (mul_pos hb hn) (sub_pos.mpr h)) (by positivity), hX⟩

/-- In the supercritical regime each infected coordinate is strictly interior. The
incidence and removal terms agree for each infected class. -/
theorem balance (hr : 1 < p.R₀) : 0 < p.X ∧ p.X < p.H ∧ 0 < p.Y ∧ p.Y < 1 ∧
    p.c * (p.H - p.X) * p.Y = p.m * p.X ∧ p.k * p.X * (1 - p.Y) = p.n * p.Y := by
  have hx := (p.infected_level hr).1
  have hm := p.hm
  have hn := p.hn
  have hc := p.hc
  have hk := p.hk
  have hq : 0 < p.n + p.k * p.X := by positivity
  have e : p.X * (p.k * (p.c + p.m)) = p.c * p.k * p.H - p.m * p.n :=
    div_mul_cancel₀ _ (by positivity)
  have h₁ : p.c * (p.H - p.X) = p.m * (p.n + p.k * p.X) / p.k := by
    rw [eq_div_iff hk.ne']
    linarith only [e]
  have h₂ : p.X < p.H := sub_pos.mp (pos_of_mul_pos_right
    (h₁.symm ▸ div_pos (mul_pos hm hq) hk) hc.le)
  refine ⟨hx, h₂, div_pos (mul_pos hk hx) hq, (div_lt_one hq).mpr (by linarith), ?_, ?_⟩
  · rw [h₁, Y]
    field_simp
  · rw [Y]
    field_simp
    ring

/-- The endemic formula has total vector count `K` and vector prevalence `Y`. -/
theorem endemic_total : total p.endemic = p.K ∧ fraction p.endemic = p.Y := by
  have ht : total p.endemic = p.K := by
    change p.K * (1 - p.Y) + p.K * p.Y = p.K
    ring
  refine ⟨ht, ?_⟩
  rw [fraction, ht]
  exact mul_div_cancel_left₀ _ p.K_pos.ne'

/-- When `R₀ > 1`, the displayed endemic state is an equilibrium with all four counts
positive. -/
theorem isEndemic (hr : 1 < p.R₀) : p.IsEndemic p.endemic := by
  obtain ⟨hx, hx', hy, hy', e, f⟩ := p.balance hr
  constructor
  · intro i
    fin_cases i
    · exact sub_pos.mpr hx'
    · exact hx
    · exact mul_pos p.K_pos (sub_pos.mpr hy')
    · exact mul_pos p.K_pos hy
  · have he : p.hostFlow p.endemic = p.m * p.X := by
      rw [hostFlow, p.endemic_total.2]
      exact (mul_right_comm _ _ _).trans e
    have hf : p.vectorFlow p.endemic = p.n * (p.K * p.Y) := by
      change p.k * p.X * (p.K * (1 - p.Y)) = _
      linear_combination p.K * f
    funext i
    rw [field, he, hf]
    fin_cases i <;> simp [endemic] <;> linarith [p.recruitment.1, p.recruitment.2]

end Domains.Biology.Epidemiology.DelayedMalaria.Parameters
