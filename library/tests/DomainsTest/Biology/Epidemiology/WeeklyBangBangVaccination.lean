/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.WeeklyBangBangVaccination

open MathlibExt.Biology.Epidemiology.WeeklyBangBangVaccination Set

variable {K d : ℕ}

-- The horizon of a two-week model is 14 days.
example (M : Model K d) (h : M.weeks = 2) : M.horizon = 14 := by
  rw [Model.horizon, h]
  norm_num

-- The first day of week `w` shifted by `ε` lies in that week's window when `2ε ≤ 7`.
example (M : Model K d) (w : ℕ) (h : 2 * M.ε ≤ 7) :
    7 * (w : ℝ) + M.ε ∈ M.weekWindow w := by
  simp only [Model.weekWindow, mem_Icc]
  constructor <;> linarith

-- Not vaccinating at all is an admissible control.
example (M : Model K d) : M.IsControl (fun _ _ => 0) :=
  ⟨measurable_const, fun _ _ => le_rfl, 0, fun _ _ _ => le_rfl⟩

-- A negative vaccination rate is not a control.
example (M : Model K d) [NeZero K] : ¬ M.IsControl (fun _ _ => -1) := by
  intro h
  have h0 := h.2.1 0 0
  norm_num at h0

-- With no vaccinations and a zero health cost, the cost of a strategy is zero.
example (M : Model K d) (hf₀ : ∀ y, M.f₀ y = 0) (x : ℝ → Fin K → Fin d → ℝ) :
    M.cost x (fun _ => 0) = 0 := by
  simp [Model.cost, hf₀]

-- Zero infection, linear health cost `∑ₖ yₖ` and zero progression are linear data of the
-- source's Assumption 1: vaccination reaches the cost-bearing stage `Model.first` itself.
example (M : Model K d) (hf : ∀ j y, M.f j y = 0) (hf₀ : ∀ y, M.f₀ y = ∑ k, y k)
    (hg : ∀ y k, M.g y k = 0) :
    M.IsLinearData (fun _ _ _ => 0) (fun _ => 1) (fun _ _ => 0) := by
  refine ⟨fun j y => by simp [hf], fun _ _ _ => le_rfl, fun y => by simp [hf₀],
    fun _ => by norm_num, fun y k => by simp [hg], fun _ _ _ => le_rfl, M.first,
    by norm_num, Relation.ReflTransGen.refl⟩
