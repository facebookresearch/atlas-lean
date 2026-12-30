/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.WeeklyBangBangVaccinationWeeklyBangBangOptimalVaccination

open Set
open MathlibExt.Biology.Epidemiology.WeeklyBangBangVaccination
open WantedExt.Biology.Epidemiology.WeeklyBangBangVaccinationWanted

namespace DomainsTest.Biology.Epidemiology.WeeklyBangBangVaccinationWeeklyBangBangOptimalVaccination

private def oneWeek : Model 1 1 where
  n := fun _ => 1
  f := fun _ _ => 0
  g := fun _ _ => 0
  f₀ := fun _ => 0
  first := 0
  cv := 1
  vmax := fun _ => 1
  weeks := 1
  supply := fun _ => 3
  Dsmooth := fun _ => 3
  ε := 1

private theorem oneWeek_admissible : oneWeek.IsAdmissible := by
  refine ⟨fun _ => by norm_num [oneWeek], fun _ => contDiff_const,
    fun _ _ _ => le_rfl, contDiff_const, rfl, fun _ => by simp [oneWeek],
    fun _ _ _ _ => le_rfl, contDiff_const, fun _ _ => le_rfl,
    by norm_num [oneWeek], fun _ => by norm_num [oneWeek], fun _ => by norm_num [oneWeek],
    by norm_num [oneWeek], by norm_num [oneWeek], contDiff_const, ?_, ?_⟩
  · intro w hw t ht
    change w < 1 at hw
    obtain rfl : w = 0 := by omega
    simp [oneWeek]
  · intro t ht
    norm_num [oneWeek]

-- A positive vaccination rate over a full week has a well-defined trajectory.
example :
    ∃ s x V, oneWeek.IsSolution (fun _ _ => 1) s x V ∧
      (∀ i, s 0 i = 10) ∧ (∀ i k, x 0 i k = 2) ∧ V 0 = 0 := by
  have hu : oneWeek.IsControl (fun _ _ => 1) :=
    ⟨measurable_const, fun _ _ => zero_le_one, 1, fun _ _ _ => le_rfl⟩
  exact ((weekly_bang_bang_optimal_vaccination oneWeek oneWeek_admissible
    (fun _ => 10) (fun _ _ => 2) (fun _ => by norm_num) (fun _ _ => by norm_num)).1 _ hu).1

-- The capacity gives a uniform susceptible lower bound, so the cost attains its infimum.
example : ∃ u s x V, oneWeek.IsOptimalProcess (fun _ => 10) (fun _ _ => 2) u s x V := by
  apply (weekly_bang_bang_optimal_vaccination oneWeek oneWeek_admissible
    (fun _ => 10) (fun _ _ => 2) (fun _ => by norm_num) (fun _ _ => by norm_num)).2.1
  refine ⟨fun _ => 3, fun _ => by norm_num, ?_⟩
  intro u s x V hp t ht i
  have he := (hp.2.1.2.2.2 t ht).1 i
  rw [hp.2.2.1 i] at he
  simp only [oneWeek, mul_zero, zero_add] at he
  have ht7 : t ≤ 7 := by simpa [oneWeek, Model.horizon] using ht.2
  have hcap (r : ℝ) (hr : r ∈ Ioc 0 t) : |u r i * s r i| ≤ 1 := by
    have h := hp.2.2.2.2.2.1 r ⟨hr.1.le, hr.2.trans ht.2⟩ i
    rw [abs_of_nonneg h.1]
    exact h.2
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun r => u r i * s r i) (C := 1) (fun r hr => by
      rw [uIoc_of_le ht.1] at hr
      simpa only [Real.norm_eq_abs] using hcap r hr)
  rw [sub_zero, abs_of_nonneg ht.1, one_mul, Real.norm_eq_abs] at hi
  linarith [le_abs_self (∫ r in (0 : ℝ)..t, u r i * s r i)]

end DomainsTest.Biology.Epidemiology.WeeklyBangBangVaccinationWeeklyBangBangOptimalVaccination
