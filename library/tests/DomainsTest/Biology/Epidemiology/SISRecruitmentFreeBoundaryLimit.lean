/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SISRecruitmentFreeBoundaryLimit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-!
# Constant risk and isolated endpoint minima

With unit rates and recruitment three on the unit interval, the equilibrium has susceptible level
two and unit infected mass. With recovery `1 + x * (1 - x)`, the limit touches the minimum risk at
both endpoints and stays strictly above it in the interior.
-/

open MeasureTheory Set Filter Topology

namespace WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted

private theorem equilibrium_one (d : ℝ) :
    IsEndemicEquilibrium 1 1 d 3 (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => 2) (fun _ => 1) := by
  refine ⟨contDiffOn_const, contDiffOn_const, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The same limit realizes the weak equation, contact throughout the interval, and unit mass. -/
example : ∃ (u : ℝ → ℝ) (μ : Measure ℝ), IsWeakFreeBoundarySolution 1 1 3 u (fun _ => 1) μ ∧
    (∀ x ∈ Icc (0 : ℝ) 1, u x = 2) ∧ (∫ _x in Icc (0 : ℝ) 1, (1 : ℝ) ∂μ) = 1 := by
  let f : ℝ → ℝ := fun _ => 1
  have hp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < f x := fun _ _ => zero_lt_one
  have hh : ∃ r C : NNReal, 0 < r ∧ HolderOnWith C r f (Icc 0 1) :=
    ⟨1, 0, zero_lt_one, fun _ _ _ _ => by simp [f]⟩
  have hr x : riskFunction f f f x = 2 := by norm_num [riskFunction, f]
  obtain ⟨_, _, u, μ, _, _, _, hw, _, hμ, _, _, _, hb, _⟩ :=
    exists_freeBoundary_limit 1 3 1 (by norm_num) (by norm_num) (by norm_num) f f f hp hp hp
      hh hh hh (fun x _ => by rw [hr]; norm_num) 2 ⟨0, by simp, hr 0⟩
      (fun x _ => (hr x).ge) (fun n => 1 / ((n : ℝ) + 1)) (fun _ _ => 2) (fun _ _ => 1)
      (fun n => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => equilibrium_one _)
  refine ⟨u, μ, hw, fun x hx => le_antisymm ((hb x hx).2.trans (hr x).le) (hb x hx).1, ?_⟩
  apply tendsto_nhds_unique (hμ (fun _ => 1) continuousOn_const)
  simp

private def recovery (x : ℝ) : ℝ := 1 + x * (1 - x)

/-- With risk minimal only at the two endpoints, the susceptible limit is strictly above the
minimum throughout the open interval. -/
example (S I : ℕ → ℝ → ℝ)
    (he : ∀ n : ℕ, IsEndemicEquilibrium 1 1 (1 / ((n : ℝ) + 1)) 3 (fun _ => 1) recovery
      (fun _ => 1) (S n) (I n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℝ → ℝ, TendstoUniformlyOn (S ∘ φ) u atTop (Icc 0 1) ∧
      u 0 = 2 ∧ u 1 = 2 ∧ ∀ x ∈ Ioo 0 1, 2 < u x := by
  let f : ℝ → ℝ := fun _ => 1
  have h₁ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < f x := fun _ _ => zero_lt_one
  have hh : ∃ r C : NNReal, 0 < r ∧ HolderOnWith C r f (Icc 0 1) :=
    ⟨1, 0, zero_lt_one, fun _ _ _ _ => by simp [f]⟩
  have hd : ContDiff ℝ 1 recovery := by unfold recovery; fun_prop
  obtain ⟨K, hK⟩ := hd.contDiffOn.exists_lipschitzOnWith (by decide : 1 ≠ (0 : WithTop ℕ∞))
    (convex_Icc (0 : ℝ) 1) isCompact_Icc
  let h := riskFunction f recovery f
  have hr x : h x = 2 + x * (1 - x) := by simp [h, riskFunction, f, recovery]; ring
  have hmin x (hx : x ∈ Icc (0 : ℝ) 1) : 2 ≤ h x := by
    rw [hr]; linarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  obtain ⟨φ, hφ, u, _, _, _, _, _, hu, _, _, _, _, hb, _, hgap⟩ :=
    exists_freeBoundary_limit 1 3 1 (by norm_num) (by norm_num) (by norm_num) f recovery f h₁
      (fun x hx => by dsimp [recovery]; linarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]) h₁
      hh ⟨1, K, zero_lt_one, hK.holderOnWith⟩ hh (fun x _ => by
        change h x < 3; rw [hr]; nlinarith [sq_nonneg (x - 1 / 2)]) 2
      ⟨0, by simp, by change h 0 = 2; simp [hr]⟩ hmin _ S I (fun n => by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat he
  have A : 0 ∈ highRiskSet f recovery f 1 2 := ⟨by simp, by change h 0 = 2; simp [hr]⟩
  have B : 1 ∈ highRiskSet f recovery f 1 2 := ⟨by simp, by change h 1 = 2; simp [hr]⟩
  refine ⟨φ, hφ, u, hu, le_antisymm ((hb 0 A.1).2.trans A.2.le) (hb 0 A.1).1,
    le_antisymm ((hb 1 B.1).2.trans B.2.le) (hb 1 B.1).1, hgap 0 1 A B zero_lt_one ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' : h x = 2 := hx.2.2
  rw [hr] at hx'
  linarith [mul_pos hx.1.1 (sub_pos.mpr hx.1.2)]

end WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted
