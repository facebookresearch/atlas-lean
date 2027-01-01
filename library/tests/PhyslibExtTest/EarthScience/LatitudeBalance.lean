/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.EarthScience.LatitudeBalance
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PhyslibExtTest.EarthScience.LatitudeBalance

open _root_.LatitudeBalance Filter Set
open scoped ContDiff Topology

-- Taking the complement preserves smoothness in temperature in both directions.
example (a : ℝ → ℝ) : ContDiff ℝ ∞ a ↔ ContDiff ℝ ∞ (fun u ↦ 1 - a u) := by
  refine ⟨fun h ↦ contDiff_const.sub h, fun h ↦ ?_⟩
  simpa using (contDiff_const (c := (1 : ℝ))).sub h

-- Coalbedo is 1/4 below freezing, 1 above it and 1/2 at the threshold itself.
private noncomputable def stepModel : Model where
  C := 1
  D := 1
  Q := 8
  A := 4
  B := 1
  ice := 0
  positive := by norm_num
  sun := fun _ ↦ 1
  cont := continuousOn_const
  evenSun := fun _ _ ↦ rfl
  lit := fun _ _ ↦ zero_lt_one
  norm := by simp [intervalIntegral.integral_const]
  albedo := fun _ u ↦ if 0 < u then 0 else if u < 0 then 3 / 4 else 1 / 2
  range := by
    intro x _ u
    split_ifs <;> norm_num
  law := by
    refine .inr ⟨1, 1 / 4, by norm_num, ?_⟩
    intro x _ u
    exact ⟨fun h ↦ by simp [h], fun h ↦ by norm_num [h, not_lt.mpr h.le]⟩

-- The threshold value balances outgoing radiation for the constant zero solution.
private lemma freezing : solves stepModel (fun _ _ ↦ 0) := by
  intro t _
  have hf : flux (fun _ _ ↦ 0) t = fun _ ↦ 0 := by ext; simp [flux]
  rw [hf]
  refine ⟨tendsto_const_nhds, tendsto_const_nhds, ?_⟩
  intro x _
  refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _, ?_⟩
  norm_num [stepModel]

example : deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 :=
  ((rules stepModel _ freezing 1 zero_lt_one).2.2.2 (fun _ _ ↦ rfl)).1

example : iceLine stepModel (fun x ↦ 1 / 2 - |x|) (1 / 2) := by
  refine ⟨by norm_num, by norm_num [stepModel], ?_⟩
  intro x _
  exact ⟨fun h ↦ sub_pos.mpr h, fun h ↦ sub_neg.mpr h⟩

-- A smooth albedo varying with latitude admits the asymmetric solution T(x,t) = x.
private noncomputable def tilted : Model :=
  { stepModel with
    albedo := fun x _ ↦ 1 - (4 + 3 * x) / 8
    range := by
      rintro x ⟨hx, hx'⟩ u
      constructor <;> linarith
    law := .inl fun _ _ ↦ contDiff_const }

example : solves tilted (fun x _ ↦ x) ∧ deriv (fun x : ℝ ↦ x) 0 ≠ 0 := by
  refine ⟨?_, by simp⟩
  intro t _
  have hf : flux (fun x _ ↦ x) t = fun x ↦ 1 - x ^ 2 := by ext; simp [flux]
  rw [hf]
  have hd (x : ℝ) : HasDerivAt (fun y ↦ 1 - y ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
  refine ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
  · simpa using (hd (-1)).continuousAt.tendsto
  · simpa using (hd 1).continuousAt.tendsto
  intro x _
  refine ⟨differentiableAt_id, differentiableAt_const _, (hd x).differentiableAt, ?_⟩
  simp only [tilted, stepModel, one_mul, deriv_const, (hd x).deriv]
  norm_num
  ring

end PhyslibExtTest.EarthScience.LatitudeBalance
