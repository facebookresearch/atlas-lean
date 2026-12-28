/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.PiecewiseContractionIFNetwork
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for the piecewise contraction of integrate-and-fire networks -/

@[expose] public section

open Domains.Biology.Neuroscience.RasterDynamics MeasureTheory Set

noncomputable section

private def passive : Network 1 where
  θ := 1
  τ := 1
  τ_pos := zero_lt_one
  g := fun _ _ _ => 1
  i := fun _ _ _ => 0
  integrable_g := fun _ _ => intervalIntegrable_const
  leak_le := by simp
  integrable_input := by simp

private def spikeCurrent (h : List (Fin 1 → Bool)) (k : Fin 1) : ℝ :=
  match h with
  | [] => 0
  | b :: _ => if b k then 1 else 0

private def spikeDriven : Network 1 :=
  { passive with
    i := fun h k _ => spikeCurrent h k
    integrable_input := by
      intro h k
      change IntervalIntegrable
        (fun s : ℝ => spikeCurrent h k * Real.exp (-(∫ _ in s..1, (1 : ℝ)))) volume 0 1
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, neg_sub]
      exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_id.sub continuous_const))).intervalIntegrable _ _ }

-- At threshold the new firing bit switches the unit current on, even though the past is empty.
-- The initial voltage is erased but the weighted input has strictly positive mass.
example : (spikeDriven.run (fun _ => 1) 1).2 0 = 1 - Real.exp (-1) ∧
    0 < (spikeDriven.run (fun _ => 1) 1).2 0 := by
  have hv : (spikeDriven.run (fun _ => 1) 1).2 0 = 1 - Real.exp (-1) := by
    simp [Network.run, Network.step, Network.factor, Network.input, firing, spikeDriven,
      passive, spikeCurrent, neg_sub]
  rw [hv]
  exact ⟨rfl, sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))⟩

-- A reset retains the current of this very step, with no assumption that the input vanishes.
example (D : Network 1) (h : List (Fin 1 → Bool)) (x : Fin 1 → ℝ) (hx : x 0 = D.θ) :
    D.step h (firing D.θ x) x 0 = D.input (firing D.θ x :: h) 0 := by
  simp [Network.step, Network.factor, firing, hx]

-- Equality fires, so the boundary voltage is reset rather than multiplied by the leak.
example : (passive.run (fun _ => 1) 1).2 0 = 0 := by
  simp [Network.run, Network.step, Network.factor, Network.input, firing, passive]

-- Half threshold is on the other branch. Its attenuation is the integrated leak, not zero.
example : (passive.run (fun _ => 1 / 2) 1).2 0 = Real.exp (-1) * (1 / 2) := by
  norm_num [Network.run, Network.step, Network.factor, Network.gamma, Network.input, firing,
    passive]

-- The all-spike atom is genuinely realized in the closed box, so its image is not empty.
example : (fun x => (passive.run x 1).2) '' passive.atom 0 2 [fun _ => true] = {0} := by
  have hx : (fun _ : Fin 1 => (1 : ℝ)) ∈ passive.atom 0 2 [fun _ => true] := by
    refine ⟨⟨fun _ => zero_le_one, fun _ => one_le_two⟩, ?_⟩
    funext k
    simp [Network.branch, firing, passive]
  have he := passive.image_atom_of_all_fire 0 2 [fun _ => true] ⟨_, hx⟩
    (fun _ => ⟨_, List.mem_cons_self, rfl⟩)
  have hz : passive.branch [fun _ => true] 0 = 0 := by
    funext k
    simp [Network.branch, Network.step, Network.factor, Network.input, passive]
  exact he.trans (congrArg Set.singleton hz)

-- An impossible two-step raster: after the first reset this undriven neuron is silent.
example : passive.atom 0 2 [fun _ => true, fun _ => true] = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hb := congrFun hx.2 (0 : Fin 1)
  norm_num [Network.branch, Network.step, Network.factor, Network.input, firing, passive] at hb

-- Two neurons need not fire at the same step for both initial voltages to be erased.
example (D : Network 2) (x y : Fin 2 → ℝ) :
    D.branch [fun k => decide (k = 0), fun k => decide (k ≠ 0)] x =
      D.branch [fun k => decide (k = 0), fun k => decide (k ≠ 0)] y := by
  funext k
  by_cases hk : k = 0 <;> simp [Network.branch, Network.step, Network.factor, hk]

end
