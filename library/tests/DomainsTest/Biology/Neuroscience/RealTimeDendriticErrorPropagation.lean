/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.RealTimeDendriticErrorPropagation

/-! The recurrent neuron's weak limit `-W 0 (.inr 0)` vanishes exactly at zero recurrent weight,
while the Dirac example assumes `IsFilteredInput` and tests the rate at the atom. -/

namespace DomainsTest.Biology.Neuroscience.RealTimeDendriticErrorPropagation

open MeasureTheory Filter Topology Set
open scoped ContDiff Matrix.Norms.Elementwise
open WantedExt.Biology.NeuronalLeastActionWanted
open WantedExt.Biology.RealTimeDendriticErrorPropagationWanted

private def neuron : Network 1 0 where
  inputWeights := 0
  recurrentWeights := 0
  transfer := fun _ => 1
  tau := 1
  beta := 0
  outputs := Finset.univ
  inputVoltage := fun _ => Fin.elim0
  targetVoltage := fun _ _ => 0

private noncomputable def response (β : ℝ) (W : Weights 1 0) (_ : ℝ) (_ : Fin 1) : ℝ :=
  W 0 (.inr 0) / (1 + β)

private theorem energy_one (β t y : ℝ) (W : Weights 1 0) (v : Fin 1 → ℝ) (i : Fin 1) :
    lagrangian (networkAt neuron β W) t (Function.update v i y) =
      (y - W 0 (.inr 0)) ^ 2 / 2 + β / 2 * y ^ 2 := by
  fin_cases i
  simp [lagrangian, mismatch, filteredDrive, networkAt, neuron, Matrix.mulVec, dotProduct]

private theorem gradient_zero (β : ℝ) (hβ : 0 ≤ β) (W : Weights 1 0) (t : ℝ) (i : Fin 1) :
    WantedExt.Biology.NeuronalLeastActionWanted.gradient (networkAt neuron β W) (response β W) t i =
      0 := by
  unfold WantedExt.Biology.NeuronalLeastActionWanted.gradient
  simp_rw [energy_one]
  let x := response β W t i
  have hd := (((((hasDerivAt_id x).sub_const (W 0 (.inr 0))).fun_pow 2).div_const 2).fun_add
    (((hasDerivAt_id x).fun_pow 2).const_mul (β / 2))).deriv
  apply hd.trans
  dsimp [x, response]
  have hn : 1 + β ≠ 0 := by positivity
  field_simp
  ring

private theorem free_cost_derivative (W : Weights 1 0) (t : ℝ) :
    weightDerivative (fun V => outputCost neuron t (response 0 V t)) W 0 (.inr 0) =
      W 0 (.inr 0) := by
  have hp := (hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr (0 : Fin 1)) (W 0)).comp W
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) W)
  have h := congrArg (fun L : Weights 1 0 →L[ℝ] ℝ => L (Matrix.single 0 (.inr 0) 1))
    ((hp.pow 2).mul_const (2 : ℝ)⁻¹).fderiv
  simp only [weightDerivative, outputCost, neuron, response, add_zero, inv_one, mul_one,
    Finset.univ_unique, Finset.sum_singleton, zero_sub, even_two.neg_pow, div_eq_mul_inv]
  apply h.trans
  change (2 : ℝ)⁻¹ * ((2 • W 0 (.inr 0) ^ (2 - 1)) * 1) = W 0 (.inr 0)
  ring

-- Even with no inputs, the recurrent column has a nonzero scaled update at a nonzero weight.
example (W : Weights 1 0) (t : ℝ) :
    Tendsto (fun β => β⁻¹ * localUpdate (networkAt neuron β W) (response β W t) t 0 (.inr 0))
      (𝓝[>] 0) (𝓝 (-W 0 (.inr 0))) := by
  rw [← free_cost_derivative W t]
  let r := fun β (V : Weights 1 0) (i : Fin 1) (φ : ℝ → ℝ) =>
    (∫ s, neuron.transfer (response β V s i) * φ s) -
      neuron.tau * ∫ s, neuron.transfer (response β V s i) * deriv φ s
  let e := fun β V i (φ : ℝ → ℝ) =>
    (∫ s, mismatch (networkAt neuron β V) s (response β V s) i * φ s) -
      neuron.tau * ∫ s, mismatch (networkAt neuron β V) s (response β V s) i * deriv φ s
  have h := real_time_dendritic_error_propagation neuron univ response (fun _ _ _ => 0)
    Fin.elim0 r e (by norm_num [neuron]) isOpen_univ univ_nonempty contDiff_const
    (fun j => Fin.elim0 j) (fun _ => continuous_const.locallyIntegrable)
    (fun _ _ _ _ _ => ⟨continuous_const.locallyIntegrable, continuous_const.locallyIntegrable⟩)
    (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
    (by intros; unfold response; fun_prop)
    (by intro β hβ V _ i s; simpa only [gradient_zero β hβ, neg_zero, zero_div] using
          hasDerivAt_const s (0 : ℝ))
    (by intro V _ s i; fin_cases i; simp [mismatch, filteredDrive, networkAt, neuron, response,
          Matrix.mulVec, dotProduct])
    (by intros; unfold response; fun_prop (disch := norm_num))
    (by intro V _ s; apply tendsto_pi_nhds.mpr; intro i; unfold response
        exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id))
    (fun _ _ _ => differentiableAt_const _) (fun _ _ _ _ _ => rfl)
  exact (h.2.2.2 (fun β hβ V _ i => by simp [gradient_zero β hβ])).2.2.2.2.2 W (mem_univ W) t 0
    (.inr 0)

-- A unit atom contributes at its timestamp, not only strictly afterwards.
example {r : ℝ → ℝ} (h : IsFilteredInput 1 (Measure.dirac 0, 0) r) : r 0 = 1 := by
  simpa [setIntegral_dirac] using h.2.2 0

example : localUpdate (networkAt neuron 1 (fun _ _ => 2))
    (response 1 (fun _ _ => 2) 0) 0 0 (.inr 0) = -1 := by
  norm_num [localUpdate, mismatch, filteredDrive, presynapticRate, neuron, networkAt, response,
    Matrix.mulVec, dotProduct]

end DomainsTest.Biology.Neuroscience.RealTimeDendriticErrorPropagation
