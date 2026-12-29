/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Analysis.ODE.ExponentialGrowth

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FieldSimp

/-!
# Scaling and threshold passage in a GnRH neuron network

The network equations admit a change of scale of the synchronization variable that
preserves all electrical and calcium trajectories. On an interval with the reset gate
off, the first threshold time from the reset level is exact. It is not asserted to be
the period of the full network.

The model and time formula follow the ATLAS roadmap, *Synchronization period in a GnRH
neuron network model*, Model and items 1–2. The results below are derived here.
-/

@[expose] public noncomputable section

namespace Biology.Neuroscience.GnRH

open Set MathlibExt.Analysis.ODE.ExponentialGrowth

/-- Parameters held fixed under a change of synchronization scale for `N > 0` neurons.
The real constants are the time multiplier `τ`, slow factor `ε`, growth and reset rates
`δ, γ`, electrical coefficients `a₁, a₂`, basal and reset-trigger calcium levels `caBas, caDesyn`,
and positive calcium relaxation time `τCa`. Each neuron has a speed `k` and input weight `η`.
The real functions `fall`, `rise` and `reset` give calcium feedback, calcium influx and the
reset gate. They are unrestricted, allowing both a sigmoid and a sharp switch for `reset`. -/
structure Parameters (N : ℕ) where
  size_pos : 0 < N
  τ : ℝ
  ε : ℝ
  δ : ℝ
  γ : ℝ
  a₁ : ℝ
  a₂ : ℝ
  caBas : ℝ
  caDesyn : ℝ
  τCa : ℝ
  τCa_pos : 0 < τCa
  k : Fin N → ℝ
  η : Fin N → ℝ
  fall : ℝ → ℝ
  rise : ℝ → ℝ
  reset : ℝ → ℝ

variable {N : ℕ}

/-- On a set `s` of real times, the GnRH equations for a nonempty network of `N` neurons.
Write `x, y` for the electrical traces, `ca` for calcium and `σ` for the shared signal.
At each time in `s`, derivatives within `s` satisfy, for every neuron `j`,

$$x_j'=τ(-y_j+4x_j-x_j^3-\mathrm{fall}(ca_j)),\qquad
 y_j'=τε k_j(x_j+a_1 y_j+a_2-η_j/(1+e^{-ρ_{syn}(σ-σ_{on})})).$$

$$ca_j'=τε(\mathrm{rise}(x_j)-(ca_j-ca_{bas})/τ_{Ca}),\qquad
 σ'=τ(δεσ-γ(σ-σ_0)\,\mathrm{reset}((\sum_i ca_i)/N-ca_{desyn})).$$

The reset level `σ₀`, onset threshold `σOn` and input steepness `ρSyn` are real. No initial
condition or smallness assumption is imposed. On the empty time set the condition is vacuous.

Source: ATLAS roadmap, *Synchronization period in a GnRH neuron network model*, Model. -/
def IsSolutionOn (p : Parameters N) (σ₀ σOn ρSyn : ℝ) (s : Set ℝ)
    (x y ca : Fin N → ℝ → ℝ) (σ : ℝ → ℝ) : Prop :=
  ∀ t ∈ s,
    (∀ j, HasDerivWithinAt (x j)
        (p.τ * (-y j t + 4 * x j t - x j t ^ 3 - p.fall (ca j t))) s t ∧
      HasDerivWithinAt (y j) (p.τ * p.ε * p.k j * (x j t + p.a₁ * y j t + p.a₂ -
        p.η j * Real.sigmoid (ρSyn * (σ t - σOn)))) s t ∧
      HasDerivWithinAt (ca j) (p.τ * p.ε * (p.rise (x j t) -
        (ca j t - p.caBas) / p.τCa)) s t) ∧
    HasDerivWithinAt σ (p.τ * (p.δ * p.ε * σ t - p.γ * (σ t - σ₀) *
      p.reset ((∑ i, ca i t) / N - p.caDesyn))) s t

variable {p : Parameters N} {σ₀ σOn ρSyn : ℝ} {s : Set ℝ}
  {x y ca : Fin N → ℝ → ℝ} {σ : ℝ → ℝ}

private theorem scaleSolution (h : IsSolutionOn p σ₀ σOn ρSyn s x y ca σ)
    {α : ℝ} (hα : 0 < α) :
    IsSolutionOn p (α * σ₀) (α * σOn) (ρSyn / α) s x y ca (fun t => α * σ t) := by
  intro t ht
  obtain ⟨hneurons, hσ⟩ := h t ht
  constructor
  · have harg : ρSyn / α * (α * σ t - α * σOn) = ρSyn * (σ t - σOn) := by
      rw [← mul_sub, ← mul_assoc, div_mul_cancel₀ _ hα.ne']
    rw [harg]
    exact hneurons
  · exact (hσ.const_mul α).congr_deriv (by ring)

/-- For any positive real `α`, a trajectory solves the GnRH network equations on a time
set if and only if multiplying the shared signal, its reset level and its onset threshold
by `α` and dividing the input steepness by `α` gives a solution on the same set, with the
same electrical and calcium traces for every neuron. All other parameters stay fixed. -/
theorem scale_iff {α : ℝ} (hα : 0 < α) :
    IsSolutionOn p σ₀ σOn ρSyn s x y ca σ ↔
      IsSolutionOn p (α * σ₀) (α * σOn) (ρSyn / α) s x y ca (fun t => α * σ t) := by
  refine ⟨fun h => scaleSolution h hα, fun h => ?_⟩
  simpa only [inv_mul_cancel_left₀ hα.ne', div_inv_eq_mul, div_mul_cancel₀ _ hα.ne'] using
    scaleSolution h (inv_pos.mpr hα)

/-- The predicted time from reset level `σ₀` to threshold `σOn` with the reset gate off:
`log (σOn / σ₀) / (τ ε δ)`, for real time multiplier `τ`, slow factor `ε` and growth
parameter `δ`. Division by zero and the logarithm of zero give zero; the real logarithm
uses the absolute value on negative inputs.

Source: ATLAS roadmap, *Synchronization period in a GnRH neuron network model*, item 2. -/
def offTime (τ ε δ σ₀ σOn : ℝ) : ℝ := Real.log (σOn / σ₀) / (τ * ε * δ)

/-- Suppose the network starts at `σ₀` with `0 < σ₀ < σOn` and `τ ε δ > 0`. On a closed
interval from zero to the predicted off time, assume the network solves the equations and
the gate evaluated at mean calcium minus `caDesyn` is zero before the right endpoint. Then
the off time is positive, the shared signal equals `σOn` there, and it is strictly below
`σOn` at every earlier nonnegative time. -/
theorem IsSolutionOn.firstHit (h₀ : 0 < σ₀) (hon : σ₀ < σOn) (hr : 0 < p.τ * p.ε * p.δ)
    (h : IsSolutionOn p σ₀ σOn ρSyn (Icc 0 (offTime p.τ p.ε p.δ σ₀ σOn)) x y ca σ)
    (hinit : σ 0 = σ₀) (hoff : ∀ t ∈ Ico 0 (offTime p.τ p.ε p.δ σ₀ σOn),
      p.reset ((∑ i, ca i t) / N - p.caDesyn) = 0) :
    let T := offTime p.τ p.ε p.δ σ₀ σOn
    0 < T ∧ σ T = σOn ∧ ∀ t ∈ Ico 0 T, σ t < σOn := by
  let r := p.τ * p.ε * p.δ
  let T := offTime p.τ p.ε p.δ σ₀ σOn
  have hT : 0 < T := div_pos (Real.log_pos ((one_lt_div h₀).mpr hon)) hr
  have hlip : LipschitzWith ‖r‖₊ (fun z : ℝ => r * z) := lipschitzWith_smul r
  have heq : EqOn σ (expGrowthPath σ₀ r) (Icc 0 T) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ z => r * z) (s := fun _ => univ)
      (fun _ _ => hlip.lipschitzOnWith) (fun t ht => (h t ht).2.continuousWithinAt)
      ?_ (fun _ _ => mem_univ _)
      (fun t _ => (expGrowthPath_hasDerivAt σ₀ r t).continuousAt.continuousWithinAt)
      (fun t _ => (expGrowthPath_hasDerivAt σ₀ r t).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (hinit.trans (expGrowthPath_zero σ₀ r).symm)
    intro t ht
    apply ((h t (Ico_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)).congr_deriv
    rw [hoff t ht]
    dsimp [r]
    ring
  have hend : expGrowthPath σ₀ r T = σOn := by
    rw [expGrowthPath, show r * T = Real.log (σOn / σ₀) from mul_div_cancel₀ _ hr.ne',
      Real.exp_log (div_pos (h₀.trans hon) h₀), mul_div_cancel₀ _ h₀.ne']
  refine ⟨hT, (heq (right_mem_Icc.mpr hT.le)).trans hend, fun t ht => ?_⟩
  rw [heq (Ico_subset_Icc_self ht), ← hend]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht.2 hr)) h₀

/-- For `0 < σ₀ < σOn` and positive `τ`, `ε` and target time `T`, the choice
`δ = log (σOn / σ₀) / (τ ε T)` is positive and gives predicted off time exactly `T`. -/
theorem tuneOffTime {τ ε T : ℝ} (h₀ : 0 < σ₀) (hon : σ₀ < σOn)
    (hτ : 0 < τ) (hε : 0 < ε) (hT : 0 < T) :
    let δ := Real.log (σOn / σ₀) / (τ * ε * T)
    0 < δ ∧ offTime τ ε δ σ₀ σOn = T := by
  have hlog := Real.log_pos ((one_lt_div h₀).mpr hon)
  refine ⟨div_pos hlog (mul_pos (mul_pos hτ hε) hT), ?_⟩
  unfold offTime
  field_simp

end Biology.Neuroscience.GnRH
