/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.SelfReplicatorSteadyStates

import Mathlib.Tactic.LinearCombination

/-! # Growth-optimal constant allocation of the self-replicator model -/

public section

open MeasureTheory Set WantedExt.Biology.SelfReplicatorWanted

namespace Biology.SelfReplicator

/-- For `E_M > 0` and `K > 0`, write `s = √(K E_M)` and `D = E_M + 2s + 1`.
For every constant allocation `α ∈ (0, 1)`, a steady state `(p, r) ∈ (0, ∞) × (0, 1)`
of the self-replicator model with positive growth rate `p / (K + p) * r` has growth rate
at most `E_M / D`. The allocation `(E_M + s) / D` belongs to `(0, 1)` and admits a steady
state in the same domain with growth rate `E_M / D`. Steady states are represented by
constant solutions of the model.

Source: [N. Giordano, F. Mairet, J.-L. Gouzé, J. Geiselmann and H. de Jong, *Dynamical
allocation of cellular resources as an optimal control problem: novel insights into microbial
growth strategies*, PLOS Computational Biology 12 (2016), e1004802 (Methods, Steady-state
analysis of model, paragraph before (22) and Eqs. (22)–(23))][giordano2016allocation].
This formalisation makes no claim of independence or priority. -/
theorem growth_optimal_constant_allocation (E_M K : ℝ) (hE : 0 < E_M) (hK : 0 < K) :
    let s := Real.sqrt (K * E_M)
    let D := E_M + 2 * s + 1
    let αOpt := (E_M + s) / D
    let μOpt := E_M / D
    let steady := fun (α p r : ℝ) (hα : α ∈ Ioo 0 1) (hp : 0 < p) (hr : r ∈ Ioo 0 1) =>
      (selfReplicatorModel E_M K hE hK (fun _ => α) aemeasurable_const
        (fun _ _ => ⟨hα.1.le, hα.2.le⟩) p r hp hr).1
        (fun _ => p) (fun _ => r) (fun _ => p / (K + p) * r)
    (∀ (α p r : ℝ) (hα : α ∈ Ioo 0 1) (hp : 0 < p) (hr : r ∈ Ioo 0 1),
      steady α p r hα hp hr → 0 < p / (K + p) * r → p / (K + p) * r ≤ μOpt) ∧
    ∃ (hα : αOpt ∈ Ioo 0 1) (p r : ℝ) (hp : 0 < p) (hr : r ∈ Ioo 0 1),
      steady αOpt p r hα hp hr ∧ p / (K + p) * r = μOpt := by
  intro s D αOpt μOpt steady
  have hs : s ^ 2 = K * E_M := Real.sq_sqrt (mul_pos hK hE).le
  have hs₀ : 0 < s := Real.sqrt_pos.2 (mul_pos hK hE)
  have hD : 0 < D := by unfold D; positivity
  have balance (α p r : ℝ) (hα : α ∈ Ioo 0 1) (hp : 0 < p) (hr : r ∈ Ioo 0 1)
      (h : steady α p r hα hp hr) :
      (1 - r) * E_M = (1 + p) * (p / (K + p) * r) ∧ p / (K + p) * r * (K + p) = p * r := by
    let model := selfReplicatorModel E_M K hE hK (fun _ => α) aemeasurable_const
      (fun _ _ => ⟨hα.1.le, hα.2.le⟩) p r hp hr
    have hODE := ((model.2 _ _ _).1 h).2.2.2.2.1
    have : (ae (volume.restrict (Ici (0 : ℝ)))).NeBot := ae_restrict_neBot.mpr (by simp)
    obtain ⟨t, ht, hdp, _⟩ := ((ae_restrict_mem measurableSet_Ici).and hODE).exists
    have hz := (uniqueDiffOn_Ici 0 t ht).eq_deriv _ hdp (hasDerivWithinAt_const _ _ p)
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc]
      exact sub_eq_zero.mp hz
    · rw [mul_right_comm, div_mul_cancel₀ _ (add_pos hK hp).ne']
  constructor
  · intro α p r hα hp hr h hμ
    obtain ⟨h₁, h₂⟩ := balance α p r hα hp hr h
    have hid : p / (K + p) * r * (D * p + (p - s) ^ 2) = E_M * p := by
      unfold D
      linear_combination -p * h₁ + E_M * h₂ + (p / (K + p) * r) * hs
    apply (le_div_iff₀ hD).2
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc, ← hid]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hμ.le
  · have hα : αOpt ∈ Ioo 0 1 := by
      refine ⟨div_pos (add_pos hE hs₀) hD, (div_lt_one hD).2 ?_⟩
      unfold D
      linarith
    obtain ⟨p, hp, h⟩ : ∃ (p : ℝ) (hp : 0 < p), steady αOpt p αOpt hα hp hα := by
      obtain ⟨hp, h, _⟩ := (selfReplicatorSteadyStates E_M K αOpt hE hK hα).2.2.2.2
      exact ⟨_, hp, h⟩
    refine ⟨hα, p, αOpt, hp, hα, h, (eq_div_iff hD.ne').2 ?_⟩
    obtain ⟨h₁, h₂⟩ := balance αOpt p αOpt hα hp hα h
    have ha : αOpt * D = E_M + s := div_mul_cancel₀ _ hD.ne'
    apply mul_left_cancel₀ (show (1 + p) * s + (K + p) * E_M ≠ 0 by positivity)
    unfold D at ha ⊢
    linear_combination -s * (E_M + 2 * s + 1) * h₁ + E_M * (E_M + 2 * s + 1) * h₂ +
      (p - s) * E_M * ha + E_M * hs

end Biology.SelfReplicator
