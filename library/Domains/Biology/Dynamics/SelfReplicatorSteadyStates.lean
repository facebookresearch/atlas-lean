/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.SelfReplicator
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Steady states of the self-replicator model at constant allocation -/

public section

namespace WantedExt.Biology.SelfReplicatorWanted

open MeasureTheory Set

/-- For nutrient quality `E_M > 0`, half-saturation constant `K > 0` and constant allocation
`0 < α < 1`, both right-hand sides and the growth rate vanish at `(0, 1)`, which is outside
`(0, ∞) × (0, 1)`. With `b = (1 - α) * E_M - α`, the precursor level
`p = (b + √(b² + 4 * α * (1 - α) * E_M * K)) / (2 * α)` is positive. The constant trajectory
`(p, α)` from that initial state solves the self-replicator model at allocation `α` with
constant positive growth rate `p / (K + p) * α`.

Source: N. Giordano, F. Mairet, J.-L. Gouzé, J. Geiselmann and H. de Jong,
"Dynamical allocation of cellular resources as an optimal control problem: novel insights into
microbial growth strategies", PLOS Computational Biology 12 (2016), e1004802,
https://doi.org/10.1371/journal.pcbi.1004802, Methods, "Steady-state analysis of model",
boundary steady state and Eq. (21) (not read; unverified). -/
theorem selfReplicatorSteadyStates (E_M K α : ℝ) (hE_M : 0 < E_M) (hK : 0 < K)
    (hα : α ∈ Ioo 0 1) :
    ((0, 1) : ℝ × ℝ) ∉ Ioi 0 ×ˢ Ioo 0 1 ∧
      (1 - 1) * E_M - (1 + 0) * (0 / (K + 0)) * 1 = 0 ∧
      (0 / (K + 0)) * 1 * (α - 1) = 0 ∧
      (0 / (K + 0)) * 1 = 0 ∧
      let b := (1 - α) * E_M - α
      let p := (b + Real.sqrt (b ^ 2 + 4 * α * (1 - α) * E_M * K)) / (2 * α)
      let μ := p / (K + p) * α
      ∃ hp : 0 < p,
        (selfReplicatorModel E_M K hE_M hK (fun _ => α) aemeasurable_const
          (fun _ _ => ⟨hα.1.le, hα.2.le⟩) p α hp hα).1 (fun _ => p) (fun _ => α) (fun _ => μ) ∧
          0 < μ := by
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  intro b p μ
  let d := b ^ 2 + 4 * α * (1 - α) * E_M * K
  have hα₀ := hα.1
  have hα₁ : 0 < 1 - α := sub_pos.mpr hα.2
  have hExtra : 0 < 4 * α * (1 - α) * E_M * K := by positivity
  have hd : 0 ≤ d := add_nonneg (sq_nonneg b) hExtra.le
  have hs : -b < Real.sqrt d :=
    Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; exact lt_add_of_pos_right _ hExtra)
  have hp : 0 < p := div_pos (by linarith only [hs]) (by positivity)
  have hDisc : discrim α (-b) (-((1 - α) * E_M * K)) = Real.sqrt d * Real.sqrt d := by
    rw [Real.mul_self_sqrt hd]
    dsimp [discrim, d]
    ring
  have hQuad := (quadratic_eq_zero_iff hα₀.ne' hDisc p).2 (Or.inl (by simp [p, d]))
  have hDp : (1 - α) * E_M - (1 + p) * (p / (K + p)) * α = 0 := by
    field_simp [ne_of_gt (add_pos hK hp)]
    dsimp [b] at hQuad
    linear_combination -hQuad
  refine ⟨hp, ?_, mul_pos (div_pos hp (add_pos hK hp)) hα₀⟩
  let model := selfReplicatorModel E_M K hE_M hK (fun _ => α) aemeasurable_const
    (fun _ _ => ⟨hα.1.le, hα.2.le⟩) p α hp hα
  apply (model.2 _ _ _).2
  refine ⟨fun _ _ => ⟨hp, hα⟩, fun _ _ => ?_, rfl, rfl, ?_, fun _ _ => rfl⟩
  · simp [AbsolutelyContinuousOnInterval, tendsto_const_nhds]
  · exact Filter.Eventually.of_forall fun _ => by
      simpa only [hDp, sub_self, mul_zero] using
        And.intro (hasDerivWithinAt_const _ _ p) (hasDerivWithinAt_const _ _ α)

end WantedExt.Biology.SelfReplicatorWanted
