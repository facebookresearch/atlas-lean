/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.RobinEnvelope

/-! # Removing double zeros at the two imaginary units -/

namespace MetaMathlibExt.Robin

private noncomputable def sample (z : ℂ) := (z ^ 2 + 1) ^ 2

example : ∃ q L : ℂ → ℂ, L 0 = 0 ∧ deriv L 0 = 0 ∧
    (∀ z : ℂ, ‖z‖ ≤ 2 → q z ≠ 0 ∧ sample z = q z * pairFactor 2 1 z ^ 2) ∧
    ∀ z : ℂ, ‖z‖ < 2 / 4 → ‖deriv L z‖ ≤ 32 * 25 * ‖z‖ / 2 ^ 2 := by
  have hd : Differentiable ℂ sample := by unfold sample; fun_prop
  have he : ∀ z, sample (-z) = sample z := by simp [sample]
  have h0 : sample 0 ≠ 0 := by simp [sample]
  have hs : ∀ t ∈ ({1} : Finset ℝ), 0 < t ∧ t < 2 := by simp
  have hZ : ∀ z : ℂ, ‖z‖ ≤ 2 → sample z = 0 → ∃ t ∈ ({1} : Finset ℝ),
      z ^ 2 + (t : ℂ) ^ 2 = 0 := by
    intro z _ hz
    exact ⟨1, by simp, by simpa [sample] using hz⟩
  have hb (z : ℂ) (hz : ‖z‖ = 2) : ‖sample z‖ ≤ Real.exp 25 * ‖sample 0‖ := by
    have h : ‖z ^ 2 + 1‖ ≤ 5 :=
      (norm_add_le _ _).trans (by rw [norm_pow, hz, norm_one]; norm_num)
    simp only [sample, norm_pow, zero_pow (by decide : 2 ≠ 0), zero_add, norm_one, one_pow, mul_one]
    nlinarith [Real.add_one_le_exp 25, norm_nonneg (z ^ 2 + 1)]
  obtain ⟨q, L, _, hq, _, hL, hL', _, hflat⟩ :=
    exists_disk_envelope hd he h0 (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 25)
      hs hZ hb
  have ho : analyticOrderNatAt sample Complex.I = 2 := by
    let p := fun z : ℂ => z ^ 2 + 1
    have ha : AnalyticAt ℂ p Complex.I := by unfold p; fun_prop
    have h' : deriv p Complex.I ≠ 0 := by
      have hp : HasDerivAt p (2 * Complex.I) Complex.I := by
        simpa [p] using ((hasDerivAt_id' Complex.I).pow 2).add_const 1
      rw [hp.deriv]
      exact mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hone := ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [p]) h'
    change (analyticOrderAt (p ^ 2) Complex.I).toNat = 2
    rw [analyticOrderAt_pow ha, hone]
    norm_num
  exact ⟨q, L, hL, hL', fun z hz => by simpa [diskProduct, ho] using hq z hz, hflat⟩

end MetaMathlibExt.Robin
