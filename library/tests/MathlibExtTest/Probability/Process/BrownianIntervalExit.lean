/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianIntervalExit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Brownian interval exit: translation, competing levels, and a tail estimate -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.BrownianIntervalExit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

-- From 3 in (-3,5), the upper endpoint is only two units away, versus six for the lower.
example (hB : IsBrownianReal B P) :
    let X (t : ℝ≥0) (ω : Ω) := 3 + B t ω
    let A := hittingAfter X {(-3 : ℝ)} 0
    let U := hittingAfter X {(5 : ℝ)} 0
    P.real {ω | U ω < A ω} = 3 / 4 ∧ P.real {ω | A ω < U ω} = 1 / 4 := by
  intro X A U
  have h := hB.interval_first_passage (by norm_num : (-3 : ℝ) < 3) (by norm_num : (3 : ℝ) < 5)
  constructor
  · convert h.2.2 using 1; norm_num
  · convert h.2.1 using 1; norm_num

-- Apply Markov's inequality to the actual exit time, including its possible infinite branch.
example (hB : IsBrownianReal B P) :
    let X (t : ℝ≥0) (ω : Ω) := 3 + B t ω
    let τ := hittingAfter X (Ioo (-3 : ℝ) 5)ᶜ 0
    (∫ ω, ((τ ω).untopA : ℝ) ∂P) = 12 ∧
      P.real {ω | (↑(48 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω} ≤ 1 / 4 := by
  intro X τ
  have h := hB.interval_exit (by norm_num : (-3 : ℝ) < 3) (by norm_num : (3 : ℝ) < 5)
  have hi : Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P := h.2.1
  have ht : (∫ ω, ((τ ω).untopA : ℝ) ∂P) = 12 := by convert h.2.2.1 using 1; norm_num
  refine ⟨ht, ?_⟩
  have he : {ω | (↑(48 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω} =ᵐ[P]
      {ω | (48 : ℝ) ≤ ((τ ω).untopA : ℝ)} := by
    filter_upwards [h.1] with ω hω
    have hfin : τ ω ≠ ⊤ := hω.1
    obtain ⟨t, he⟩ := WithTop.ne_top_iff_exists.1 hfin
    change _ ≤ τ ω ↔ _ ≤ ((τ ω).untopA : ℝ)
    rw [← he, WithTop.coe_le_coe]; change (48 : ℝ≥0) ≤ t ↔ (48 : ℝ) ≤ t
    exact_mod_cast Iff.rfl
  rw [measureReal_congr he]
  have hb := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun ω ↦ NNReal.coe_nonneg (τ ω).untopA)) hi 48
  rw [ht] at hb; linarith

-- At the midpoint the expected exit time scales with the square of the radius.
example (hB : IsBrownianReal B P) {r : ℝ} (hr : 0 < r) :
    (∫ ω, ((hittingAfter B (Ioo (-r) r)ᶜ 0 ω).untopA : ℝ) ∂P) = r ^ 2 := by
  have h := (hB.interval_exit (a := -r) (x := 0) (b := r) (by linarith) hr).2.2.1
  simpa [pow_two] using h

end MathlibExtTest.Probability.BrownianIntervalExit
