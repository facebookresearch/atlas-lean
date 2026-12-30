/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.BrownianMotionExistence
import MathlibExt.Probability.CoalescingBrownianSpectrumTotalLengthWeakLaw
import MathlibExt.Probability.OrnsteinUhlenbeck

/-!
# Checks for the weak law of the coalescing Brownian spectrum

The theorem is applied to actual drivers on product spaces, on the line and on the circle, and
three consequences are derived: the probability that the total length is zero or infinite tends to
zero, distinct geometries and size classes agree after scaling, and `n` times the conditional mean
mutation count at rate two tends to two in probability.
-/

-- The fixtures and their proofs are local to this test module.
set_option linter.privateModule false

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.CoalescingBrownian
open scoped ENNReal NNReal Topology

namespace MathlibExtTest.Probability.CoalescingBrownianSpectrumTotalLengthWeakLaw

-- Independent Brownian drivers exist for every row, so the hypotheses can be met.
private theorem exists_rows : ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P),
    Nonempty (∀ n : ℕ, Drivers n (Measure.pi fun _ : Fin n => P)) := by
  obtain ⟨P, hP⟩ := exists_isPreBrownianReal_eval
  have : IsProbabilityMeasure P := hP.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B, hm, -, -, hB⟩ := hP.exists_isBrownianReal_modification fun t => measurable_pi_apply t
  exact ⟨P, this, ⟨fun n => Drivers.ofProduct hB hm n⟩⟩

-- One family of drivers serves singletons on the line and pairs on the circle.
example : ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
    (D : ∀ n : ℕ, Drivers n (Measure.pi fun _ : Fin n => P)),
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => P)
      {ω | 1 / 10 ≤ |(n : ℝ) * ((D n).totalLength .line 1 ω).toReal - 1|}) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => P)
      {ω | 1 / 10 ≤ |(n : ℝ) * ((D n).totalLength .circle 2 ω).toReal - 1|}) atTop (𝓝 0) := by
  obtain ⟨P, hP, ⟨D⟩⟩ := exists_rows
  exact ⟨P, hP, D, totalLength_weakLaw _ D .line one_pos _ (by norm_num),
    totalLength_weakLaw _ D .circle two_pos _ (by norm_num)⟩

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : (n : ℕ) → Measure (Ω n))
  [∀ n, IsProbabilityMeasure (P n)] (D : ∀ n, Drivers n (P n))

-- A size class is present for a positive finite time, with probability tending to one.
example (g : Geometry) {m : ℕ} (hm : 0 < m) : Tendsto (fun n =>
    P n {ω | (D n).totalLength g m ω = 0 ∨ (D n).totalLength g m ω = ⊤}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (totalLength_weakLaw P D g hm 1 one_pos) (fun _ => zero_le) fun n => measure_mono ?_
  intro ω hω
  have h : ((D n).totalLength g m ω).toReal = 0 := (ENNReal.toReal_eq_zero_iff _).mpr hω
  simp [h]

-- Singletons on the line and triples on the circle have the same length up to `o(1 / n)`.
example {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n => P n {ω | ε ≤
    |(n : ℝ) * ((D n).totalLength .line 1 ω).toReal -
      n * ((D n).totalLength .circle 3 ω).toReal|}) atTop (𝓝 0) := by
  have h := (totalLength_weakLaw P D .line one_pos (ε / 2) (half_pos hε)).add
    (totalLength_weakLaw P D .circle three_pos (ε / 2) (half_pos hε))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hne
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hne hω
  have := abs_sub_le ((n : ℝ) * ((D n).totalLength .line 1 ω).toReal) 1
    (n * ((D n).totalLength .circle 3 ω).toReal)
  rw [abs_sub_comm 1] at this
  linarith [hne.1, hne.2]

-- Mutations at rate two: `n` times the conditional mean count of doubletons tends to two.
example (g : Geometry) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n => P n {ω | ε ≤ |(n : ℝ) *
    (∫ k : ℕ, (k : ℝ) ∂poissonMeasure (2 * ((D n).totalLength g 2 ω).toNNReal)) - 2|})
      atTop (𝓝 0) := by
  simpa using scaled_mark_mean_of_weakLaw P D g 2 2 (totalLength_weakLaw P D g two_pos) ε hε

end MathlibExtTest.Probability.CoalescingBrownianSpectrumTotalLengthWeakLaw
