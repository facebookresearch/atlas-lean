/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess

/-!
# Expected number of points of a thinning

`PoissonProcess.thinning N B t` keeps the `i`-th point of the counting process `N` in `[0, t]`
when the mark `B i` is `true`. If every mark is `true` with probability `p` and is independent of
`N t`, the thinning keeps on average the fraction `p` of the points of `N` in `[0, t]`
(`PoissonProcess.lintegral_thinning`).

## Main results

* `ProbabilityTheory.PoissonProcess.lintegral_thinning`: `E[thinning N B t] = p E[N t]`, with the
  expectations as lower Lebesgue integrals in `ℝ≥0∞`.

## Implementation notes

The thinning is the series over `i` of the indicators of `{i < N t, B i}`, and `N t` the series of
the indicators of `{i < N t}`; the independence of `N t` and `B i` splits the probability of each
event of the first series.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Expected number of points of a thinning.** Let `N` be a counting process and `B` marks, with
`N t` and every `B i` almost everywhere measurable, such that `P {B i = true} = p` and `B i` is
independent of `N t` for every `i`. Then the lower integral of the thinning
`PoissonProcess.thinning N B t`, which keeps the `i`-th point of `N` in `[0, t]` iff `B i`, is `p`
times that of `N t`: for a probability measure `P`, `E[thinning N B t] = p E[N t]`. -/
theorem PoissonProcess.lintegral_thinning {N : ℝ≥0 → Ω → ℕ} {B : ℕ → Ω → Bool} {p : ℝ≥0∞}
    {t : ℝ≥0} (hN : AEMeasurable (N t) P) (hB : ∀ i, AEMeasurable (B i) P)
    (hp : ∀ i, P {ω | B i ω = true} = p) (hind : ∀ i, IndepFun (N t) (B i) P) :
    ∫⁻ ω, (PoissonProcess.thinning N B t ω : ℝ≥0∞) ∂P = p * ∫⁻ ω, (N t ω : ℝ≥0∞) ∂P := by
  -- A natural number, and the number of marked indices below it, as series of indicators.
  have hnat (n : ℕ) : (n : ℝ≥0∞) = ∑' i, if i < n then 1 else 0 := by
    rw [tsum_eq_sum (s := Finset.range n) fun i hi ↦ by simpa using hi]
    simp [Finset.sum_boole, Finset.filter_true_of_mem fun i hi ↦ Finset.mem_range.1 hi]
  have hthin (ω : Ω) : (PoissonProcess.thinning N B t ω : ℝ≥0∞) =
      ∑' i, if i < N t ω ∧ B i ω = true then 1 else 0 := by
    rw [tsum_eq_sum (s := Finset.range (N t ω)) fun i hi ↦ by simp_all]
    simp only [PoissonProcess.thinning, Finset.sum_boole, Nat.cast_inj]
    congr 1
    exact Finset.filter_congr fun i hi ↦ by simp [Finset.mem_range.1 hi]
  have hnull₁ (i : ℕ) : NullMeasurableSet {ω | i < N t ω} P :=
    nullMeasurableSet_lt aemeasurable_const hN
  have hnull₂ (i : ℕ) : NullMeasurableSet {ω | i < N t ω ∧ B i ω = true} P :=
    (hnull₁ i).inter ((hB i).nullMeasurable (measurableSet_singleton true))
  have hset₁ (i : ℕ) : (fun ω ↦ if i < N t ω then (1 : ℝ≥0∞) else 0) =
      {ω | i < N t ω}.indicator 1 := by
    ext ω
    simp [indicator]
  have hset₂ (i : ℕ) : (fun ω ↦ if i < N t ω ∧ B i ω = true then (1 : ℝ≥0∞) else 0) =
      {ω | i < N t ω ∧ B i ω = true}.indicator 1 := by
    ext ω
    simp [indicator]
  simp_rw [hthin, hnat (N t _)]
  rw [lintegral_tsum fun i ↦ by rw [hset₂]; exact aemeasurable_one.indicator₀ (hnull₂ i),
    lintegral_tsum fun i ↦ by rw [hset₁]; exact aemeasurable_one.indicator₀ (hnull₁ i),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [show (fun ω ↦ if i < N t ω ∧ B i ω = true then (1 : ℝ≥0∞) else 0) =
      {ω | i < N t ω ∧ B i ω = true}.indicator 1 from hset₂ i, hset₁,
    lintegral_indicator_one₀ (hnull₂ i), lintegral_indicator_one₀ (hnull₁ i)]
  have := (hind i).measure_inter_preimage_eq_mul (Ioi i) {true} measurableSet_Ioi
    (measurableSet_singleton true)
  simp only [preimage, mem_Ioi, mem_singleton_iff] at this
  rw [show {ω | i < N t ω ∧ B i ω = true} = {ω | i < N t ω} ∩ {ω | B i ω = true} from rfl,
    this, hp, mul_comm]

end ProbabilityTheory
