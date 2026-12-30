/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Maximal inequalities for visits to a small set

For maps `T`, `T'` preserving a finite measure `P` and a measurable set `B` of small measure, most
points `x` visit `B` rarely along every initial segment of their `T`-orbit
(`mul_measure_exists_lt_visits_le`), and along every rectangle `T^i (T'^j x)`, `i < n`, `j < m`
(`mul_measure_exists_lt_double_visits_le`). The number of visits is the `birkhoffSum` of the
indicator of `B`.
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.DoubleAverages

open MeasureTheory Set
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- Let `T` preserve the finite measure `P`, let `B` be measurable and `c > 0`. The points whose
proportion of visits to `B` among their first `n` iterates exceeds `c` for some `n` have measure at
most `P B / c`. -/
theorem mul_measure_exists_lt_visits_le (P : Measure α) [IsFiniteMeasure P] {T : α → α}
    (hT : MeasurePreserving T P P) {B : Set α} (hB : MeasurableSet B) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal c * P {x | ∃ n : ℕ, c * n < birkhoffSum T (B.indicator fun _ ↦ (1 : ℝ)) n x} ≤
      P B := by
  set g : α → ℝ := B.indicator fun _ ↦ (1 : ℝ) with hg
  have hgn : (fun x ↦ ‖g x‖) = g := by
    funext x
    exact Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hgi : Integrable g P := (integrable_const (1 : ℝ)).indicator hB
  have h := mul_measureReal_lt_birkhoffAverageSup_le_norm P hT hgi c
  have hset : {x | ∃ n : ℕ, c * n < birkhoffSum T (B.indicator fun _ ↦ (1 : ℝ)) n x} ⊆
      {x | ((c : ℝ) : EReal) < birkhoffAverageSup T (‖g ·‖) x} := by
    rintro x ⟨n, hn⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    simp only [hgn, birkhoffAverageSup, lt_iSup_iff, EReal.coe_lt_coe_iff, Set.mem_ofPred_eq]
    refine ⟨n, ?_⟩
    rw [birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul, lt_div_iff₀ hn']
    exact hn
  have hint : ∫ x, ‖g x‖ ∂P = P.real B := by
    rw [hgn, hg, integral_indicator_const _ hB, smul_eq_mul, mul_one]
  rw [hint] at h
  calc ENNReal.ofReal c * P {x | ∃ n : ℕ, c * n < birkhoffSum T (B.indicator fun _ ↦ (1 : ℝ)) n x}
      ≤ ENNReal.ofReal c * P {x | ((c : ℝ) : EReal) < birkhoffAverageSup T (‖g ·‖) x} := by
        gcongr
    _ = ENNReal.ofReal (c * P.real {x | ((c : ℝ) : EReal) < birkhoffAverageSup T (‖g ·‖) x}) := by
        rw [ENNReal.ofReal_mul hc.le, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (P.real B) := ENNReal.ofReal_le_ofReal h
    _ = P B := ofReal_measureReal

/-- For measurable `T` and `B`, the set where the visit count exceeds `c * n` for some `n` is
measurable. -/
private theorem measurableSet_exists_lt_visits {T : α → α} (hT : Measurable T) {B : Set α}
    (hB : MeasurableSet B) (c : ℝ) :
    MeasurableSet {x | ∃ n : ℕ, c * n < birkhoffSum T (B.indicator fun _ ↦ (1 : ℝ)) n x} := by
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun n ↦ measurableSet_lt measurable_const ?_
  exact Finset.measurable_sum _ fun i _ ↦
    (measurable_const.indicator hB).comp (hT.iterate i)

/-- Let `T` and `T'` preserve the finite measure `P`, let `B` be measurable and `c > 0`. The points
whose proportion of visits to `B` along some rectangle `T^i (T'^j x)`, `i < n`, `j < m`, exceeds
`2 c` have measure at most `P B / c ^ 2`. -/
theorem mul_measure_exists_lt_double_visits_le (P : Measure α) [IsFiniteMeasure P] {T T' : α → α}
    (hT : MeasurePreserving T P P) (hT' : MeasurePreserving T' P P) {B : Set α}
    (hB : MeasurableSet B) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal c * (ENNReal.ofReal c * P {x | ∃ n m : ℕ,
      2 * c * (n * m) < ∑ j ∈ Finset.range m,
        birkhoffSum T (B.indicator fun _ ↦ (1 : ℝ)) n (T'^[j] x)}) ≤ P B := by
  set B' : Set α := {x | ∃ n : ℕ, c * n < birkhoffSum T (B.indicator fun _ ↦ (1 : ℝ)) n x} with hB'
  have hB'm : MeasurableSet B' := measurableSet_exists_lt_visits hT.measurable hB c
  refine le_trans ?_ (mul_measure_exists_lt_visits_le P hT hB hc)
  refine mul_le_mul_right (le_trans ?_ (mul_measure_exists_lt_visits_le P hT' hB'm hc)) _
  refine mul_le_mul_right (measure_mono ?_) _
  rintro x ⟨n, m, hx⟩
  refine ⟨m, ?_⟩
  -- on each row the proportion of visits is at most `c`, or the row starts in `B'`
  have hrow : ∀ j ∈ Finset.range m, birkhoffSum T (B.indicator fun _ ↦ (1 : ℝ)) n (T'^[j] x) ≤
      c * n + n * B'.indicator (fun _ ↦ (1 : ℝ)) (T'^[j] x) := by
    intro j _
    by_cases h : T'^[j] x ∈ B'
    · have h1 : birkhoffSum T (B.indicator fun _ ↦ (1 : ℝ)) n (T'^[j] x) ≤ n := by
        calc birkhoffSum T (B.indicator fun _ ↦ (1 : ℝ)) n (T'^[j] x)
            ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
          _ = n := by simp
      rw [Set.indicator_of_mem h, mul_one]
      have : 0 ≤ c * n := by positivity
      linarith
    · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
      by_contra! h'
      exact h ⟨n, h'⟩
  have hsum := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  change _ ≤ (m : ℝ) * (c * n) + n * birkhoffSum T' (B'.indicator fun _ ↦ (1 : ℝ)) m x at hsum
  have h2 : (n : ℝ) * (c * m) < n * birkhoffSum T' (B'.indicator fun _ ↦ (1 : ℝ)) m x := by
    nlinarith
  exact lt_of_mul_lt_mul_left h2 n.cast_nonneg

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.DoubleAverages
