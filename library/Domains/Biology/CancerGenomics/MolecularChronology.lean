/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MutationTiming
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chronological time from a two-rate molecular clock

Molecular time is the fraction of the cumulative mutation burden accrued by a given age.
In a lineage with one change from a positive baseline rate to a rate at least as large,
the conversion back to age depends on both the factor and its onset. Ages run from zero
to diagnosis; molecular fractions run from zero to one.

Gerstung et al., *The evolutionary history of 2,658 cancers*, Nature 578 (2020), 122–128,
Methods, “Real-time estimation of WGD and MRCA” (https://doi.org/10.1038/s41586-019-1907-7),
estimate a rate ratio from paired samples. The inverse below is an algebraic consequence
of a specified two-rate clock, not an assertion that this estimate recovers the true factor
or determines the unknown onset.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.MolecularChronology

open MathlibExt.Biology.CancerGenomics.MutationTiming (GainHistory)

/-- A two-rate clock: the mutation rate is `baseline` up to age `onset` and `factor * baseline`
after it, with `0 < baseline`, `1 ≤ factor`, `0 ≤ onset ≤ diagnosis` and `0 < diagnosis`.

Source: M. Gerstung, C. Jolly, I. Leshchiner et al., *The evolutionary history of 2,658 cancers*,
Nature 578 (2020), 122–128 (https://doi.org/10.1038/s41586-019-1907-7), Supplementary Information,
§6.8: a mutation rate increased by a factor from an onset age up to diagnosis. The structure and its
field names are this formalization's. -/
structure TwoRateClock where
  /-- The baseline mutation rate per unit of chronological time. -/
  baseline : ℝ
  /-- The ratio of the later rate to the baseline rate. -/
  factor : ℝ
  /-- The age at which the rate changes. -/
  onset : ℝ
  /-- The age at diagnosis, measured from fertilization. -/
  diagnosis : ℝ
  /-- The baseline rate is strictly positive. -/
  baseline_pos : 0 < baseline
  /-- The later rate is at least the baseline rate. -/
  one_le_factor : 1 ≤ factor
  /-- The rate change is at or after age zero. -/
  onset_nonneg : 0 ≤ onset
  /-- The rate change is at or before diagnosis. -/
  onset_le_diagnosis : onset ≤ diagnosis
  /-- Diagnosis occurs at a strictly positive age. -/
  diagnosis_pos : 0 < diagnosis

namespace TwoRateClock

/-- At age `t`, the cumulative burden is `baseline * t` for `t ≤ onset` and
`baseline * (onset + factor * (t - onset))` after onset.

Source: M. Gerstung, C. Jolly, I. Leshchiner et al., *The evolutionary history of 2,658 cancers*,
Nature 578 (2020), 122–128 (https://doi.org/10.1038/s41586-019-1907-7), Supplementary Information,
§6.8, for the piecewise rate. The closed forms of this burden `M` and of its inverse are derived
here. -/
noncomputable def cumulative (c : TwoRateClock) (t : ℝ) : ℝ :=
  c.baseline * (if t ≤ c.onset then t else c.onset + c.factor * (t - c.onset))

/-- Molecular time is `cumulative t / cumulative diagnosis`.

Source: M. Gerstung, C. Jolly, I. Leshchiner et al., *The evolutionary history of 2,658 cancers*,
Nature 578 (2020), 122–128 (https://doi.org/10.1038/s41586-019-1907-7), main text, “Reconstructing
the life history of tumours”, and Supplementary Information, §6.1, for molecular time. -/
noncomputable def molecularTime (c : TwoRateClock) (t : ℝ) : ℝ :=
  c.cumulative t / c.cumulative c.diagnosis

/-- For any real `T`, set `τ = T * (onset + factor * (diagnosis - onset))`. Then
`chronologicalTime T` is `τ` if `τ ≤ onset` and `onset + (τ - onset) / factor` otherwise.

Source: M. Gerstung, C. Jolly, I. Leshchiner et al., *The evolutionary history of 2,658 cancers*,
Nature 578 (2020), 122–128 (https://doi.org/10.1038/s41586-019-1907-7), Supplementary Information,
§6.8, for the piecewise rate, and main text, “Reconstructing the life history of tumours”, for
molecular time. The closed forms of the burden `M` and of its inverse are derived here. -/
noncomputable def chronologicalTime (c : TwoRateClock) (T : ℝ) : ℝ :=
  let τ := T * (c.onset + c.factor * (c.diagnosis - c.onset))
  if τ ≤ c.onset then τ else c.onset + (τ - c.onset) / c.factor

private abbrev span (c : TwoRateClock) : ℝ := c.onset + c.factor * (c.diagnosis - c.onset)

private theorem factor_pos (c : TwoRateClock) : 0 < c.factor :=
  lt_of_lt_of_le zero_lt_one c.one_le_factor

private theorem diagnosis_le_span (c : TwoRateClock) : c.diagnosis ≤ c.span := by
  have h := mul_nonneg (sub_nonneg.mpr c.one_le_factor) (sub_nonneg.mpr c.onset_le_diagnosis)
  change c.diagnosis ≤ c.onset + c.factor * (c.diagnosis - c.onset)
  nlinarith only [h]

private theorem span_pos (c : TwoRateClock) : 0 < c.span :=
  c.diagnosis_pos.trans_le c.diagnosis_le_span

private theorem molecularTime_eq (c : TwoRateClock) (t : ℝ) :
    c.molecularTime t = (if t ≤ c.onset then t else c.onset + c.factor * (t - c.onset)) /
      c.span := by
  have hD : c.cumulative c.diagnosis = c.baseline * c.span := by
    rcases c.onset_le_diagnosis.eq_or_lt with h | h
    · simp [cumulative, span, h]
    · simp [cumulative, span, not_le.mpr h]
  rw [molecularTime, hD, cumulative, mul_div_mul_left _ _ c.baseline_pos.ne']

/-- For every real age `t`, `chronologicalTime (molecularTime t) = t`: normalizing the
cumulative burden and then applying the two-rate inverse recovers the original age.

Source: derived here. -/
theorem chronologicalTime_molecularTime (c : TwoRateClock) (t : ℝ) :
    c.chronologicalTime (c.molecularTime t) = t := by
  rw [molecularTime_eq]
  unfold chronologicalTime
  change (if (_ / c.span) * c.span ≤ _ then _ else _) = t
  simp only [div_mul_cancel₀ _ c.span_pos.ne']
  by_cases ht : t ≤ c.onset
  · simp [ht]
  · have h := mul_pos c.factor_pos (sub_pos.mpr (lt_of_not_ge ht))
    have hn : ¬ c.onset + c.factor * (t - c.onset) ≤ c.onset := by linarith
    rw [ite_eq_right ht, ite_eq_right hn]
    field_simp [c.factor_pos.ne']
    ring

/-- For every real `T`, `molecularTime (chronologicalTime T) = T`: the cumulative burden at
the recovered age, divided by the burden at diagnosis, has the prescribed molecular time.

Source: derived here. -/
theorem molecularTime_chronologicalTime (c : TwoRateClock) (T : ℝ) :
    c.molecularTime (c.chronologicalTime T) = T := by
  rw [molecularTime_eq, div_eq_iff c.span_pos.ne']
  change (if c.chronologicalTime T ≤ c.onset then _ else _) = T * c.span
  unfold chronologicalTime
  by_cases h : T * c.span ≤ c.onset
  · simp only [ite_eq_left h]
  · have hd := div_pos (sub_pos.mpr (lt_of_not_ge h)) c.factor_pos
    have ht : ¬ c.onset + (T * c.span - c.onset) / c.factor ≤ c.onset := by linarith
    simp only [ite_eq_right h, ite_eq_right ht]
    field_simp [c.factor_pos.ne']
    ring

/-- `molecularTime` is strictly increasing on all real ages.

Source: derived here. -/
theorem strictMono_molecularTime (c : TwoRateClock) : StrictMono c.molecularTime := by
  intro s t hst
  rw [molecularTime_eq, molecularTime_eq]
  apply (div_lt_div_iff_of_pos_right c.span_pos).mpr
  by_cases hs : s ≤ c.onset <;> by_cases ht : t ≤ c.onset
  · simpa [hs, ht] using hst
  · have h := mul_pos c.factor_pos (sub_pos.mpr (lt_of_not_ge ht))
    simp only [ite_eq_left hs, ite_eq_right ht]
    linarith
  · exact (hs (hst.le.trans ht)).elim
  · simpa only [ite_eq_right hs, ite_eq_right ht, add_lt_add_iff_left,
      mul_lt_mul_iff_right₀ c.factor_pos, sub_lt_sub_iff_right] using hst

/-- `molecularTime 0 = 0` and `molecularTime diagnosis = 1`.

Source: derived here. -/
theorem molecularTime_endpoints (c : TwoRateClock) :
    c.molecularTime 0 = 0 ∧ c.molecularTime c.diagnosis = 1 := by
  constructor
  · simp [molecularTime_eq, c.onset_nonneg]
  · rcases c.onset_le_diagnosis.eq_or_lt with h | h
    · simp [molecularTime_eq, span, h, c.diagnosis_pos.ne']
    · simp only [molecularTime_eq, ite_eq_right (not_le.mpr h)]
      exact div_self c.span_pos.ne'

/-- For every real `t`, `molecularTime t ∈ [0, 1]` if and only if `t ∈ [0, diagnosis]`.

Source: derived here. -/
theorem molecularTime_mem_Icc_iff (c : TwoRateClock) (t : ℝ) :
    c.molecularTime t ∈ Set.Icc 0 1 ↔ t ∈ Set.Icc 0 c.diagnosis := by
  calc
    _ ↔ c.molecularTime 0 ≤ c.molecularTime t ∧ c.molecularTime t ≤ c.molecularTime c.diagnosis :=
      by simp [Set.mem_Icc, c.molecularTime_endpoints.1, c.molecularTime_endpoints.2]
    _ ↔ _ := and_congr c.strictMono_molecularTime.le_iff_le c.strictMono_molecularTime.le_iff_le

private theorem age_gap (c : TwoRateClock) (T : ℝ) :
    c.chronologicalTime T - T * c.diagnosis =
      if T * c.span ≤ c.onset then T * (c.factor - 1) * (c.diagnosis - c.onset)
      else (1 - T) * (c.factor - 1) * c.onset / c.factor := by
  by_cases h : T * c.span ≤ c.onset
  · simp only [chronologicalTime, ite_eq_left h, span]
    ring
  · simp only [chronologicalTime, ite_eq_right h, span]
    field_simp [c.factor_pos.ne']
    ring

/-- For a molecular fraction `T ∈ [0, 1]`, the constant-rate age `T * diagnosis` is a lower
bound: `T * diagnosis ≤ chronologicalTime T`.

Source: derived here. -/
theorem linearAge_le_chronologicalTime (c : TwoRateClock) {T : ℝ} (hT : T ∈ Set.Icc 0 1) :
    T * c.diagnosis ≤ c.chronologicalTime T := by
  apply sub_nonneg.mp
  rw [c.age_gap]
  split
  · exact mul_nonneg (mul_nonneg hT.1 (sub_nonneg.mpr c.one_le_factor))
      (sub_nonneg.mpr c.onset_le_diagnosis)
  · exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hT.2)
      (sub_nonneg.mpr c.one_le_factor)) c.onset_nonneg) c.factor_pos.le

/-- If `1 < factor` and `0 < onset < diagnosis`, every molecular fraction `T ∈ (0, 1)`
satisfies the strict inequality `T * diagnosis < chronologicalTime T`.

Source: derived here. -/
theorem linearAge_lt_chronologicalTime (c : TwoRateClock) {T : ℝ} (hT : T ∈ Set.Ioo 0 1)
    (ha : 1 < c.factor) (hs : c.onset ∈ Set.Ioo 0 c.diagnosis) :
    T * c.diagnosis < c.chronologicalTime T := by
  apply sub_pos.mp
  rw [c.age_gap]
  split
  · exact mul_pos (mul_pos hT.1 (sub_pos.mpr ha)) (sub_pos.mpr hs.2)
  · exact div_pos (mul_pos (mul_pos (sub_pos.mpr hT.2) (sub_pos.mpr ha)) hs.1) c.factor_pos

/-- `chronologicalTime T = T * diagnosis` holds for every `T ∈ [0, 1]` if and only if
`factor = 1`, `onset = 0` or `onset = diagnosis`.

Source: derived here. -/
theorem chronologicalTime_eq_linearAge_iff (c : TwoRateClock) :
    (∀ T ∈ Set.Icc (0 : ℝ) 1, c.chronologicalTime T = T * c.diagnosis) ↔
      c.factor = 1 ∨ c.onset = 0 ∨ c.onset = c.diagnosis := by
  constructor
  · intro hall
    by_contra! h
    obtain ⟨ha, hs, hD⟩ := h
    have hlt := c.linearAge_lt_chronologicalTime (T := 1 / 2) (by constructor <;> norm_num)
      (lt_of_le_of_ne c.one_le_factor ha.symm)
      ⟨lt_of_le_of_ne c.onset_nonneg hs.symm, lt_of_le_of_ne c.onset_le_diagnosis hD⟩
    exact hlt.ne' (hall _ (by constructor <;> norm_num))
  · rintro (ha | hs | hs) T hT
    · apply sub_eq_zero.mp
      rw [c.age_gap]
      split <;> simp [ha]
    · rcases hT.1.eq_or_lt with hz | hp
      · simp [← hz, chronologicalTime, c.onset_nonneg]
      · have h := mul_pos hp c.span_pos
        have hn : ¬ T * c.span ≤ c.onset := by linarith
        apply sub_eq_zero.mp
        rw [c.age_gap, ite_eq_right hn, hs]
        simp
    · have hspan : c.span = c.diagnosis := by simp [span, hs]
      have hbefore : T * c.span ≤ c.onset := by
        rw [hs, hspan]
        exact mul_le_of_le_one_left c.diagnosis_pos.le hT.2
      apply sub_eq_zero.mp
      rw [c.age_gap, ite_eq_left hbefore, hs]
      simp

/-- For every real `T`, `chronologicalTime T ∈ [0, diagnosis]` if and only if `T ∈ [0, 1]`.

Source: derived here. -/
theorem chronologicalTime_mem_Icc_iff (c : TwoRateClock) (T : ℝ) :
    c.chronologicalTime T ∈ Set.Icc 0 c.diagnosis ↔ T ∈ Set.Icc 0 1 := by
  rw [← c.molecularTime_mem_Icc_iff, c.molecularTime_chronologicalTime]

/-- `chronologicalTime 0 = 0` and `chronologicalTime 1 = diagnosis`.

Source: derived here. -/
theorem chronologicalTime_endpoints (c : TwoRateClock) :
    c.chronologicalTime 0 = 0 ∧ c.chronologicalTime 1 = c.diagnosis := by
  constructor
  · simpa only [c.molecularTime_endpoints.1] using c.chronologicalTime_molecularTime 0
  · simpa only [c.molecularTime_endpoints.2] using c.chronologicalTime_molecularTime c.diagnosis

end TwoRateClock

/-- Suppose the per-copy rate `μ` is nonzero, the history amplifies at least one copy, and `B ≥ 1`
bounds every original copy's descendant count. Write `E m = expectedCount μ (molecularTime t) m`.
Then `chronologicalTime` of
`finalCopies * (∑_{m=2}^B E m) / (amplified * ∑_{m=0}^B m * E m)`
equals `t`.

Source: M. Gerstung, C. Jolly, I. Leshchiner et al., *The evolutionary history of 2,658 cancers*,
Nature 578 (2020), 122–128 (https://doi.org/10.1038/s41586-019-1907-7), main text, “Reconstructing
the life history of tumours”, for the molecular time of a copy-number gain. The closed form of the
inverse and its composition with `timing_eq` are derived here. -/
theorem chronologicalTime_timing_eq (h : GainHistory) (c : TwoRateClock) (t : ℝ)
    {μ : ℝ} (hμ : μ ≠ 0) {B : ℕ} (hB : ∀ i, h.desc i ≤ B) (hB1 : 1 ≤ B)
    (ha : 0 < h.amplified) :
    let E := h.expectedCount μ (c.molecularTime t)
    c.chronologicalTime (h.finalCopies * (∑ m ∈ Finset.Ico 2 (B + 1), E m) /
      (h.amplified * ∑ m ∈ Finset.range (B + 1), (m : ℝ) * E m)) = t := by
  dsimp only
  rw [← h.timing_eq (c.molecularTime t) hμ hB hB1 ha, c.chronologicalTime_molecularTime]

/-- The retrospective paired-sample estimate is `(relapseOnly / shared) * (diagnosis / elapsed)`,
where `elapsed` is time from diagnosis to relapse. It is `none` if the shared count is zero,
if `diagnosis ≤ 0`, or if `elapsed ≤ 0`.

Source: M. Gerstung, C. Jolly, I. Leshchiner et al., *The evolutionary history of 2,658 cancers*,
Nature 578 (2020), 122–128 (https://doi.org/10.1038/s41586-019-1907-7), Methods, “Real-time
estimation of WGD and MRCA”: the estimate `a = n_R / n_D * t_D / t_R` from the counts shared by both
samples and private to the relapse. The `none` cases are this definition's convention. -/
noncomputable def pairedSampleAcceleration (shared relapseOnly : ℕ) (diagnosis elapsed : ℝ) :
    Option ℝ :=
  if 0 < shared ∧ 0 < diagnosis ∧ 0 < elapsed then
    some (((relapseOnly : ℝ) / shared) * (diagnosis / elapsed))
  else none

/-- Take a two-rate clock with baseline rate `r₀ > 0`, factor `a ≥ 1`, onset `s` and diagnosis age
`d`, where `0 ≤ s ≤ d` and `0 < d`. Its cumulative burden is `M(t) = r₀ * t` for `t ≤ s` and
`M(t) = r₀ * (s + a * (t - s))` otherwise, and molecular time is `M(t) / M(d)`. For a real `T`,
put `τ = T * (s + a * (d - s))`; the chronological time of `T` is `τ` if `τ ≤ s` and
`s + (τ - s) / a` otherwise. This conversion and molecular time are inverse to each other on all
real ages and fractions, and `M(t) / M(d) ∈ [0, 1]` exactly when `t ∈ [0, d]`. For `T ∈ [0, 1]`
the chronological time of `T` is at least `T * d`, and it equals `T * d` for every such `T`
exactly when `a = 1`, `s = 0` or `s = d`.

For a gain history, a nonzero per-copy rate `μ`, some copy amplified and every descendant count at
most `B ≥ 1`, write `E m = expectedCount μ (M(t) / M(d)) m`. Then the chronological time of
`finalCopies * (∑_{m=2}^B E m) / (amplified * ∑_{m=0}^B m * E m)` is `t`. For a positive shared
count `nD` and a positive time `tR` from diagnosis to relapse, the paired-sample estimate with
relapse-only count `nR` is `some ((nR / nD) * (d / tR))`.

Source: M. Gerstung, C. Jolly, I. Leshchiner et al., *The evolutionary history of 2,658 cancers*,
Nature 578 (2020), 122–128 (https://doi.org/10.1038/s41586-019-1907-7), Supplementary Information,
§6.8, for the piecewise rate; main text, “Reconstructing the life history of tumours”, and
Supplementary Information, §6.1, for molecular time; and Methods, “Real-time estimation of WGD and
MRCA”, for the paired-sample estimate. The closed forms of `M` and of its inverse, the inverse
identities, the interval correspondence, the bound with its equality case and the composition with
`timing_eq` are derived here. -/
theorem chronologicalTime_spec (c : TwoRateClock) :
    (∀ t, c.chronologicalTime (c.molecularTime t) = t) ∧
    (∀ T, c.molecularTime (c.chronologicalTime T) = T) ∧
    (∀ t, c.molecularTime t ∈ Set.Icc 0 1 ↔ t ∈ Set.Icc 0 c.diagnosis) ∧
    (∀ T ∈ Set.Icc (0 : ℝ) 1, T * c.diagnosis ≤ c.chronologicalTime T) ∧
    ((∀ T ∈ Set.Icc (0 : ℝ) 1, c.chronologicalTime T = T * c.diagnosis) ↔
      c.factor = 1 ∨ c.onset = 0 ∨ c.onset = c.diagnosis) ∧
    (∀ (h : GainHistory) (t μ : ℝ) (B : ℕ), μ ≠ 0 → (∀ i, h.desc i ≤ B) → 1 ≤ B →
      0 < h.amplified → let E := h.expectedCount μ (c.molecularTime t)
        c.chronologicalTime (h.finalCopies * (∑ m ∈ Finset.Ico 2 (B + 1), E m) /
          (h.amplified * ∑ m ∈ Finset.range (B + 1), (m : ℝ) * E m)) = t) ∧
    (∀ (nD nR : ℕ) (tR : ℝ), 0 < nD → 0 < tR →
      pairedSampleAcceleration nD nR c.diagnosis tR =
        some (((nR : ℝ) / nD) * (c.diagnosis / tR))) := by
  refine ⟨c.chronologicalTime_molecularTime, c.molecularTime_chronologicalTime,
    c.molecularTime_mem_Icc_iff, fun _ hT => c.linearAge_le_chronologicalTime hT,
    c.chronologicalTime_eq_linearAge_iff,
    fun h t _ _ hμ hB hB1 ha => chronologicalTime_timing_eq h c t hμ hB hB1 ha, ?_⟩
  intro nD nR tR hn ht
  simp [pairedSampleAcceleration, hn, c.diagnosis_pos, ht]

end Domains.Biology.CancerGenomics.MolecularChronology
