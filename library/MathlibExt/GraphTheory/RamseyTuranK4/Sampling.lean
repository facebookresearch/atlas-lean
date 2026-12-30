/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Fintype.Pi
import MathlibExt.GraphTheory.RamseyTuranK4.Rounding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# A finite sample of cell labels

Integer quotas control the number of sampled labels in every union of cells at once.
-/

open MeasureTheory Finset Set

namespace MathlibExt.GraphTheory.RamseyTuranK4

private theorem realize_counts {M N : ℕ} (m : Fin M → ℕ) (hm : ∑ i, m i = N) :
    ∃ f : Fin N → Fin M, ∀ s : Finset (Fin M), #{j | f j ∈ s} = ∑ i ∈ s, m i := by
  classical
  let e := (finSigmaFinEquiv (n := m)).trans (finCongr hm)
  refine ⟨fun j ↦ (e.symm j).1, fun s ↦ ?_⟩
  rw [card_filter]
  change (∑ j, (fun t : (i : Fin M) × Fin (m i) ↦ if t.1 ∈ s then 1 else 0) (e.symm j)) = _
  rw [e.symm.sum_comp (fun t ↦ if t.1 ∈ s then (1 : ℕ) else 0), Fintype.sum_sigma]
  calc
    _ = ∑ i, if i ∈ s then m i else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [hi]
    _ = _ := by rw [← sum_filter]; simp

/-- **Sampling a finite measurable partition.** Let a space with positive finite measure be
measurably labeled by $M$ labels. For $N\ge M$ there is a list of $N$ labels such that, for
every set of labels with normalized mass $w$, its count in the list lies between $Nw-M$
and $2Nw$. -/
public theorem exists_label_sample {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] (hν : 0 < ν.real univ) {M N : ℕ} (q : X → Fin M)
    (hq : Measurable q) (hN : M ≤ N) : ∃ f : Fin N → Fin M, ∀ I : Finset (Fin M),
    (N : ℝ) * (ν.real (q ⁻¹' (I : Set (Fin M))) / ν.real univ) - M ≤ #{j | f j ∈ I} ∧
      (#{j | f j ∈ I} : ℝ) ≤ 2 * N * (ν.real (q ⁻¹' (I : Set (Fin M))) / ν.real univ) := by
  classical
  let w (i : Fin M) := ν.real (q ⁻¹' {i}) / ν.real univ
  have hsum (I : Finset (Fin M)) : ∑ i ∈ I, w i = ν.real (q ⁻¹' (I : Set _)) / ν.real univ := by
    dsimp only [w]
    rw [← sum_div, ← Set.biUnion_preimage_singleton q (I : Set _)]
    exact congrArg (· / ν.real univ) (measureReal_biUnion_finset (μ := ν)
      (Set.pairwiseDisjoint_fiber q (I : Set _)) (fun i _ ↦ hq (measurableSet_singleton i))).symm
  have hw (i) : 0 ≤ w i := div_nonneg measureReal_nonneg hν.le
  have htotal : ∑ i, w i = 1 := by simpa [hν.ne'] using hsum Finset.univ
  obtain ⟨m, hm, hquot⟩ := exists_rounded_weights w hw htotal (by simpa using hN)
  obtain ⟨f, hf⟩ := realize_counts m hm
  refine ⟨f, fun I ↦ ?_⟩
  rw [hf I, Nat.cast_sum, ← hsum]
  have hlo (i) : (N : ℝ) * w i ≤ m i + 1 := by
    have h := Nat.lt_floor_add_one ((N : ℝ) * w i)
    have hl : (⌊(N : ℝ) * w i⌋₊ : ℝ) ≤ m i := Nat.cast_le.mpr (hquot i).1
    linarith
  constructor
  · have hsumlo := sum_le_sum (s := I) fun i _ ↦ hlo i
    rw [← mul_sum, sum_add_distrib] at hsumlo
    simp only [sum_const, nsmul_eq_mul, mul_one] at hsumlo
    have hc : (#I : ℝ) ≤ M := by exact_mod_cast (show #I ≤ M by simpa using card_le_univ I)
    linarith
  · rw [mul_sum]
    exact sum_le_sum fun i _ ↦ (hquot i).2

end MathlibExt.GraphTheory.RamseyTuranK4
