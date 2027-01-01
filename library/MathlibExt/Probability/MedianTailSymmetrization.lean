/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Median
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Median-tail symmetrization

A deviation from a median can be compared with the difference of two independent copies. The
factor two comes from the fact that a median leaves at least half of the mass on either side.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set

/-- **Median-tail symmetrization.** Let $m$ be a median of a probability measure $\nu$ on
$\mathbb{R}$, and let $t$ be a real number. Then
$$
\nu\{x : t \le |x-m|\} \le
  2 (\nu \otimes \nu)\{(x,y) : t \le |x-y|\}.
$$
Thus the tail around a median is at most twice the tail of the difference of two independent
copies.

Source: derived here. -/
theorem measureReal_abs_sub_median_le_two_mul_prod (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {m t : ℝ} (hm : IsMedian ν m) :
    ν.real {x | t ≤ |x - m|} ≤ 2 * (ν.prod ν).real {p | t ≤ |p.1 - p.2|} := by
  by_cases ht : t ≤ 0
  · have hleft : {x : ℝ | t ≤ |x - m|} = univ := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact ht.trans (abs_nonneg _)
    have hright : {p : ℝ × ℝ | t ≤ |p.1 - p.2|} = univ := by
      ext p
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact ht.trans (abs_nonneg _)
    rw [hleft, hright, probReal_univ, probReal_univ]
    norm_num
  · have ht : 0 < t := lt_of_not_ge ht
    let A : Set ℝ := Iic (m - t)
    let B : Set ℝ := Ici (m + t)
    let C : Set ℝ := Ici m
    let D : Set ℝ := Iic m
    let R : Set (ℝ × ℝ) := (A ×ˢ C) ∪ (B ×ˢ D)
    let E : Set (ℝ × ℝ) := {p | t ≤ |p.1 - p.2|}
    have htail : {x | t ≤ |x - m|} = A ∪ B := by
      ext x
      simp only [A, B, mem_ofPred_eq, mem_union, mem_Iic, mem_Ici]
      constructor
      · intro h
        rcases le_abs.mp h with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl (by linarith))
    have hdisj : Disjoint (A ×ˢ C) (B ×ˢ D) := by
      refine disjoint_left.2 fun p hpA hpB => ?_
      have hpA' := hpA.1
      have hpB' := hpB.1
      simp only [A, B, mem_Iic, mem_Ici] at hpA' hpB'
      linarith
    have hRsub : R ⊆ E := by
      intro p hp
      change p ∈ (A ×ˢ C) ∪ (B ×ˢ D) at hp
      change t ≤ |p.1 - p.2|
      rcases hp with hp | hp
      · rcases hp with ⟨hpA, hpC⟩
        simp only [A, C, mem_Iic, mem_Ici] at hpA hpC
        exact le_abs.mpr (Or.inr (by linarith))
      · rcases hp with ⟨hpB, hpD⟩
        simp only [B, D, mem_Ici, mem_Iic] at hpB hpD
        exact le_abs.mpr (Or.inl (by linarith))
    have hR : (ν.prod ν).real R =
        ν.real A * ν.real C + ν.real B * ν.real D := by
      change (ν.prod ν).real ((A ×ˢ C) ∪ (B ×ˢ D)) = _
      rw [measureReal_union hdisj (measurableSet_Ici.prod measurableSet_Iic),
        measureReal_prod_prod, measureReal_prod_prod]
    have hA : (1 / 2 : ℝ) * ν.real A ≤ ν.real A * ν.real C := by
      simpa [C, mul_comm] using
        mul_le_mul_of_nonneg_left hm.2 (measureReal_nonneg : 0 ≤ ν.real A)
    have hB : (1 / 2 : ℝ) * ν.real B ≤ ν.real B * ν.real D := by
      simpa [D, mul_comm] using
        mul_le_mul_of_nonneg_left hm.1 (measureReal_nonneg : 0 ≤ ν.real B)
    calc
      ν.real {x | t ≤ |x - m|} = ν.real (A ∪ B) := congrArg ν.real htail
      _ ≤ ν.real A + ν.real B := measureReal_union_le A B
      _ = 2 * ((1 / 2 : ℝ) * ν.real A + (1 / 2 : ℝ) * ν.real B) := by ring
      _ ≤ 2 * (ν.real A * ν.real C + ν.real B * ν.real D) := by gcongr
      _ = 2 * (ν.prod ν).real R := by rw [hR]
      _ ≤ 2 * (ν.prod ν).real E := by
        exact mul_le_mul_of_nonneg_left
          (measureReal_mono hRsub (measure_ne_top (ν.prod ν) E)) (by norm_num)
      _ = 2 * (ν.prod ν).real {p | t ≤ |p.1 - p.2|} := rfl

end ProbabilityTheory
