/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.Basic
import Mathlib.Data.Fintype.Fin

/-!
# From add/remove to replace-one differential privacy

For a finite record type with decidable equality, a histogram mechanism with values in measures on
a measurable output space transfers its add/remove guarantee `(ε, δ)` to a replace-one guarantee
`(2ε, (1 + exp ε) * δ)` on databases of any fixed number of rows, for real `ε ≥ 0` and extended
nonnegative `δ`. Here add/remove adjacency is integer `ℓ₁` distance at most one between histograms,
whereas replace-one adjacency allows at most one differing row. Deleting that row from both
databases gives a common intermediate histogram. Equal databases, including empty ones, are also
neighbours.

## References

* Thomas Steinke, *Composition of Differential Privacy & Privacy Amplification by Subsampling*,
  Chapter 3 of *Differential Privacy in Artificial Intelligence: From Theory to Practice*, edited by
  Ferdinando Fioretto and Pascal Van Hentenryck, Now Publishers, 2025, pp. 77–155,
  §3.6.2, pp. 122–123: <https://doi.org/10.1561/9781638284772.ch3>.
* Cynthia Dwork and Aaron Roth, *The Algorithmic Foundations of Differential Privacy*,
  Foundations and Trends in Theoretical Computer Science 9(3–4), 2014, pp. 211–407,
  Definitions 2.3–2.4 for histogram adjacency and the privacy inequality.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.Crypto.Privacy

/-- **Add/remove differential privacy implies replace-one differential privacy.** Let `U` be a
finite record type with decidable equality, `n` any natural number, `ε : ℝ` nonnegative, and
`δ : ℝ≥0∞`. For a database `S : Fin n → U`, its histogram `h(S)` counts the occurrences of each
record in `List.ofFn S`. If a histogram mechanism `M` is `(ε, δ)`-differentially private for
histograms at integer `ℓ₁` distance at most one, then `S ↦ M (h(S))` is
`(2ε, (1 + exp ε) * δ)`-differentially private for row databases differing in at most one row.
Equal databases count as neighbours, also when `n = 0`. The inequality is for every measurable
event. There is no upper bound on `δ`; at `ε = 0` the new budget is `(0, 2 * δ)`. The mechanism may
return arbitrary measures on the measurable output space, not just probability measures as in
Thomas Steinke, *Composition of Differential Privacy & Privacy Amplification by Subsampling*
(2025), §3.6.2, pp. 122–123. -/
theorem DifferentiallyPrivate.add_remove_to_replace_one {U Ω : Type*} [Fintype U] [DecidableEq U]
    [MeasurableSpace Ω] {n : ℕ} {M : (U → ℕ) → Measure Ω} {ε : ℝ} {δ : ℝ≥0∞}
    (h : DifferentiallyPrivate histogramAdj M ε δ) (hε : 0 ≤ ε) :
    DifferentiallyPrivate hammingAdj (fun S : Fin n → U ↦ M (fun u ↦ (List.ofFn S).count u))
      (2 * ε) ((1 + ENNReal.ofReal (Real.exp ε)) * δ) := by
  intro S T hST A hA
  let hist (R : Fin n → U) : U → ℕ := fun u ↦ (List.ofFn R).count u
  rcases hST with rfl | ⟨i, hi⟩
  · have hfactor : 1 ≤ ENNReal.ofReal (Real.exp (2 * ε)) :=
      ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (mul_nonneg zero_le_two hε))
    calc
      M (hist S) A = 1 * M (hist S) A := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp (2 * ε)) * M (hist S) A := mul_le_mul' hfactor le_rfl
      _ ≤ _ := le_self_add
  -- Count only the remaining rows, so the intermediate histogram needs no subtraction.
  let z₁ (u : U) : ℕ := ∑ j ∈ Finset.univ.erase i, if S j = u then 1 else 0
  have hist_eq (R : Fin n → U) (hR : ∀ j, j ≠ i → S j = R j) :
      hist R = z₁ + Pi.single (R i) 1 := by
    funext u
    change (List.ofFn R).count u = z₁ u + (Pi.single (R i) 1 : U → ℕ) u
    simp only [List.count_ofFn, Finset.card_eq_sum_ones, Finset.sum_filter, Pi.single_apply,
      (eq_comm : u = R i ↔ R i = u)]
    calc
      (∑ j : Fin n, if R j = u then 1 else 0) =
          (∑ j ∈ Finset.univ.erase i, if R j = u then 1 else 0) +
            (if R i = u then 1 else 0) := (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
      _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun j hj ↦ by rw [← hR j (Finset.ne_of_mem_erase hj)]
  let z : ℕ → U → ℕ
    | 0 => hist S
    | 1 => z₁
    | _ + 2 => hist T
  have hz : ∀ j < 2, histogramAdj (z j) (z (j + 1)) := by
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · change histogramAdj (hist S) z₁
      rw [hist_eq S fun _ _ ↦ rfl]
      exact histogramAdj_iff_eq_or_add_single.mpr (Or.inr ⟨S i, Or.inl rfl⟩)
    · change histogramAdj z₁ (hist T)
      rw [hist_eq T hi]
      exact histogramAdj_iff_eq_or_add_single.mpr (Or.inr ⟨T i, Or.inr rfl⟩)
  simpa [z, hist, Finset.sum_range_succ] using h.group_sum (k := 2) hz hA

/-- **Add/remove differential privacy implies replace-one differential privacy.** For a finite
record universe `U` and any number `n` of rows, the histogram of `S : Fin n → U` counts each
record in `List.ofFn S`; decidable equality is used to compute these counts. If a mechanism
with values in probability measures is `(ε, δ)`-differentially private for `histogramAdj`, with
`ε ≥ 0` and `δ : ℝ≥0∞`, its composition with this histogram is
`(2 * ε, (1 + exp ε) * δ)`-differentially private for `hammingAdj`. Histogram adjacency uses
absolute integer count differences; row adjacency allows at most one differing row, including
equal and empty databases. Both privacy bounds quantify over every measurable output event.

Source: T. Steinke, *Composition of Differential Privacy & Privacy Amplification by Subsampling*,
Section 3.6.2 of *Differential Privacy in Artificial Intelligence: From Theory to Practice*
(2025), or arXiv:2210.00597v4, Section 6.2. The exact error budget is the two-step instance of
`DifferentiallyPrivate.group_sum`. -/
theorem differentiallyPrivate_histogram_to_hamming {U Ω : Type*}
    [Fintype U] [DecidableEq U] [MeasurableSpace Ω] {n : ℕ}
    {M : (U → ℕ) → Measure Ω} [∀ x, IsProbabilityMeasure (M x)] {ε : ℝ} {δ : ℝ≥0∞}
    (hε : 0 ≤ ε) (h : DifferentiallyPrivate histogramAdj M ε δ) :
    DifferentiallyPrivate hammingAdj (fun S : Fin n → U ↦ M (fun u ↦ (List.ofFn S).count u))
      (2 * ε) ((1 + ENNReal.ofReal (Real.exp ε)) * δ) :=
  DifferentiallyPrivate.add_remove_to_replace_one h hε

end Cslib.Crypto.Privacy
