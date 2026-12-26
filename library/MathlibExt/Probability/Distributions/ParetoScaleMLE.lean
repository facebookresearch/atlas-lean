/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Pareto

/-!
# Maximum likelihood for the scale of a Type-I Pareto distribution

Fix a positive shape and a finite sample of real observations whose minimum `m` is positive.
For the Type-I Pareto density that includes its cutoff (Mathlib's `paretoPDF`), the likelihood
of the sample, as a function of the positive scale, is largest at `m` and strictly smaller at
every other positive scale.

## Main results

* `ProbabilityTheory.prod_paretoPDF_lt_at_min`: every positive scale other than `m` gives a
  strictly smaller likelihood than `m`.
* `ProbabilityTheory.isMaxOn_prod_paretoPDF`: over the positive scales, the likelihood attains
  its maximum at `m`.
-/

public section

open Set
open scoped ENNReal

namespace ProbabilityTheory

/-- Fix a positive shape $r$ and a finite sample $(x_i)$ of real observations with positive
minimum $m$. Let $g(x\mid s,r)$ be the Type-I Pareto density of scale $s$ and shape $r$,
with its cutoff $x=s$ included. The likelihood $L(s)=\prod_i g(x_i\mid s,r)$ is strictly
smaller than $L(m)$ at every positive scale $s\ne m$.

Source: derived here. -/
theorem prod_paretoPDF_lt_at_min {ι : Type*} [Fintype ι] (x : ι → ℝ) {r m s : ℝ}
    (hr : 0 < r) (hm : IsLeast (range x) m) (hm₀ : 0 < m) (hs : 0 < s) (hne : s ≠ m) :
    (∏ i, paretoPDF s r (x i)) < ∏ i, paretoPDF m r (x i) := by
  obtain ⟨j, hj⟩ := hm.1
  have lower (i) : m ≤ x i := hm.2 (mem_range_self i)
  have pos (i) := paretoPDFReal_pos hm₀ hr (lower i)
  have asReal (t : ℝ) (ht : 0 < t) : (∏ i, paretoPDF t r (x i)) =
      ENNReal.ofReal (∏ i, paretoPDFReal t r (x i)) :=
    (ENNReal.ofReal_prod_of_nonneg (fun i _ => paretoPDFReal_nonneg ht.le hr.le (x i))).symm
  rw [asReal s hs, asReal m hm₀]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (Finset.prod_nonneg (fun i _ => paretoPDFReal_nonneg hs.le hr.le (x i)))).mpr
  rcases lt_or_gt_of_ne hne with h | h
  · refine Finset.prod_lt_prod_of_nonempty₀
      (fun i _ => paretoPDFReal_pos hs hr (h.le.trans (lower i))) (fun i _ => ?_) ⟨j, by simp⟩
    simp only [paretoPDFReal, ite_eq_left (h.le.trans (lower i)), ite_eq_left (lower i)]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hs.le h hr) hr)
      (Real.rpow_pos_of_pos (hm₀.trans_le (lower i)) _)
  · have hz : paretoPDFReal s r (x j) = 0 := by simp [paretoPDFReal, hj, h.not_ge]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz]
    exact Finset.prod_pos fun i _ => pos i

/-- For a finite real sample of positive minimum $m$ and fixed positive shape $r$, the
endpoint-inclusive Type-I Pareto likelihood over positive scales attains its maximum at $m$.

Source: derived here. -/
theorem isMaxOn_prod_paretoPDF {ι : Type*} [Fintype ι] (x : ι → ℝ) {r m : ℝ}
    (hr : 0 < r) (hm : IsLeast (range x) m) (hm₀ : 0 < m) :
    IsMaxOn (fun s : ℝ => ∏ i, paretoPDF s r (x i)) (Ioi 0) m := by
  apply isMaxOn_iff.mpr
  intro s hs
  rcases eq_or_ne s m with rfl | hne
  · exact le_rfl
  · exact (prod_paretoPDF_lt_at_min x hr hm hm₀ hs hne).le

end ProbabilityTheory
