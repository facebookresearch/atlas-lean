/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Set

/-- **Shifted quantile inequalities exactly characterize a uniform cdf error bound.**
For two real probability laws and $0\le e<1$, their cdfs differ everywhere by at most $e$
exactly when each law's quantile at $u-e$ is at most the other's at $u$ for $e<u<1$.
In particular each interior quantile with $e<u<1-e$ lies between the reference quantiles
at $u-e$ and $u+e$. Atoms are allowed on either side.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.16(a,b), p. 136, asks to transfer a Berry–Esseen cdf error to
strict thresholds and intervals. The exact converse between a uniform cdf bound and shifted
quantile inequalities for arbitrary real probability laws, including atoms, is proved here. -/
theorem quantile_band_cdf_equivalence (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (e : ℝ) (he : e ∈ Ico (0 : ℝ) 1) :
    let close := ∀ x, |cdf μ x-cdf ν x| ≤ e
    (close ↔ ∀ u ∈ Ioo e 1, cdfQuantile ν (u-e) ≤ cdfQuantile μ u ∧
      cdfQuantile μ (u-e) ≤ cdfQuantile ν u) ∧
      (close → ∀ u ∈ Ioo e (1-e),
        cdfQuantile μ u ∈ Icc (cdfQuantile ν (u-e)) (cdfQuantile ν (u+e))) := by
  intro close
  have one (A B : Measure ℝ) [IsProbabilityMeasure A] [IsProbabilityMeasure B] :
      (∀ x,cdf A x ≤ cdf B x+e) ↔ ∀ u∈Ioo e 1,cdfQuantile B (u-e) ≤ cdfQuantile A u := by
    constructor
    · intro bound u hu
      apply (cdfQuantile_le_iff B (show u-e ∈ Ioo (0:ℝ) 1 from
        ⟨sub_pos.mpr hu.1,by linarith only [he.1,hu.2]⟩)).mpr
      have h := cdfQuantile_mem A (show u∈Ioo (0:ℝ) 1 from ⟨he.1.trans_lt hu.1,hu.2⟩)
      linarith only [h,bound (cdfQuantile A u)]
    · intro band x; by_contra! gap
      obtain ⟨u,lo,hi⟩ := exists_between gap
      have h0 := cdf_nonneg B x; have h1 := cdf_le_one A x
      have hu : u∈Ioo e 1 := ⟨by linarith,hi.trans_le h1⟩
      have le := (band u hu).trans ((cdfQuantile_le_iff A ⟨he.1.trans_lt hu.1,hu.2⟩).mpr hi.le)
      have h := (cdfQuantile_le_iff B (show u-e ∈ Ioo (0:ℝ) 1 from
        ⟨sub_pos.mpr hu.1,by linarith only [hu.2,he.1]⟩)).mp le
      linarith
  have both : close ↔ ∀ u∈Ioo e 1,cdfQuantile ν (u-e) ≤ cdfQuantile μ u ∧
      cdfQuantile μ (u-e) ≤ cdfQuantile ν u := by
    constructor
    · intro h u hu; exact ⟨(one μ ν).mp (fun x => by linarith only [(abs_le.mp (h x)).2]) u hu,
        (one ν μ).mp (fun x => by linarith only [(abs_le.mp (h x)).1]) u hu⟩
    · intro h x; apply abs_le.mpr; constructor
      · linarith only [(one ν μ).mpr (fun u hu => (h u hu).2) x]
      · linarith only [(one μ ν).mpr (fun u hu => (h u hu).1) x]
  refine ⟨both,?_⟩; intro h u hu
  have a := both.mp h u ⟨hu.1,by linarith only [he.1,hu.2]⟩
  have b := both.mp h (u+e) ⟨by linarith only [hu.1,he.1],by linarith only [hu.2]⟩
  exact ⟨a.1,by simpa using b.2⟩

end MathlibExt.Probability
