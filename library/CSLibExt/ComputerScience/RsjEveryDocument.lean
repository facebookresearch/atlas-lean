/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationRetrieval.BinaryIndependence

/-!
# Robertson–Spärck Jones weight of a term in every document

For a collection of `N ≥ 1` documents, the half-smoothed Robertson–Spärck Jones
weight of a term occurring in every document (`df = N`) is `-log (2 * N + 1)`,
which is strictly negative. At `df = N` the smoothed ratio is
`(1 / 2) / (N + 1 / 2) = 1 / (2 * N + 1)`, whose logarithm is `-log (2 * N + 1)`
by `Real.log_inv`; negativity follows from `rsj_neg_iff` since `N < 2 * N`.

## Main declarations

* `rsj_self_eq_neg_log_and_neg`: the value and the strict negativity of `rsj N N`.

## References

* S. Robertson and H. Zaragoza, *The probabilistic relevance framework: BM25 and
  beyond*, Foundations and Trends in Information Retrieval 3(4) (2009),
  Section 3.1, Equation (3.3), p. 349 (the weight without relevance information).
-/

namespace Cslib.InformationRetrieval

/-- For `N ≥ 1` documents, a term occurring in every document (`df = N`) has
half-smoothed Robertson–Spärck Jones weight `-log (2N + 1)`, which is strictly negative.

Source: S. Robertson and H. Zaragoza, *The probabilistic relevance framework: BM25 and
beyond*, Foundations and Trends in Information Retrieval 3(4) (2009), Section 3.1,
Equation (3.3), p. 349 (the weight without relevance information). -/
public theorem rsj_self_eq_neg_log_and_neg (N : ℕ) (hN : 1 ≤ N) :
    rsj N N = -Real.log (2 * (N : ℝ) + 1) ∧ rsj N N < 0
    := by
  have hnpos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  have h2N1 : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  refine ⟨?_, (rsj_neg_iff (le_refl N)).mpr (by omega)⟩
  unfold rsj
  have harg : ((N : ℝ) - (N : ℝ) + 1 / 2) / ((N : ℝ) + 1 / 2)
      = (2 * (N : ℝ) + 1)⁻¹ := by
    have hnpos' : ((N : ℝ) + 1 / 2) ≠ 0 := ne_of_gt hnpos
    have h2N1' : (2 * (N : ℝ) + 1) ≠ 0 := ne_of_gt h2N1
    field_simp
    ring
  rw [harg, Real.log_inv]

end Cslib.InformationRetrieval
