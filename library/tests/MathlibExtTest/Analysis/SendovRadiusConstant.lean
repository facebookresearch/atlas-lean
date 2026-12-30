/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SendovRadiusConstant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.GaussLucas

/-!
# Tests for Sendov's conjecture

The Sendov radius is an infimum, so `sendovConjecture_holds` says something about polynomials only
once some radius is known to be admissible. `isAdmissibleRadius_two` provides one, by the
Gauss–Lucas theorem. The tests then derive from `sendovConjecture_holds` that every radius larger
than `1` is admissible, the classical form of Sendov's conjecture with the bound `1`, and that the
Sendov radius is exactly `1`. The classical form is applied to a cubic at a zero on the unit circle,
and to a cubic at a zero in the open unit disk.
-/

namespace MathlibExtTest.Analysis.SendovRadiusConstant

open MathlibExt.Analysis.SendovRadiusConstantWanted Polynomial

/-- The radius `2` is admissible, by the Gauss–Lucas theorem. -/
theorem isAdmissibleRadius_two : IsAdmissibleRadius 2 := by
  refine ⟨two_pos, fun n hn f hf hroots lam hlam ↦ ?_⟩
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf; omega
  have hd : f.derivative.natDegree = n - 1 := by rw [natDegree_derivative, hf]
  have hd0 : f.derivative ≠ 0 := by intro h; rw [h, natDegree_zero] at hd; omega
  obtain ⟨c, hc⟩ := Complex.exists_root (f := f.derivative)
    (natDegree_pos_iff_degree_pos.1 (by omega))
  refine ⟨c, hc, ?_⟩
  have hdeg : 0 < f.degree := natDegree_pos_iff_degree_pos.1 (by omega)
  have hsub : f.rootSet ℂ ⊆ Metric.closedBall 0 1 := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    exact hroots z (by simpa using (mem_rootSet.1 hz).2)
  have hmem : c ∈ f.derivative.rootSet ℂ := mem_rootSet.2 ⟨hd0, by simpa using hc⟩
  have hball := convexHull_min hsub (convex_closedBall 0 1)
    (rootSet_derivative_subset_convexHull_rootSet hdeg hmem)
  rw [mem_closedBall_zero_iff] at hball
  linarith [norm_sub_le c lam, hroots lam hlam]

/-- Every radius larger than `1` is admissible. -/
theorem isAdmissibleRadius_of_one_lt {R : ℝ} (hR : 1 < R) : IsAdmissibleRadius R := by
  obtain ⟨S, hS, hSR⟩ :=
    exists_lt_of_csInf_lt ⟨2, isAdmissibleRadius_two⟩ (sendovConjecture_holds.trans_lt hR)
  exact IsAdmissibleRadius.mono hS hSR.le

/-- For a complex polynomial of degree at least two with all zeros in the closed unit disk, each
zero is within distance one of a critical point. The least distance is at most `R` for every
`R > 1`, hence at most one. -/
theorem exists_critical_point (f : ℂ[X]) (hf : 2 ≤ f.natDegree)
    (hroots : ∀ z, f.eval z = 0 → ‖z‖ ≤ 1) (lam : ℂ) (hlam : f.eval lam = 0) :
    ∃ c, f.derivative.eval c = 0 ∧ ‖c - lam‖ ≤ 1 := by
  have hd0 : f.derivative ≠ 0 := by
    intro h
    have := derivative_eq_zero.1 h
    omega
  have key : ∀ R : ℝ, 1 < R → ∃ c ∈ f.derivative.roots.toFinset, ‖c - lam‖ ≤ R := by
    intro R hR
    obtain ⟨c, hc, hcR⟩ :=
      (isAdmissibleRadius_of_one_lt hR).2 _ hf f rfl hroots lam hlam
    exact ⟨c, Multiset.mem_toFinset.2 ((mem_roots hd0).2 hc), hcR⟩
  obtain ⟨c₀, hc₀, -⟩ := key 2 one_lt_two
  obtain ⟨c, hc, hmin⟩ :=
    f.derivative.roots.toFinset.exists_min_image (fun c ↦ ‖c - lam‖) ⟨c₀, hc₀⟩
  refine ⟨c, (mem_roots hd0).1 (Multiset.mem_toFinset.1 hc), le_of_forall_gt_imp_ge_of_dense ?_⟩
  intro R hR
  obtain ⟨c', hc', hR'⟩ := key R hR
  exact (hmin c' hc').trans hR'

/-- The Sendov radius is exactly `1`: the zero `1` of `X ^ 2 - 1` is at distance `1` from the only
critical point `0`. -/
theorem sendovRadius_eq_one : sendovRadius = 1 := by
  refine le_antisymm sendovConjecture_holds (le_csInf ⟨2, isAdmissibleRadius_two⟩ fun R hR ↦ ?_)
  obtain ⟨c, hc, hcR⟩ := hR.2 2 le_rfl (X ^ 2 - 1) (by compute_degree!) (fun z hz ↦ by
    have h : z ^ 2 = 1 := by simpa [sub_eq_zero] using hz
    have h' : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, h, norm_one]
    nlinarith [norm_nonneg z]) 1 (by simp)
  have h0 : c = 0 := by simpa using hc
  simpa [h0] using hcR

example : lowerBoundOne := sendovRadius_eq_one.ge

example : upperBoundTwo := sendovRadius_eq_one.le.trans one_le_two

/-- A zero on the unit circle: the zero `I` of `(X - 1) (X + 1) (X - I)`. -/
example : ∃ c : ℂ, 3 * c ^ 2 - 2 * Complex.I * c - 1 = 0 ∧ ‖c - Complex.I‖ ≤ 1 := by
  have hdeg : ((X - C 1) * (X - C (-1)) * (X - C Complex.I)).natDegree = 3 := by compute_degree!
  obtain ⟨c, hc, h⟩ := exists_critical_point ((X - C 1) * (X - C (-1)) * (X - C Complex.I))
    (by omega) (fun z hz ↦ by
      simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hz
      rcases hz with (rfl | rfl) | rfl <;> simp) Complex.I (by simp)
  refine ⟨c, ?_, h⟩
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, eval_one, eval_zero] at hc
  linear_combination hc

/-- A zero in the open unit disk: the zero `1 / 2` of `(X - 1 / 2) (X - I) (X + I)`. -/
example : ∃ c : ℂ, 3 * c ^ 2 - c + 1 = 0 ∧ ‖c - 1 / 2‖ ≤ 1 := by
  have hdeg : ((X - C (1 / 2)) * (X - C Complex.I) * (X - C (-Complex.I))).natDegree = 3 := by
    compute_degree!
  obtain ⟨c, hc, h⟩ := exists_critical_point
    ((X - C (1 / 2)) * (X - C Complex.I) * (X - C (-Complex.I))) (by omega) (fun z hz ↦ by
      simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hz
      rcases hz with (rfl | rfl) | rfl <;> norm_num) (1 / 2) (by simp)
  refine ⟨c, ?_, h⟩
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, eval_one, eval_zero] at hc
  linear_combination hc + Complex.I_sq

end MathlibExtTest.Analysis.SendovRadiusConstant
