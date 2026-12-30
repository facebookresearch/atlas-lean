/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.LocalProjections

/-! # Tests for the linear-projection information sets and lag convention -/

open MeasureTheory Domains.Economics.LocalProjections

namespace DomainsTest.Economics.LocalProjections

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- Without contemporaneous controls the first coordinate has its ordinary forecast error.
example (w : ℤ → Fin 2 → Lp ℝ 2 μ) (t : ℤ) :
    lpInnovation w t (xIndex 0 0) = innovation w t 0 := rfl

example : yIndex 0 0 = (1 : Fin 2) := rfl

variable {r q : ℕ} (S : Setup μ r q)

-- The horizon-zero response uses B itself, not a lagged VAR matrix.
example : S.C 0 * S.cholesky = S.cholesky := by
  have h := congrArg PowerSeries.constantCoeff S.left_inv
  simp only [lagPolynomial, map_mul, PowerSeries.constantCoeff_mk, mul_one, map_one] at h
  rw [h, Matrix.one_mul]

-- Even a control ordered after y is included at *every* strictly earlier date.
example (s t : ℤ) (hst : s < t) (i : Fin (r + 2 + q)) (h : ℕ) :
    inner ℝ (S.w s i) (S.residual t h) = 0 := by
  let H := (information S.w t (r + 1)).toSubmodule
  have hmem : S.w s i ∈ H :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span
      (Set.mem_insert_of_mem _ ⟨s, i, Or.inl hst, rfl⟩))
  exact (H.mem_orthogonal _).mp (H.sub_starProjection_mem_orthogonal _) _ hmem

-- The LP innovation is orthogonal to contemporaneous r, not just to the past.
example (t : ℤ) (i : Fin (r + 2 + q)) (hi : i.val < r) :
    inner ℝ (S.w t i) (lpInnovation S.w t (xIndex r q)) = 0 := by
  let H := (information S.w t r).toSubmodule
  have hmem : S.w t i ∈ H :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span
      (Set.mem_insert_of_mem _ ⟨t, i, Or.inr ⟨rfl, hi⟩, rfl⟩))
  exact (H.mem_orthogonal _).mp (H.sub_starProjection_mem_orthogonal _) _ hmem

-- Two decompositions of the fitted value must give the same scalar coefficient.
example (t : ℤ) (h : ℕ) (b b' : ℝ)
    (hb : S.fitted t h - b • S.w t (xIndex r q) ∈ information S.w t r)
    (hb' : S.fitted t h - b' • S.w t (xIndex r q) ∈ information S.w t r) : b = b' := by
  by_contra hne
  let H := (information S.w t r).toSubmodule
  have hdiff := H.sub_mem hb' hb
  rw [sub_sub_sub_cancel_left, ← sub_smul] at hdiff
  have hmem := (H.smul_mem_iff (sub_ne_zero.mpr hne)).mp hdiff
  have hzero : lpInnovation S.w t (xIndex r q) = 0 :=
    sub_eq_zero.mpr (Submodule.starProjection_eq_self_iff.mpr hmem).symm
  simpa [hzero] using S.lp_pos t

end DomainsTest.Economics.LocalProjections
