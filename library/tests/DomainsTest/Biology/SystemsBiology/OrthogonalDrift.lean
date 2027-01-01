/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.OrthogonalDrift
import Mathlib.Tactic.Linarith

open Biology.OrthogonalDrift Matrix
open scoped RealInnerProductSpace

-- For drift −x the scalar constraint is q(q − 1) ≤ 0, and the maximum is attained at 1.
example : IsOrthogonalSplit (-1 : Matrix Unit Unit ℝ).toEuclideanLin
    (fun x => ⟪x, (1 : Matrix Unit Unit ℝ).toEuclideanLin x⟫ * (1 / 2))
    (0 : Matrix Unit Unit ℝ).toEuclideanLin := by
  have ha : (-1 : Matrix Unit Unit ℝ).IsHurwitz := by
    simpa using (isHurwitz_smul_one (ι := Unit) (neg_neg_of_pos (one_pos : (0 : ℝ) < 1)))
  have hm (Q : Matrix Unit Unit ℝ) (_ : Qᵀ = Q)
      (hQ : ∀ x, x ⬝ᵥ ((Q * (-1 + Q)) *ᵥ x) ≤ 0) : Q.trace ≤ (1 : Matrix Unit Unit ℝ).trace := by
    have h := hQ (fun _ => 1)
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.trace] at h ⊢
    nlinarith
  simpa only [neg_add_cancel] using
    (trace_maximal_quadratic_potential_is_orthogonal ha transpose_one (by simp) hm).2.2

-- The potential cannot increase in the direction of the original drift.
example {ι : Type*} [Fintype ι] [DecidableEq ι] {A P : Matrix ι ι ℝ}
    (hA : A.IsHurwitz) (hs : Pᵀ = P)
    (hf : ∀ x, x ⬝ᵥ ((P * (A + P)) *ᵥ x) ≤ 0)
    (hm : ∀ Q : Matrix ι ι ℝ, Qᵀ = Q →
      (∀ x, x ⬝ᵥ ((Q * (A + Q)) *ᵥ x) ≤ 0) → Q.trace ≤ P.trace)
    (x : EuclideanSpace ℝ ι) : ⟪P.toEuclideanLin x, A.toEuclideanLin x⟫ ≤ 0 := by
  obtain ⟨-, hg, -, hr⟩ := trace_maximal_quadratic_potential_is_orthogonal hA hs hf hm
  obtain ⟨h, ho⟩ := hr x
  rw [(hg x).gradient] at h ho
  rw [h, inner_add_right, ho, add_zero, inner_neg_right, real_inner_self_eq_norm_sq]
  exact neg_nonpos.mpr (sq_nonneg _)
