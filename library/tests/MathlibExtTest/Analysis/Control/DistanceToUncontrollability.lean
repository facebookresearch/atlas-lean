/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.DistanceToUncontrollability
import MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix MathlibExt.Analysis.Control
open MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace DistanceToUncontrollabilityTest

private abbrev One := Matrix (Fin 1) (Fin 1) ℂ
private noncomputable def scalar (a : ℂ) : One := a • (1 : One)

-- For the scalar state i and input gain 2, the row-side singular value is
-- sqrt(|i-z|² + 4). The minimizing shift is i and the distance is 2, not a domain-side zero.
example :
    let A := scalar Complex.I
    let B := scalar 2
    IsLeast {r : ℝ | ∃ E F : One, (reachabilityMatrix (A + E) (B + F) 1).rank ≠ 1 ∧
      ‖fromCols E F‖ = r} 2 := by
  intro A B
  let P := fun z : ℂ ↦ fromCols (A - z • 1) B
  let f := fun z : ℂ ↦ (toEuclideanLin (P z)).singularValues 0
  have sq (z : ℂ) : (f z) ^ 2 = ‖Complex.I - z‖ ^ 2 + 4 := by
    have hs : P z * (P z)ᴴ = scalar ((Complex.normSq (Complex.I - z) : ℂ) + 4) := by
      apply Matrix.ext; intro i j; obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      simp [P, A, B, scalar, Matrix.mul_apply, Fintype.sum_sum_type, fromCols, conjTranspose_apply,
        Matrix.sub_apply, Complex.normSq_apply, Complex.ext_iff]; constructor <;> ring
    have h := l2_opNorm_conjTranspose_mul_self (P z)ᴴ
    rw [conjTranspose_conjTranspose, hs, l2_opNorm_conjTranspose] at h
    have hf : f z = ‖P z‖ := (opNorm_eq_singularValues_zero (toEuclideanLin (P z))).symm
    rw [hf, pow_two, ← h, scalar, norm_smul, norm_one, mul_one]
    rw [← Complex.ofReal_ofNat (n := 4), ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (Complex.normSq_nonneg _) (by norm_num)), Complex.normSq_eq_norm_sq]
  obtain ⟨z, hm, he, _⟩ := eising_distance_to_uncontrollability (by decide : 0 < 1) A B
  have hz : f z ≤ f Complex.I := hm.2 ⟨_, rfl⟩
  have hn (w : ℂ) : 0 ≤ f w := (toEuclideanLin (P w)).singularValues_nonneg _
  have h0 := sq Complex.I
  rw [sub_self, norm_zero] at h0
  have hf : f z = 2 := by nlinarith [sq z, sq_nonneg ‖Complex.I - z‖, hn z, hn Complex.I]
  change IsLeast _ (f z) at he
  rwa [hf] at he

-- With no input coordinates, the reachability matrix has no columns. Zero perturbation
-- already suffices for any positive state dimension, so the minimum singular value is zero.
example {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ z : ℂ, (toEuclideanLin (fromCols (A - z • 1) (0 : Matrix (Fin n) (Fin 0) ℂ))).singularValues
      (n - 1) = 0 := by
  let B : Matrix (Fin n) (Fin 0) ℂ := 0
  obtain ⟨z, _, he, _⟩ := eising_distance_to_uncontrollability hn A B
  let P := fromCols (A - z • 1) B
  change IsLeast _ ((toEuclideanLin P).singularValues (n - 1)) at he
  refine ⟨z, ?_⟩
  change (toEuclideanLin P).singularValues (n - 1) = 0
  apply le_antisymm (he.2 ?_) ((toEuclideanLin P).singularValues_nonneg (n - 1))
  refine ⟨0, 0, ?_, by simp⟩
  have hz : reachabilityMatrix (A + 0) (B + 0) n = 0 := Subsingleton.elim _ _
  rw [hz, rank_zero]; exact hn.ne

end DistanceToUncontrollabilityTest
