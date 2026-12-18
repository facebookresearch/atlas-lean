/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.NilpotentJacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # A rank-three nilpotent Jacobian with both retained and filled zeros -/

namespace NilpotentJacobianTest

open Matrix Polynomial
open scoped Matrix.Norms.Elementwise

private abbrev M := Matrix (Fin 3) (Fin 3) ℝ
private def family (u v w : ℝ) : M := !![2 + u, 1, 0; -2 + v, 0, 1; 0, -2 + w, -2]
private abbrev A := family 0 0 0
private noncomputable abbrev coefs (N : M) := fun k : Fin 3 => N.charpoly.coeff k

private lemma charpoly_family (u v w : ℝ) :
    (family u v w).charpoly = X ^ 3 + C (-u) * X ^ 2 + C (-2 * u - v - w) * X +
      C (-2 * v - 2 * u + 2 * w + u * w) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  norm_num [Matrix.charmatrix_apply, Matrix.diagonal_apply, family, map_add, map_sub, map_mul,
    Polynomial.C_ofNat]
  ring

private lemma coefs_family (u v w : ℝ) :
    coefs (family u v w) = ![-2 * v - 2 * u + 2 * w + u * w, -2 * u - v - w, -u] := by
  funext k
  fin_cases k <;>
    norm_num [coefs, charpoly_family, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow]

private lemma jacobian (y : Fin 3 → ℝ) : ∃ H : M,
    (∀ i j, A i j = 0 → H i j = 0) ∧ fderiv ℝ coefs A H = y := by
  -- Solve the three first-order coefficient equations; the only remaining error is quadratic.
  let u := -y 2
  let v := (-y 1 - 2 * u - (y 0 + 2 * u) / 2) / 2
  let w := (-y 1 - 2 * u + (y 0 + 2 * u) / 2) / 2
  let H : M := !![u, 0, 0; v, 0, 0; 0, w, 0]
  refine ⟨H, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A, family, H]
  have hdiff : DifferentiableAt ℝ coefs A := by
    suffices h : ContDiff ℝ 1 coefs from (h.differentiable (by decide)).differentiableAt
    apply contDiff_pi.mpr
    intro i
    have e (N : M) : N.charpoly.coeff i = (-1 : ℝ) ^ (3 - (i : ℕ)) *
        ∑ s ∈ Finset.univ.powersetCard (3 - (i : ℕ)),
          (N.submatrix (Subtype.val : s → Fin 3) Subtype.val).det := by
      simpa only [Fintype.card_fin, Nat.sub_sub_self i.isLt.le] using
        N.charpoly_coeff_eq_sum_minors (3 - (i : ℕ)) (by simp)
    simp only [coefs, e, Matrix.det_apply, Matrix.submatrix_apply]
    fun_prop
  let g := fun t : ℝ => A + t • H
  have hg : HasDerivAt g H 0 := by
    exact (((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add A).congr_deriv (one_smul ℝ H)
  have hchain : HasDerivAt (coefs ∘ g) (fderiv ℝ coefs A H) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by simp [g])
  have hcurve (t : ℝ) : g t = family (t*u) (t*v) (t*w) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g, A, H, family]
  have hgg (t : ℝ) : (coefs ∘ g) t = ![t * y 0 + t ^ 2 * (u * w), t * y 1, t * y 2] := by
    rw [Function.comp_apply, hcurve]
    calc
      coefs (family (t * u) (t * v) (t * w)) = _ := coefs_family _ _ _
      _ = _ := by ext k; fin_cases k <;> simp [u, v, w] <;> ring
  have hact : HasDerivAt (coefs ∘ g) y 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simp only [hgg]
    have ht := hasDerivAt_id' (0 : ℝ)
    fin_cases i
    · exact ((ht.mul_const (y 0)).add ((ht.pow 2).mul_const (u * w))).congr_deriv (by norm_num)
    · exact (ht.mul_const (y 1)).congr_deriv (one_mul _)
    · exact (ht.mul_const (y 2)).congr_deriv (one_mul _)
  exact hchain.unique hact

private lemma nilpotent_A : IsNilpotent A := by
  refine ⟨3, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [A, family, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

-- First retain all three zero entries of the order-three Tyaglov pattern.
example (p : ℝ[X]) (hp : p.Monic) (hd : p.natDegree = 3) : ∃ B : M,
    (∀ i j, SignType.sign (B i j) = SignType.sign (A i j)) ∧ B.charpoly = p :=
  exists_charpoly_sign_superpattern_of_nilpotent_jacobian A nilpotent_A jacobian _
    (fun _ _ _ => rfl) p hp hd

-- Now fill its upper right zero positively; the center and lower left entries must stay zero.
example (p : ℝ[X]) (hp : p.Monic) (hd : p.natDegree = 3) : ∃ B : M,
    (∀ i j, SignType.sign (B i j) = if i = 0 ∧ j = 2 then 1 else SignType.sign (A i j)) ∧
    B.charpoly = p := by
  apply exists_charpoly_sign_superpattern_of_nilpotent_jacobian A nilpotent_A jacobian _ _ p hp hd
  intro i j h
  split_ifs with hij
  · obtain ⟨rfl, rfl⟩ := hij
    exact (h (by norm_num [A, family])).elim
  · rfl

end NilpotentJacobianTest
