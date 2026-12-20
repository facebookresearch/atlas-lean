/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SupportedNilpotentJacobianBound
import MathlibExt.LinearAlgebra.Matrix.RouthHurwitzFinThree
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Equality cases for the supported nilpotent-Jacobian bound -/

namespace SupportedBoundTest

open Matrix Polynomial
open scoped Matrix.Norms.Elementwise

private abbrev M := Matrix (Fin 2) (Fin 2) ℝ
private def base : M := !![1, 1; -1, -1]
private lemma nonzero (i j : Fin 2) : base i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [base]

private lemma sq_zero : base ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [base, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def coeff (A : M) (i : Fin 2) := A.charpoly.coeff i
private lemma coeff_formula (A : M) (i : Fin 2) :
    coeff A i = ![A 0 0 * A 1 1 - A 0 1 * A 1 0, -(A 0 0 + A 1 1)] i := by
  fin_cases i <;> simp [coeff, Matrix.charpoly_fin_two, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, Matrix.det_fin_two, Matrix.trace_fin_two]

private lemma onto_base (y : Fin 2 → ℝ) :
    ∃ H : M, (∀ i j, base i j = 0 → H i j = 0) ∧ fderiv ℝ coeff base H = y := by
  let H : M := !![-y 1, y 0 - y 1; 0, 0]
  refine ⟨H, fun i j h ↦ ((nonzero i j) h).elim, ?_⟩
  have hdentry (i j : Fin 2) : DifferentiableAt ℝ (fun A : M ↦ A i j) base := by
    change DifferentiableAt ℝ (fun A : Fin 2 → Fin 2 → ℝ ↦ A i j) base
    fun_prop
  have hd : DifferentiableAt ℝ coeff base := by
    apply differentiableAt_pi.mpr
    intro i
    simp_rw [coeff_formula]
    fin_cases i
    · exact ((hdentry 0 0).mul (hdentry 1 1)).sub ((hdentry 0 1).mul (hdentry 1 0))
    · exact ((hdentry 0 0).add (hdentry 1 1)).neg
  let curve := fun s : ℝ ↦ base + s • H
  have ht : HasDerivAt curve H 0 := by
    apply hasDerivAt_pi.mpr; intro i; apply hasDerivAt_pi.mpr; intro j
    change HasDerivAt (fun s : ℝ ↦ base i j + s * H i j) (H i j) 0
    simpa only [id_eq, one_mul] using (((hasDerivAt_id (0 : ℝ)).mul_const (H i j)).const_add _)
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp [curve])
  have he : coeff ∘ curve = fun s : ℝ ↦ s • y := by
    funext s i
    simp only [Function.comp_apply, coeff_formula, curve]
    fin_cases i <;> simp [base, H]
    ring
  rw [he] at h
  have hlin : HasDerivAt (fun s : ℝ ↦ s • y) y 0 := by
    apply hasDerivAt_pi.mpr; intro i
    change HasDerivAt (fun s : ℝ ↦ s * y i) (y i) 0
    simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const (y i)
  exact h.unique hlin

private lemma count_base : Fintype.card {e : Fin 2 × Fin 2 // base e.1 e.2 ≠ 0} = 4 := by
  let e : {e : Fin 2 × Fin 2 // base e.1 e.2 ≠ 0} ≃ Fin 2 × Fin 2 :=
    Equiv.subtypeUnivEquiv fun e ↦ nonzero e.1 e.2
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

-- Two independent first-row variations already prescribe both coefficients. All four positions
-- are nonzero, so the theorem gives equality at the smallest allowed order.
example : 2 * 2 ≤ Fintype.card {e : Fin 2 × Fin 2 // base e.1 e.2 ≠ 0} ∧
    Fintype.card {e : Fin 2 × Fin 2 // base e.1 e.2 ≠ 0} = 2 * 2 := by
  exact ⟨Matrix.two_mul_le_card_support_of_surjective_nilpotent_jacobian (by norm_num) base
    ⟨2, sq_zero⟩ (.of_forall_ne_zero fun i j _ ↦ nonzero i j) onto_base, count_base⟩

end SupportedBoundTest

namespace SharpThree

open scoped Matrix.Norms.Elementwise

private abbrev M := Matrix (Fin 3) (Fin 3) ℝ
private def N : M := !![2, 1, 0; -2, 0, 1; 0, -2, -2]

private lemma hN : IsNilpotent N := by
  refine ⟨3, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [N, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

private lemma hirr : MetaMathlibExt.Matrix.IsSupportIrreducible N := by
  let reach := Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ N i j ≠ 0)
  have toMiddle (i : Fin 3) : reach i 1 := by
    fin_cases i <;> first | exact .refl | exact .single (by norm_num [N])
  have fromMiddle (j : Fin 3) : reach 1 j := by
    fin_cases j <;> first | exact .refl | exact .single (by norm_num [N])
  exact fun i j ↦ (toMiddle i).trans (fromMiddle j)

private lemma card_support : Fintype.card {e : Fin 3 × Fin 3 // N e.1 e.2 ≠ 0} = 6 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three, N]

private noncomputable def coeff (A : M) (i : Fin 3) := A.charpoly.coeff i
private def direction (a b c : ℝ) : M := !![a, 0, 0; b, 0, 0; 0, c, 0]

private lemma coeff_differentiable : DifferentiableAt ℝ coeff N := by
  apply differentiableAt_pi.mpr
  intro i
  have h := Matrix.charpoly_coeff_fin_three (R := ℝ)
  fin_cases i
  · simp only [coeff, Fin.isValue, fun A ↦ (h A).2.2, Matrix.det_fin_three]
    fun_prop
  · simp only [coeff, Fin.isValue, fun A ↦ (h A).2.1]
    fun_prop
  · simp only [coeff, Fin.isValue, fun A ↦ (h A).1, Matrix.trace_fin_three]
    fun_prop

/-- The coefficient Jacobian restricted to the entries `(0,0)`, `(1,0)`, `(2,1)`. -/
private lemma restriction (a b c : ℝ) :
    fderiv ℝ coeff N (direction a b c) = ![-2 * a - 2 * b + 2 * c, -2 * a - b - c, -a] := by
  let D := direction a b c
  let γ (t : ℝ) := N + t • D
  have hγ : HasDerivAt γ D 0 := by
    apply hasDerivAt_pi.mpr; intro i
    apply hasDerivAt_pi.mpr; intro j
    exact (hasDerivAt_mul_const (D i j)).const_add (N i j)
  have h := coeff_differentiable.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp [γ])
  -- Only the constant coefficient has a quadratic remainder.
  have expansion : coeff ∘ γ = fun t : ℝ ↦
      ![t * (-2 * a - 2 * b + 2 * c) + t ^ 2 * (a * c), t * (-2 * a - b - c), t * (-a)] := by
    funext t i
    obtain ⟨h₂, h₁, h₀⟩ := Matrix.charpoly_coeff_fin_three (γ t)
    fin_cases i <;> simp only [Function.comp_apply, coeff, Fin.isValue, h₀, h₁, h₂] <;>
      simp [γ, D, N, direction, Matrix.det_fin_three, Matrix.trace_fin_three] <;> ring
  rw [expansion] at h
  apply h.unique
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [Pi.add_def] using (hasDerivAt_mul_const (x := (0 : ℝ)) (-2 * a - 2 * b + 2 * c)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (a * c))
  · exact hasDerivAt_mul_const _
  · exact hasDerivAt_mul_const _

private lemma hsur (y : Fin 3 → ℝ) : ∃ H : M, (∀ i j, N i j = 0 → H i j = 0) ∧
    fderiv ℝ (fun A : M ↦ fun i : Fin 3 ↦ A.charpoly.coeff i) N H = y := by
  let a := -y 2
  let b := (6 * y 2 - 2 * y 1 - y 0) / 4
  let c := (2 * y 2 - 2 * y 1 + y 0) / 4
  refine ⟨direction a b c, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [N, direction]
  · change fderiv ℝ coeff N (direction a b c) = y
    rw [restriction]
    funext i
    fin_cases i <;> simp [a, b, c] <;> ring

-- The three varying entries lie in the six-entry support; no formerly zero entry is varied.
example : 2 * 3 ≤ 6 := by
  simpa only [card_support] using
    Matrix.two_mul_le_card_support_of_surjective_nilpotent_jacobian (by norm_num) N hN hirr hsur

end SharpThree
