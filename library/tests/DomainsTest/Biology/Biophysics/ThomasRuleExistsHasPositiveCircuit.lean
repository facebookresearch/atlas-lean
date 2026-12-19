/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.ThomasRuleExistsHasPositiveCircuit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Tests for Thomas' rule

Corollary checks for
`WantedExt.Biology.Biophysics.ThomasRuleWanted.exists_hasPositiveCircuit` on the non-degenerate
one-dimensional map `x ↦ x^2 - 1`, which has the two nondegenerate zeros `x = ±1`: with
`I = ∅` some Jacobian entry is positive, and with `I = {0}` some Jacobian entry is negative.
A two-dimensional instance covers a nontrivial permutation `σ`.

## Main results

* `DomainsTest.Biology.Biophysics.ThomasRuleExistsHasPositiveCircuit.Ftest`: the test map
  `x ↦ x₀² - 1`.
* `DomainsTest.Biology.Biophysics.ThomasRuleExistsHasPositiveCircuit.ptA`: the zero `x = -1`.
* `DomainsTest.Biology.Biophysics.ThomasRuleExistsHasPositiveCircuit.ptB`: the zero `x = 1`.
* `DomainsTest.Biology.Biophysics.ThomasRuleExistsHasPositiveCircuit.exists_pos_jacobian_empty`:
  Thomas' rule for `I = ∅`.
* `DomainsTest.Biology.Biophysics.ThomasRuleExistsHasPositiveCircuit.exists_neg_jacobian_singleton`:
  Thomas' rule for `I = {0}`.
* `DomainsTest.Biology.Biophysics.ThomasRuleExistsHasPositiveCircuit.F2test`: the two-dimensional
  test map.
* `DomainsTest.Biology.Biophysics.ThomasRuleExistsHasPositiveCircuit.pt2A`: the zero `(-1, -1)`.
* `DomainsTest.Biology.Biophysics.ThomasRuleExistsHasPositiveCircuit.pt2B`: the zero `(1, 1)`.
* `DomainsTest.Biology.Biophysics.ThomasRuleExistsHasPositiveCircuit.exists_hasPositiveCircuit_swap`:
  Thomas' rule for `σ` the transposition.
-/

namespace DomainsTest.Biology.Biophysics.ThomasRuleExistsHasPositiveCircuit

open scoped BigOperators
open WantedExt.Biology.Biophysics.ThomasRuleWanted

/-- The test map `x ↦ x₀² - 1` (constant in the target index), with nondegenerate zeros `±1`. -/
def Ftest : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ => (x 0) ^ 2 - 1

/-- The zero `x = -1`. -/
def ptA : Fin 1 → ℝ := fun _ => -1

/-- The zero `x = 1`. -/
def ptB : Fin 1 → ℝ := fun _ => 1

/-- The derivative of the test map. -/
private theorem Ftest_hasFDerivAt (x : Fin 1 → ℝ) :
    HasFDerivAt Ftest
      (ContinuousLinearMap.pi (fun _ : Fin 1 =>
        (ContinuousLinearMap.toSpanSingleton ℝ (2 * x 0)).comp
          ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ)))) x := by
  have hcomp : ∀ i : Fin 1, HasFDerivAt (fun x : Fin 1 → ℝ => (x 0) ^ 2 - 1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (2 * x 0)).comp
        ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ))) x := by
    intro i
    have h1 : HasFDerivAt (fun x : Fin 1 → ℝ => x 0)
        ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ)) x :=
      hasFDerivAt_apply 0 x
    have hg : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * x 0) (x 0) := by
      have h2 := (hasDerivAt_pow 2 (x 0)).sub (hasDerivAt_const (x 0) (1 : ℝ))
      have hfun : ((fun x : ℝ => x ^ 2) - (fun _ : ℝ => (1 : ℝ)))
          = fun t : ℝ => t ^ 2 - 1 := rfl
      rw [hfun] at h2
      have hder : (2 : ℝ) * x 0 = ((2 : ℕ) : ℝ) * x 0 ^ (2 - 1) - 0 := by norm_num
      rw [hder]
      exact h2
    have h3 := HasFDerivAt.comp x hg.hasFDerivAt h1
    exact h3
  have hmain := hasFDerivAt_pi.mpr hcomp
  exact hmain

/-- The test map is differentiable everywhere. -/
private theorem Ftest_diff_all (x : Fin 1 → ℝ)
    (_ : x ∈ Set.univ.pi (fun _ : Fin 1 => Set.univ)) : DifferentiableAt ℝ Ftest x :=
  (Ftest_hasFDerivAt x).differentiableAt

/-- The Jacobian of the test map is `2 * x 0`. -/
private theorem Ftest_jacobian (x : Fin 1 → ℝ) : jacobian Ftest x 0 0 = 2 * x 0 := by
  have hfd : fderiv ℝ Ftest x
      = ContinuousLinearMap.pi (fun _ : Fin 1 =>
        (ContinuousLinearMap.toSpanSingleton ℝ (2 * x 0)).comp
          ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ))) :=
    (Ftest_hasFDerivAt x).fderiv
  simp only [jacobian, hfd, ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
    ContinuousLinearMap.toSpanSingleton_apply_one]

/-- The zero `ptA` lies in the domain. -/
private theorem ptA_mem : ptA ∈ Set.univ.pi (fun _ : Fin 1 => Set.univ) := by simp

/-- The zero `ptB` lies in the domain. -/
private theorem ptB_mem : ptB ∈ Set.univ.pi (fun _ : Fin 1 => Set.univ) := by simp

/-- The two zeros differ. -/
private theorem ptA_ne_ptB : ptA ≠ ptB := by
  intro h
  have h0 := congrFun h 0
  norm_num [ptA, ptB] at h0

/-- `ptA` is a zero of the test map. -/
private theorem Ftest_zero_A : Ftest ptA = 0 := by
  funext i
  norm_num [Ftest, ptA]

/-- `ptB` is a zero of the test map. -/
private theorem Ftest_zero_B : Ftest ptB = 0 := by
  funext i
  norm_num [Ftest, ptB]

/-- The Jacobian determinant at `ptA` is nonzero. -/
private theorem det_ne_A : (jacobian Ftest ptA).det ≠ 0 := by
  rw [Matrix.det_fin_one, Ftest_jacobian]
  change (2 : ℝ) * -1 ≠ 0
  norm_num

/-- The Jacobian determinant at `ptB` is nonzero. -/
private theorem det_ne_B : (jacobian Ftest ptB).det ≠ 0 := by
  rw [Matrix.det_fin_one, Ftest_jacobian]
  change (2 : ℝ) * 1 ≠ 0
  norm_num

/-- `ptA` is a nondegenerate zero. -/
private theorem nzA : IsNondegenerateZero Ftest ptA := ⟨Ftest_zero_A, det_ne_A⟩

/-- `ptB` is a nondegenerate zero. -/
private theorem nzB : IsNondegenerateZero Ftest ptB := ⟨Ftest_zero_B, det_ne_B⟩

/-- From a positive circuit in dimension one, the single entry is positive. -/
private theorem extract_pos {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : HasPositiveCircuit M) :
    0 < M 0 0 := by
  obtain ⟨k, v, hv, hlt⟩ := hM
  have hcard := Fintype.card_le_of_injective v hv
  simp only [Fintype.card_fin] at hcard
  have hk0 : k = 0 := by omega
  subst hk0
  change (0 : ℝ) < ∏ m : Fin 1, M (v (m + 1)) (v m) at hlt
  rw [Fin.prod_univ_one] at hlt
  change (0 : ℝ) < M (v ((0 : Fin 1) + 1)) (v 0) at hlt
  have h01 : (0 : Fin 1) + 1 = 0 := by decide
  rw [h01, Fin.eq_zero (v 0)] at hlt
  exact hlt

/-- The identity permutation fixes every index. -/
private theorem one_symm_apply (i : Fin 1) : ((1 : Equiv.Perm (Fin 1)).symm) i = i := rfl

/-- With `I = ∅`, some Jacobian entry is positive. -/
theorem exists_pos_jacobian_empty :
    ∃ x ∈ Set.univ.pi (fun _ : Fin 1 => Set.univ), 0 < jacobian Ftest x 0 0 := by
  obtain ⟨x, hx, hpos⟩ := exists_hasPositiveCircuit (fun _ : Fin 1 => Set.univ)
    (fun _ => isOpen_univ) (fun _ => Set.ordConnected_univ) Ftest_diff_all
    ptA_mem ptB_mem ptA_ne_ptB nzA nzB ∅ 1
  refine ⟨x, hx, ?_⟩
  have hEq : permRows (1 : Equiv.Perm (Fin 1)) (tauSign ∅ (jacobian Ftest x))
      = jacobian Ftest x := by
    funext i j
    simp [permRows, tauSign, one_symm_apply]
  rw [hEq] at hpos
  exact extract_pos hpos

/-- With `I = {0}`, some Jacobian entry is negative (the sign flip). -/
theorem exists_neg_jacobian_singleton :
    ∃ x ∈ Set.univ.pi (fun _ : Fin 1 => Set.univ), jacobian Ftest x 0 0 < 0 := by
  obtain ⟨x, hx, hpos⟩ := exists_hasPositiveCircuit (fun _ : Fin 1 => Set.univ)
    (fun _ => isOpen_univ) (fun _ => Set.ordConnected_univ) Ftest_diff_all
    ptA_mem ptB_mem ptA_ne_ptB nzA nzB {(0 : Fin 1)} 1
  refine ⟨x, hx, ?_⟩
  have hEq : permRows (1 : Equiv.Perm (Fin 1)) (tauSign {(0 : Fin 1)} (jacobian Ftest x))
      = tauSign {(0 : Fin 1)} (jacobian Ftest x) := by
    funext i j
    simp [permRows, one_symm_apply]
  rw [hEq] at hpos
  have h0 := extract_pos hpos
  simpa [tauSign] using h0

/-- The two-dimensional test map `(x₀² - 1, x₁² - 1)`. -/
def F2test : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i => (x i) ^ 2 - 1

/-- The zero `(-1, -1)`. -/
def pt2A : Fin 2 → ℝ := fun _ => -1

/-- The zero `(1, 1)`. -/
def pt2B : Fin 2 → ℝ := fun _ => 1

/-- The derivative of the two-dimensional test map. -/
private theorem F2test_hasFDerivAt (x : Fin 2 → ℝ) :
    HasFDerivAt F2test
      (ContinuousLinearMap.pi (fun i : Fin 2 =>
        (ContinuousLinearMap.toSpanSingleton ℝ (2 * x i)).comp
          ((ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ)))) x := by
  have hcomp : ∀ i : Fin 2, HasFDerivAt (fun x : Fin 2 → ℝ => (x i) ^ 2 - 1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (2 * x i)).comp
        ((ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ))) x := by
    intro i
    have h1 : HasFDerivAt (fun x : Fin 2 → ℝ => x i)
        ((ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ)) x :=
      hasFDerivAt_apply i x
    have hg : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * x i) (x i) := by
      have h2 := (hasDerivAt_pow 2 (x i)).sub (hasDerivAt_const (x i) (1 : ℝ))
      have hfun : ((fun x : ℝ => x ^ 2) - (fun _ : ℝ => (1 : ℝ)))
          = fun t : ℝ => t ^ 2 - 1 := rfl
      rw [hfun] at h2
      have hder : (2 : ℝ) * x i = ((2 : ℕ) : ℝ) * x i ^ (2 - 1) - 0 := by norm_num
      rw [hder]
      exact h2
    exact HasFDerivAt.comp x hg.hasFDerivAt h1
  exact hasFDerivAt_pi.mpr hcomp

/-- The two-dimensional test map is differentiable everywhere. -/
private theorem F2test_diff_all (x : Fin 2 → ℝ)
    (_ : x ∈ Set.univ.pi (fun _ : Fin 2 => Set.univ)) : DifferentiableAt ℝ F2test x :=
  (F2test_hasFDerivAt x).differentiableAt

/-- The entries of the two-dimensional test Jacobian. -/
private theorem F2test_jacobian (x : Fin 2 → ℝ) (i j : Fin 2) :
    jacobian F2test x i j = (2 * x i) * (Pi.single j (1 : ℝ) : Fin 2 → ℝ) i := by
  have hfd : fderiv ℝ F2test x
      = ContinuousLinearMap.pi (fun i : Fin 2 =>
        (ContinuousLinearMap.toSpanSingleton ℝ (2 * x i)).comp
          ((ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ))) :=
    (F2test_hasFDerivAt x).fderiv
  simp only [jacobian, hfd, ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

/-- The zero `pt2A` lies in the domain. -/
private theorem pt2A_mem : pt2A ∈ Set.univ.pi (fun _ : Fin 2 => Set.univ) := by simp

/-- The zero `pt2B` lies in the domain. -/
private theorem pt2B_mem : pt2B ∈ Set.univ.pi (fun _ : Fin 2 => Set.univ) := by simp

/-- The two zeros differ. -/
private theorem pt2A_ne_pt2B : pt2A ≠ pt2B := by
  intro h
  have h0 := congrFun h 0
  norm_num [pt2A, pt2B] at h0

/-- `pt2A` is a zero of the two-dimensional test map. -/
private theorem F2test_zero_A : F2test pt2A = 0 := by
  funext i
  norm_num [F2test, pt2A]

/-- `pt2B` is a zero of the two-dimensional test map. -/
private theorem F2test_zero_B : F2test pt2B = 0 := by
  funext i
  norm_num [F2test, pt2B]

/-- The Jacobian determinant at `pt2A` is nonzero. -/
private theorem det_ne_2A : (jacobian F2test pt2A).det ≠ 0 := by
  have e : ∀ i j : Fin 2, jacobian F2test pt2A i j
      = (2 * pt2A i) * (Pi.single j (1 : ℝ) : Fin 2 → ℝ) i := fun i j => F2test_jacobian pt2A i j
  have n01 : (0 : Fin 2) ≠ 1 := by decide
  have n10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.det_fin_two, e, Pi.single_eq_same, Pi.single_eq_of_ne n01,
    Pi.single_eq_of_ne n10, pt2A, mul_one, mul_zero]
  norm_num

/-- The Jacobian determinant at `pt2B` is nonzero. -/
private theorem det_ne_2B : (jacobian F2test pt2B).det ≠ 0 := by
  have e : ∀ i j : Fin 2, jacobian F2test pt2B i j
      = (2 * pt2B i) * (Pi.single j (1 : ℝ) : Fin 2 → ℝ) i := fun i j => F2test_jacobian pt2B i j
  have n01 : (0 : Fin 2) ≠ 1 := by decide
  have n10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.det_fin_two, e, Pi.single_eq_same, Pi.single_eq_of_ne n01,
    Pi.single_eq_of_ne n10, pt2B, mul_one, mul_zero]
  norm_num

/-- `pt2A` is a nondegenerate zero. -/
private theorem nz2A : IsNondegenerateZero F2test pt2A := ⟨F2test_zero_A, det_ne_2A⟩

/-- `pt2B` is a nondegenerate zero. -/
private theorem nz2B : IsNondegenerateZero F2test pt2B := ⟨F2test_zero_B, det_ne_2B⟩

/-- With `σ` the transposition of the two coordinates, the conjugated Jacobian has a positive
circuit somewhere. -/
theorem exists_hasPositiveCircuit_swap :
    ∃ x ∈ Set.univ.pi (fun _ : Fin 2 => Set.univ),
      HasPositiveCircuit
        (permRows (Equiv.swap 0 1) (tauSign ∅ (jacobian F2test x))) := by
  obtain ⟨x, hx, hpos⟩ := exists_hasPositiveCircuit (fun _ : Fin 2 => Set.univ)
    (fun _ => isOpen_univ) (fun _ => Set.ordConnected_univ) F2test_diff_all
    pt2A_mem pt2B_mem pt2A_ne_pt2B nz2A nz2B ∅ (Equiv.swap 0 1)
  exact ⟨x, hx, hpos⟩

end DomainsTest.Biology.Biophysics.ThomasRuleExistsHasPositiveCircuit
