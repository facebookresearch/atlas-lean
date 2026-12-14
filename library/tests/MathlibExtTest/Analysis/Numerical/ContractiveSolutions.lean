/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.ContractiveSolutions
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open MathlibExt.Analysis.Numerical
open Set

-- Two moving paths may be contractive without either path being constant.
example : AreContractive 3 (fun t : ℝ ↦ t + 2) (fun t : ℝ ↦ t) := by
  intro s _ t _ _
  have h (x : ℝ) : x + 2 - x = 2 := by ring
  change ‖t + 2 - t‖ ≤ ‖s + 2 - s‖
  rw [h t, h s]

-- The same pair grows before time 3 but is constant on the closed half-line starting at 3.
example : AreContractive 3 (fun t : ℝ ↦ min t 3) (fun _ ↦ (0 : ℝ)) := by
  intro s hs t ht _
  change ‖min t 3 - 0‖ ≤ ‖min s 3 - 0‖
  rw [min_eq_right (show (3 : ℝ) ≤ t from ht), min_eq_right (show (3 : ℝ) ≤ s from hs)]

example : ¬ AreContractive 2 (fun t : ℝ ↦ min t 3) (fun _ ↦ (0 : ℝ)) := by
  intro h
  have hd := h (a := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num)
  norm_num [min_def] at hd

-- The distance never exceeds its initial value 1, but it increases from 0 to 1
-- between times 4 and 5, so the solutions are not contractive.
example : ¬ AreContractive 3 (fun t : ℝ ↦ min |t - 4| 1) (fun _ ↦ (0 : ℝ)) := by
  intro h
  have hd := h (a := 4) (b := 5) (by norm_num) (by norm_num) (by norm_num)
  norm_num [min_def] at hd

private noncomputable def decay (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 1) := Real.exp (-t) • z

private theorem decay_deriv (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    HasDerivAt (decay z)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 1) (-(1 : Matrix (Fin 1) (Fin 1) ℝ))
        (decay z t)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
  change HasDerivAt (fun s : ℝ ↦ Real.exp (-s) • z) _ t
  have hval :
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 1) (-(1 : Matrix (Fin 1) (Fin 1) ℝ))
        (decay z t) = (-Real.exp (-t)) • z := by
    simp [decay, neg_smul]
  rw [hval]
  exact hd.smul_const z

private theorem eigenvalue_neg_identity {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      ((-(1 : Matrix (Fin 1) (Fin 1) ℝ)).map (algebraMap ℝ ℂ)).toEuclideanLin μ) :
    μ.re ≤ -1 := by
  have hmat : (-(1 : Matrix (Fin 1) (Fin 1) ℝ)).map (algebraMap ℝ ℂ) = -1 := by
    ext i j
    have h : i = j := Subsingleton.elim _ _
    subst j
    simp
  obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
  obtain ⟨h, hne⟩ := Module.End.hasEigenvector_iff.mp hz
  have heq := Module.End.mem_eigenspace_iff.mp h
  rw [hmat, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at heq
  have hneg : -z = μ • z := by simpa using heq
  have hsum : (μ + 1) • z = 0 := by rw [add_smul, one_smul, ← hneg, neg_add_cancel]
  have hzero := (smul_eq_zero.mp hsum).resolve_right hne
  have hval : μ = -1 := by calc
    μ = (μ + 1) - 1 := by ring
    _ = -1 := by rw [hzero, zero_sub]
  simp [hval]

-- The actual spectral-rate estimate applies to independently initialized decays,
-- and starts at any time at least the initial time (not just at time zero).
example (u₀ v₀ : EuclideanSpace ℝ (Fin 1)) :
    ‖decay u₀ 5 - decay v₀ 5‖ ≤ Real.exp (-1) * ‖decay u₀ 4 - decay v₀ 4‖ := by
  have hA : IsStarNormal (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) := ⟨by
    change star (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) * (-1) = (-1) * star (-1)
    simp⟩
  have h := norm_sub_le_exp_of_isStarNormal (t₀ := 3) (t₁ := 4) (t₂ := 5) (β := -1) hA
    (fun _ hμ ↦ eigenvalue_neg_identity hμ)
    (fun t _ ↦ (decay_deriv u₀ t).hasDerivWithinAt)
    (fun t _ ↦ (decay_deriv v₀ t).hasDerivWithinAt) (by norm_num) (by norm_num)
  norm_num at h
  exact h

-- A normal, nonsymmetric matrix at the boundary where eigenvalue real parts are zero.
private def rotation : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

private theorem rotation_normal : IsStarNormal rotation := ⟨by
  change star rotation * rotation = rotation * star rotation
  rw [Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation, Matrix.mul_apply, Fin.sum_univ_two]⟩

private theorem rotation_eigenvalue_re {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (rotation.map (algebraMap ℝ ℂ)).toEuclideanLin μ) :
    μ.re ≤ 0 := by
  obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
  obtain ⟨hm, hne⟩ := Module.End.hasEigenvector_iff.mp hz
  have he := Module.End.mem_eigenspace_iff.mp hm
  have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) he
  have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) he
  simp [rotation, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hp : (μ * μ + 1) * z 1 = 0 := by linear_combination -h0 - μ * h1
  have hz1 : z 1 ≠ 0 := by
    intro h1z
    have h0z : z 0 = 0 := by rw [h1, h1z, mul_zero]
    apply hne
    ext i
    fin_cases i
    · exact h0z
    · exact h1z
  have hsq : μ * μ = -1 := by
    have hzero := (mul_eq_zero.mp hp).resolve_right hz1
    linear_combination hzero
  have hre := congrArg Complex.re hsq
  have him := congrArg Complex.im hsq
  simp [Complex.mul_re, Complex.mul_im] at hre him
  nlinarith [sq_nonneg μ.re, sq_nonneg μ.im]

private noncomputable def circle (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos t • EuclideanSpace.single 0 1 + Real.sin t • EuclideanSpace.single 1 1

private theorem circle_deriv (t : ℝ) :
    HasDerivAt circle (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) rotation (circle t)) t := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have h := ((Real.hasDerivAt_cos t).smul_const e₀).add ((Real.hasDerivAt_sin t).smul_const e₁)
  convert h using 1
  · funext s
    rfl
  · refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [circle, rotation, e₀, e₁, Matrix.mulVec, dotProduct]

example : AreContractive 0 circle (fun _ ↦ 0) :=
  areContractive_of_isStarNormal rotation_normal (fun _ hμ ↦ rotation_eigenvalue_re hμ)
    (fun t _ ↦ (circle_deriv t).hasDerivWithinAt)
    (fun t _ ↦ by simpa using (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))).hasDerivWithinAt)

-- The time-dependent field of `y' = -x² y` is dissipative from any time, though no single
-- matrix gives it, and its solutions `exp (-x³ / 3) z` are contractive.
private noncomputable def cubicDecay (z : EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    EuclideanSpace ℝ (Fin 1) := Real.exp (-(x ^ 3 / 3)) • z

private theorem cubicDecay_deriv (z : EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    HasDerivAt (cubicDecay z) (-(x ^ 2) • cubicDecay z x) x := by
  have h₁ : HasDerivAt (fun s : ℝ ↦ -(s ^ 3 / 3)) (-(x ^ 2)) x :=
    ((hasDerivAt_pow 3 x).div_const 3).neg.congr_deriv (by norm_num)
  have hd := ((Real.hasDerivAt_exp _).comp x h₁).smul_const z
  exact hd.congr_deriv (by rw [cubicDecay, smul_smul, mul_comm])

private theorem isDissipativeSystem_neg_sq_smul (x₀ : ℝ) :
    IsDissipativeSystem x₀ (fun x (y : EuclideanSpace ℝ (Fin 1)) ↦ -(x ^ 2) • y) := by
  intro x _ u v
  rw [← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (sq_nonneg _)

example (z w : EuclideanSpace ℝ (Fin 1)) (x₀ : ℝ) :
    AreContractive x₀ (cubicDecay z) (cubicDecay w) :=
  areContractive_of_isDissipativeSystem (isDissipativeSystem_neg_sq_smul x₀)
    (fun x _ ↦ (cubicDecay_deriv z x).hasDerivWithinAt)
    (fun x _ ↦ (cubicDecay_deriv w x).hasDerivWithinAt)
