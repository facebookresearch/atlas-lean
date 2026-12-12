/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.DengueAdjointGradient
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Concrete dengue adjoint gradient

An affine forward trajectory on the positive horizon `[0, 2]` has one timing parameter and one
substate per mosquito stage. All reproduction-number factors are positive. The backward
adjoint gives the nonzero objective derivative `2`; restricting to a parameter line gives the
same ordinary derivative.

Source: A. Vajdi, L. W. Cohnstaedt, C. M. Scoglio and H. Shakeri,
"Optimal scheduling of dengue vector control", arXiv (2026), Section 2 and Appendix,
Theorem A.1, https://doi.org/10.48550/arXiv.2605.12441; published in
Journal of Theoretical Biology 637 (2027), 112617,
https://doi.org/10.1016/j.jtbi.2026.112617.
-/

@[expose] public section

open Set MeasureTheory

namespace DomainsTest.Biology.DengueAdjointGradient

private abbrev State := (Fin 4 × Fin 1) → ℝ
private abbrev Param := Fin 1 → ℝ

private noncomputable def adult : State →L[ℝ] ℝ := ContinuousLinearMap.proj (3, 0)

private noncomputable def timing : Param →L[ℝ] ℝ := ContinuousLinearMap.proj 0

private noncomputable def injection : Param →L[ℝ] State :=
  ContinuousLinearMap.pi fun _ => timing

private noncomputable def state (q : Param) (t : ℝ) : State :=
  (fun _ => 1) + t • injection q

private noncomputable def velocity (q : Param) (_t : ℝ) : State := injection q

private noncomputable def residual (_y w : State) (q : Param) (_t : ℝ) : State :=
  w - injection q

private noncomputable def adjoint (t : ℝ) : State →L[ℝ] ℝ := (t - 2) • adult

private theorem state_fderiv (q : Param) (t : ℝ) :
    fderiv ℝ (fun r => state r t) q = t • injection := by
  exact ((t • injection).hasFDerivAt.const_add (fun _ => 1)).fderiv

private theorem residual_parameter_fderiv (y w : State) (q : Param) (t : ℝ) :
    fderiv ℝ (fun r => residual y w r t) q = -injection := by
  exact (injection.hasFDerivAt.neg.const_add w).fderiv

private theorem adjoint_deriv (t : ℝ) : deriv adjoint t = adult := by
  change deriv (fun s : ℝ => (s - 2) • adult) t = adult
  simpa only [one_smul, id_eq] using
    (((hasDerivAt_id t).sub_const 2).smul_const adult).deriv

private theorem injection_adult : adult.comp injection = timing := by
  ext q
  simp [adult, injection, timing]

private theorem gradient_integrand (t : ℝ) :
    (adjoint t).comp
      (fderiv ℝ (fun q => residual (state (fun _ => 2) t)
        (velocity (fun _ => 2) t) q t) (fun _ => 2)) = (2 - t) • timing := by
  rw [residual_parameter_fderiv]
  ext q
  simp [adjoint, injection_adult]
  ring

private theorem concrete_gradient :
    HasFDerivAt (fun q : Param => ∫ t in 0..2, adult (state q t))
      ((2 : ℝ) • timing) (fun _ => 2) := by
  have hgrad : IntervalIntegrable (fun t => (adjoint t).comp
      (fderiv ℝ (fun q => residual (state (fun _ => 2) t)
        (velocity (fun _ => 2) t) q t) (fun _ => 2))) volume 0 2 := by
    simp_rw [gradient_integrand]
    exact (by fun_prop : Continuous (fun t : ℝ => (2 - t) • timing)).intervalIntegrable 0 2
  have hmain := Domains.Biology.dengue_adjoint_gradient
    1 1 2 (by norm_num) (fun _ => 2) univ isOpen_univ (mem_univ _)
    1 (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun y _ => adult y) ?_ ?_ ?_ ?_ residual ?_ state velocity ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun _ => 1) (fun _ => 0) ?_ rfl
    (fun _ => ContinuousLinearMap.id ℝ State) ?_ ?_ ?_ ?_
    adjoint ?_ ?_ ?_ ?_ ?_ hgrad
  · have hi : (∫ t in (0 : ℝ)..2, (2 - t)) = 2 := by
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (2 : ℝ))
        (g := fun t : ℝ => t) intervalIntegrable_const
        (continuous_id.intervalIntegrable 0 2)]
      norm_num
    simpa only [gradient_integrand, intervalIntegral.integral_smul_const, hi] using hmain
  · intro y t
    simp [adult]
    ring
  · intro t ht
    exact adult.contDiff
  · exact (adult.continuous.comp continuous_fst).continuousOn
  · simp only [ContinuousLinearMap.fderiv]
    exact continuousOn_const
  · intro t ht
    dsimp [residual]
    fun_prop
  · dsimp [state]
    fun_prop
  · intro q hq t ht
    exact ((t • injection).differentiable.const_add (fun _ => 1)) q
  · simp only [state_fderiv]
    fun_prop
  · intro t ht
    exact injection.differentiable (fun _ => 2)
  · simp only [velocity, ContinuousLinearMap.fderiv]
    exact continuousOn_const
  · intro q hq t ht
    change HasDerivAt (fun s => (fun _ => 1) + s • injection q) (injection q) t
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const (injection q)).const_add
      (fun _ => 1)
  · intro dp t ht
    simpa only [state_fderiv, velocity, ContinuousLinearMap.fderiv,
      smul_apply, one_smul, id_eq] using (hasDerivAt_id t).smul_const (injection dp)
  · intro q hq t ht
    simp [residual, velocity]
  · intro q hq
    simp [state]
  · intro t ht
    simpa [residual] using
      ((hasFDerivAt_id (𝕜 := ℝ) (velocity (fun _ => 2) t)).sub_const
        (injection (fun _ => 2))).fderiv.symm
  · exact continuousOn_const
  · intro t ht
    rw [deriv_const]
    exact hasDerivAt_const t (ContinuousLinearMap.id ℝ State)
  · rw [deriv_const']
    exact continuousOn_const
  · change ContinuousOn (fun t : ℝ => (t - 2) • adult) (Icc 0 2)
    fun_prop
  · intro t ht
    rw [adjoint_deriv]
    change HasDerivAt (fun s : ℝ => (s - 2) • adult) adult t
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).sub_const 2).smul_const adult
  · have hd : deriv adjoint = (fun _ => adult) := funext adjoint_deriv
    rw [hd]
    exact continuousOn_const
  · intro t ht
    have hy : fderiv ℝ (fun y => residual y (velocity (fun _ => 2) t)
        (fun _ => 2) t) (state (fun _ => 2) t) = 0 :=
      (hasFDerivAt_const (𝕜 := ℝ)
        (velocity (fun _ => 2) t - injection (fun _ => 2)) (state (fun _ => 2) t)).fderiv
    rw [adjoint_deriv, deriv_const, hy, ContinuousLinearMap.fderiv]
    simp
  · simp [adjoint]

example : HasDerivAt
    (fun s : ℝ => ∫ t in 0..2, adult (state (fun _ => 2 + s) t)) 2 0 := by
  have hline : HasDerivAt (fun s : ℝ => (fun _ : Fin 1 => 2) + s • (fun _ => 1))
      (fun _ => 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fun _ : Fin 1 => (1 : ℝ))).const_add
      (fun _ : Fin 1 => (2 : ℝ))
  have hf : HasFDerivAt (fun q : Param => ∫ t in 0..2, adult (state q t))
      ((2 : ℝ) • timing) ((fun _ => 2) + (0 : ℝ) • (fun _ => 1)) := by
    simpa only [zero_smul, add_zero] using concrete_gradient
  have h := hf.comp_hasDerivAt 0 hline
  have he : (fun s : ℝ => (fun _ : Fin 1 => (2 : ℝ)) + s • (fun _ => 1)) =
      (fun s => fun _ => 2 + s) := by
    funext s i
    simp
  simpa only [Function.comp_def, he, smul_apply, timing,
    ContinuousLinearMap.proj_apply, Pi.one_apply, smul_eq_mul, mul_one] using h

end DomainsTest.Biology.DengueAdjointGradient
