/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Function.L2Space

namespace InformationTheory

open Real MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- **Optimal amplitude for one-bit Gaussian sign reconstruction.**
A centered real Gaussian has positive variance $v$. Record its sign and reconstruct by one
of two opposite numbers, using $a$ on the nonnegative half-line and $-a$ on the negative
half-line. The optimal amplitude is $m=\sqrt{2v/\pi}$. The mean squared distortion at every
real amplitude $a$ is $v(1-2/\pi)+(a-m)^2$, so $m$ is the unique optimum for this sign rule.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §24.1.3, Example 24.1, p. 480, gives the two optimal Gaussian sign
reconstruction levels and their minimum squared error. This formalization proves the distortion
identity for every real amplitude and hence uniqueness for the fixed sign rule.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_sign_quantization (v : ℝ≥0) (hv : 0 < v) :
    let μ := gaussianReal 0 v
    let m := √(2*(v:ℝ)/π)
    let D := fun a : ℝ => ∫ x, (x-(if 0 ≤ x then a else -a))^2 ∂μ
    (∫ x, |x| ∂μ) = m ∧ (∀ a, D a = v*(1-2/π)+(a-m)^2) ∧
      (∀ a, D m ≤ D a ∧ (D a = D m ↔ a=m)) := by
  intro μ m D
  have v0 : 0 < (v:ℝ) := hv
  let b := (2*(v:ℝ))⁻¹
  have b0 : 0 < b := inv_pos.mpr (by positivity)
  let c := (√(2*π*(v:ℝ)))⁻¹
  have c0 : 0 < c := inv_pos.mpr (sqrt_pos_of_pos (by positivity))
  have absval : (∫ x, |x| ∂μ) = m := by
    rw [integral_gaussianReal_eq_integral_smul hv.ne']
    have eq (x : ℝ) : gaussianPDFReal 0 v x • |x| = c*(|x| *exp (-b*|x|^2)) := by
      rw [gaussianPDFReal_def]; dsimp [c,b]; rw [sq_abs]; simp [div_eq_mul_inv]; ring
    simp_rw [eq]; rw [integral_const_mul,integral_comp_abs (f := fun x => x*exp (-b*x^2))]
    have mom := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (by norm_num) (by norm_num) b0
    norm_num [rpow_two] at mom; simp_rw [neg_mul] at ⊢; rw [mom,rpow_neg_one]; dsimp only [m]
    have hsq := sq_sqrt (by positivity : 0 ≤ 2*π*(v:ℝ))
    apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (by positivity)]; dsimp only [c,b]; field_simp; nlinarith
  have sec : (∫ x : ℝ, x^2 ∂μ) = v := by
    have e := variance_fun_id_gaussianReal (μ := (0:ℝ)) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at e; simpa using e
  have int2 : Integrable (fun x : ℝ => x^2) μ :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  have int1 : Integrable (fun x : ℝ => |x|) μ := by
    have h : MemLp id 1 μ := memLp_id_gaussianReal' 1 (by norm_num)
    simpa only [Real.norm_eq_abs,id_eq] using (memLp_one_iff_integrable.mp h).norm
  have opt a : D a = v*(1-2/π)+(a-m)^2 := by
    have row (x : ℝ) : (x-(if 0 ≤ x then a else -a))^2 = x^2-2*a*|x|+a^2 := by
      by_cases h : 0 ≤ x <;> simp [h,abs_of_nonneg,abs_of_neg,lt_of_not_ge] <;> ring
    have diff : Integrable (fun x : ℝ => x^2-2*a*|x|) μ := int2.sub (int1.const_mul _)
    dsimp only [D]; simp_rw [row]; rw [integral_add diff (integrable_const (a^2)),
      integral_sub int2 (int1.const_mul (2*a)),integral_const_mul,absval,sec,integral_const]
    simp only [probReal_univ,smul_eq_mul,one_mul]
    have hm : m^2=2*(v:ℝ)/π := sq_sqrt (by positivity)
    simp only [div_eq_mul_inv] at hm ⊢; nlinarith
  refine ⟨absval,opt,?_⟩; intro a; rw [opt,opt,sub_self,zero_pow (by decide : 2≠0),add_zero]
  exact ⟨le_add_of_nonneg_right (sq_nonneg _),
    by constructor <;> intro e <;> nlinarith [sq_nonneg (a-m)]⟩

end InformationTheory
