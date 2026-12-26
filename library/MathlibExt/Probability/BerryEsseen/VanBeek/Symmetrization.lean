/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen.VanBeek.Moments
import MathlibExt.Probability.BerryEsseen.VanBeek.Remainders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symmetrization of the characteristic function

Integrate the cosine bound for the difference of two independent
copies of a standardized variable. The mixed cubic terms in the
majorant have zero mean. The resulting cubic correction to the
quadratic decay of the squared modulus is `(2/5) β |u|³`, where
`β` is the original third absolute moment.
-/

public section

namespace BerryEsseen.VanBeek

open MeasureTheory ProbabilityTheory BerryEsseenModel Filter
open scoped ComplexConjugate Real

variable {μ : Measure ℝ}

private theorem symm_cubic (x y : ℝ) :
    |x - y| ^ 3 ≤ 2 * (|x| ^ 3 + |y| ^ 3) - 2 * (x * |x| * y + x * (y * |y|)) := by
  calc
    _ = (x - y) ^ 2 * |x - y| := by rw [pow_succ, sq_abs]
    _ ≤ (x - y) ^ 2 * (|x| + |y|) :=
      mul_le_mul_of_nonneg_left (abs_sub x y) (sq_nonneg _)
    _ ≤ _ := by
      have h := mul_nonneg (sq_nonneg (|x| - |y|)) (add_nonneg (abs_nonneg x) (abs_nonneg y))
      linear_combination h - (|x| + |y|) * (sq_abs x) - (|x| + |y|) * (sq_abs y)

private theorem symm_cosine (u x y : ℝ) :
    Real.cos (u * (x - y)) ≤
      1 - (u ^ 2 / 2) * (x ^ 2 + y ^ 2 - 2 * (x * y)) +
      (|u| ^ 3 / 10) * (2 * (|x| ^ 3 + |y| ^ 3) - 2 * (x * |x| * y + x * (y * |y|))) := by
  refine (cos_cubic _).trans ?_
  rw [abs_mul, mul_pow |u|]
  linarith [mul_le_mul_of_nonneg_left (symm_cubic x y) (pow_nonneg (abs_nonneg u) 3)]

private theorem char_sq [IsProbabilityMeasure μ] (u : ℝ) :
    ‖charFun μ u‖ ^ 2 =
      ∫ p : ℝ × ℝ, Real.cos (u * (p.1 - p.2)) ∂μ.prod μ := by
  let f (x : ℝ) := Complex.exp (u * (x : ℂ) * Complex.I)
  have hi : Integrable f μ := by
    refine Integrable.of_bound (by unfold f; fun_prop) 1 ?_
    exact Eventually.of_forall fun x => by simp [f, Complex.norm_exp]
  have hj : Integrable (fun p : ℝ × ℝ => f p.1 * conj (f p.2)) (μ.prod μ) :=
    hi.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp hi)
  have he (x y : ℝ) : f x * conj (f y) =
      Complex.exp (↑(u * (x - y)) * Complex.I) := by
    simp only [f, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_sub]
    congr 1
    ring
  have h := Complex.reCLM.integral_comp_comm hj
  rw [integral_prod_mul f (fun y => conj (f y)), integral_conj, Complex.mul_conj] at h
  simp only [Complex.reCLM_apply, he, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] at h
  rw [charFun_apply_real]
  exact h.symm

/-- For a standardized law with third absolute moment `β` and any
real frequency `u`, the squared characteristic function modulus is at
most `1 - u² + (2/5) β |u|³`. -/
theorem char_sq_le (h : IsStandardizedLaw μ) (u : ℝ) :
    ‖charFun μ u‖ ^ 2 ≤ 1 - u ^ 2 + 2 / 5 * thirdMoment μ * |u| ^ 3 := by
  let := h.probability
  have h₂ : MemLp id 2 μ := h.third_moment.mono_exponent (by norm_num)
  have h₁ : Integrable (fun x => x) μ := h₂.integrable (by norm_num)
  have hs : Integrable (fun x => x ^ 2) μ := h₂.integrable_sq
  have h₃ := thirdMoment_integrable h
  have ha : Integrable (fun x => x * |x|) μ := h₂.integrable_mul h₂.abs
  have hc : Integrable (fun p : ℝ × ℝ => Real.cos (u * (p.1 - p.2))) (μ.prod μ) :=
    Integrable.of_bound (by fun_prop) 1
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hs' := (hs.comp_fst μ).fun_add (hs.comp_snd μ)
  have h₃' := (h₃.comp_fst μ).fun_add (h₃.comp_snd μ)
  have hm := (ha.mul_prod h₁).fun_add (h₁.mul_prod ha)
  have hv := (hs'.sub' ((h₁.mul_prod h₁).const_mul 2)).const_mul (u ^ 2 / 2)
  have hw := ((h₃'.const_mul 2).sub' (hm.const_mul 2)).const_mul (|u| ^ 3 / 10)
  have hd := (integrable_const (μ := μ.prod μ) (1 : ℝ)).sub' hv
  have hi := integral_mono hc (hd.fun_add hw) (fun p => symm_cosine u p.1 p.2)
  rw [integral_add hd hw, integral_sub (integrable_const _) hv, integral_const_mul,
    integral_const_mul, integral_sub hs' ((h₁.mul_prod h₁).const_mul 2),
    integral_sub (h₃'.const_mul 2) (hm.const_mul 2), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add (hs.comp_fst μ) (hs.comp_snd μ),
    integral_add (h₃.comp_fst μ) (h₃.comp_snd μ), integral_add (ha.mul_prod h₁) (h₁.mul_prod ha),
    integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x),
    integral_prod_mul (fun x : ℝ => x * |x|) (fun y : ℝ => y),
    integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y * |y|),
    integral_fun_fst (fun x : ℝ => x ^ 2), integral_fun_snd (fun x : ℝ => x ^ 2),
    integral_fun_fst (fun x : ℝ => |x| ^ 3), integral_fun_snd (fun x : ℝ => |x| ^ 3),
    second_moment h, h.mean_zero, integral_const] at hi
  simp only [probReal_univ, one_smul, mul_zero, zero_mul] at hi
  rw [char_sq]
  unfold thirdMoment
  linarith

end BerryEsseen.VanBeek
