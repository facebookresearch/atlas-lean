/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.NumericalRadius
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The numerical radius as a Cartesian maximum

A point on the complex unit circle encodes a real linear combination of the two self-adjoint
Cartesian parts. Its quadratic form projects the original complex quadratic form onto a real
line. For each vector, a choice of phase recovers the modulus of that vector's quadratic form.
The operator norms vary continuously on the coefficient circle, which is compact even when the
unit sphere of the Hilbert space is not.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.NumericalRadius

open scoped _root_.InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private noncomputable def pencil (T : E →L[ℂ] E) (z : ℂ) :=
  z.re • cartesianRealPart T + z.im • cartesianImagPart T

private lemma pencil_selfAdjoint (T : E →L[ℂ] E) (z : ℂ) : IsSelfAdjoint (pencil T z) := by
  exact ((IsSelfAdjoint.all z.re).smul (realPart T).property).add
    ((IsSelfAdjoint.all z.im).smul (imaginaryPart T).property)

private lemma pencil_quadratic (T : E →L[ℂ] E) (z : ℂ) (x : E) :
    ⟪pencil T z x, x⟫_ℂ = ((z * ⟪T x, x⟫_ℂ).re : ℂ) := by
  change ⟪z.re • cartesianRealPart T x + z.im • cartesianImagPart T x, x⟫_ℂ = _
  rw [inner_add_left, ← Complex.coe_smul _ _, ← Complex.coe_smul _ _, inner_smul_left,
    inner_smul_left, quadForm_cartesianRealPart, quadForm_cartesianImagPart]
  rw [Complex.mul_re]
  let w := ⟪T x, x⟫_ℂ
  change conj (z.re : ℂ) * (w.re : ℂ) + conj (z.im : ℂ) * ((-w.im : ℝ) : ℂ) =
    ((z.re * w.re - z.im * w.im : ℝ) : ℂ)
  simp only [Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]; ring

private lemma pencil_le (T : E →L[ℂ] E) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖pencil T z‖ ≤ numericalRadius T := by
  rw [← numericalRadius_eq_norm_of_isSelfAdjoint (pencil_selfAdjoint T z)]
  apply numericalRadius_le (numericalRadius_nonneg T)
  intro x hx
  rw [pencil_quadratic, Complex.norm_real, Real.norm_eq_abs]
  calc |(z * ⟪T x, x⟫_ℂ).re| ≤ ‖z * ⟪T x, x⟫_ℂ‖ := Complex.abs_re_le_norm _
       _ = ‖⟪T x, x⟫_ℂ‖ := by rw [norm_mul, hz, one_mul]
       _ ≤ _ := le_numericalRadius hx

private lemma choose_phase (w : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ (z * w).re = ‖w‖ := by
  by_cases h : w = 0
  · exact ⟨1, by simp, by simp [h]⟩
  refine ⟨conj w / (‖w‖ : ℂ), by simp [h], ?_⟩
  rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_div, Complex.ofReal_re]
  field_simp

/-- **The Cartesian maximum formula for the numerical radius.**
Let $T=H+iK$ be the Cartesian decomposition of a bounded operator on a complex Hilbert space.
The numerical radius of $T$ is the maximum of $\|\alpha H+\beta K\|$ over real coefficient
pairs with $\alpha^2+\beta^2=1$. The norm is the operator norm. The coefficient pair attains
the maximum; no assertion is made that a unit vector attains the numerical radius.

Source: F. Kittaneh, M. S. Moslehian and T. Yamazaki, *Cartesian decomposition and numerical
radius inequalities*, Linear Algebra and its Applications 471 (2015), 46–53
(https://doi.org/10.1016/j.laa.2014.12.016), read in arXiv:1511.02094v1, Theorem 2.1,
(2.1), p. 2 (https://arxiv.org/pdf/1511.02094v1#page=2). They state the supremum formula;
attainment on the compact coefficient circle is derived here. -/
theorem isGreatest_norm_cartesian_combination (T : E →L[ℂ] E) :
    IsGreatest {t : ℝ | ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      ‖a • cartesianRealPart T + b • cartesianImagPart T‖ = t} (numericalRadius T) := by
  let S := Metric.sphere (0 : ℂ) 1
  have hs : S.Nonempty := ⟨1, by simp [S]⟩
  have cont : Continuous (fun z ↦ ‖pencil T z‖) :=
    ((Complex.continuous_re.smul continuous_const).add
      (Complex.continuous_im.smul continuous_const)).norm
  obtain ⟨u, hu, hm⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn hs cont.continuousOn
  have hun : ‖u‖ = 1 := by simpa [S, Metric.mem_sphere] using hu
  have hmax : numericalRadius T ≤ ‖pencil T u‖ := by
    apply numericalRadius_le (norm_nonneg _)
    intro x hx
    obtain ⟨z, hz, hw⟩ := choose_phase ⟪T x, x⟫_ℂ
    have h := le_numericalRadius (T := pencil T z) hx
    rw [pencil_quadratic, Complex.norm_real, Real.norm_eq_abs, hw, abs_of_nonneg (norm_nonneg _),
      numericalRadius_eq_norm_of_isSelfAdjoint (pencil_selfAdjoint T z)] at h
    exact h.trans (hm (by simpa [Metric.mem_sphere] using hz))
  have norm2 (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  refine ⟨⟨u.re, u.im, by rw [← norm2, hun]; norm_num, le_antisymm (pencil_le T hun) hmax⟩, ?_⟩
  rintro t ⟨a, b, hab, rfl⟩
  apply pencil_le T (z := (⟨a, b⟩ : ℂ))
  have h := norm2 (⟨a, b⟩ : ℂ)
  change ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 at h
  nlinarith [norm_nonneg (⟨a, b⟩ : ℂ)]

end MathlibExt.Analysis.InnerProductSpace.NumericalRadius
