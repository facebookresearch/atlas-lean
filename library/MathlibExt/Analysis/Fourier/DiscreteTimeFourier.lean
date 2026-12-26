/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import MathlibExt.Analysis.Fourier.AddCircle.WienerOneOverF
public import MathlibExt.Analysis.Fourier.ZTransform
public import MathlibExt.Analysis.FunctionalAnalysis.IntConvolution

import MathlibExt.Analysis.Normed.Lp.DualC0
import Mathlib.Tactic.Ring

/-! # The discrete-time Fourier transform on the unit circle

For an absolutely summable complex sequence $x$ on $\mathbb Z$, its discrete-time Fourier
transform is the continuous function $X(\nu)=\sum_{n\in\mathbb Z}x_n e^{-2\pi i\nu n}$ on
$\mathbb R/\mathbb Z$. The frequency $\nu$ is in cycles per sample, so the angular frequency
of the source is $\omega=2\pi\nu$.

The series converges in the supremum norm, and at each frequency it converges absolutely.
The transform satisfies the $\ell^1$ norm bound, has absolutely summable Fourier coefficients,
recovers the input by integrating against the positive characters, and takes convolution to
multiplication.

Reference: M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*
(2014, v1.1), Definition 3.11 and §§3.4.2–3.4.3. -/

@[expose] public section

open AddCircle ContinuousMap Filter
open scoped lp Real

namespace MathlibExt.Analysis.Fourier.DiscreteTimeFourier

open MathlibExt.Analysis.FunctionalAnalysis.IntConvolution
  (intConv l1Conv l1Conv_apply tsum_norm_l1)
open MathlibExt.Analysis.Fourier.ZTransform (roc zTerm zTransform zTransform_intConv)
open MathlibExt.Analysis.WienerOneOverFWanted.Analysis.WienerOneOverF (InWienerAlgebra)

/-- **Discrete-time Fourier transform.** For $x\in\ell^1(\mathbb Z;\mathbb C)$, this is the
continuous function $X(\nu)=\sum_{n\in\mathbb Z}x_n e^{-2\pi i\nu n}$ on $\mathbb R/\mathbb Z$,
with the sum taken in the supremum norm. -/
noncomputable def dtft (x : ℓ¹(ℤ, ℂ)) : C(UnitAddCircle, ℂ) :=
  ∑' n : ℤ, x n • AddCircle.fourier (T := (1 : ℝ)) (-n)

private lemma summable_input_norm (x : ℓ¹(ℤ, ℂ)) : Summable fun n : ℤ => ‖x n‖ :=
  MathlibExt.Analysis.Normed.Lp.DualC0.summable_norm_lp_one x

/-- **Uniform convergence of the discrete-time Fourier series.** For $x\in\ell^1$, the series
$\sum_{n\in\mathbb Z}x_n e^{-2\pi i\nu n}$ converges unconditionally to `dtft x` in the
supremum norm on $\mathbb R/\mathbb Z$. -/
lemma hasSum_dtft (x : ℓ¹(ℤ, ℂ)) :
    HasSum (fun n : ℤ => x n • AddCircle.fourier (T := (1 : ℝ)) (-n)) (dtft x) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simpa only [norm_smul, AddCircle.fourier_norm, mul_one] using summable_input_norm x

/-- **Absolute convergence at a frequency.** If $x\in\ell^1$ and $\nu\in\mathbb R/\mathbb Z$,
then $\sum_{n\in\mathbb Z}|x_n e^{-2\pi i\nu n}|$ is finite. -/
lemma summable_norm_dtft_term (x : ℓ¹(ℤ, ℂ)) (u : UnitAddCircle) :
    Summable fun n : ℤ => ‖x n * AddCircle.fourier (-n) u‖ := by
  simpa only [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one] using summable_input_norm x

/-- **Evaluation of the discrete-time Fourier transform.** For $x\in\ell^1$ and
$\nu\in\mathbb R/\mathbb Z$, `dtft x` at $\nu$ equals the scalar series
$\sum_{n\in\mathbb Z} x_n e^{-2\pi i\nu n}$. -/
lemma dtft_apply (x : ℓ¹(ℤ, ℂ)) (u : UnitAddCircle) :
    dtft x u = ∑' n : ℤ, x n * AddCircle.fourier (-n) u := by
  have h := (ContinuousMap.evalCLM ℂ u).hasSum (hasSum_dtft x)
  exact h.tsum_eq.symm

/-- **Supremum-norm bound for the discrete-time Fourier transform.** For $x\in\ell^1$,
$\|X\|_\infty\le\|x\|_1$. -/
lemma norm_dtft_le (x : ℓ¹(ℤ, ℂ)) : ‖dtft x‖ ≤ ‖x‖ := by
  have hs : Summable fun n : ℤ => ‖x n • AddCircle.fourier (T := (1 : ℝ)) (-n)‖ := by
    simpa only [norm_smul, AddCircle.fourier_norm, mul_one] using summable_input_norm x
  simpa only [dtft, norm_smul, AddCircle.fourier_norm, mul_one, tsum_norm_l1] using
    (norm_tsum_le_tsum_norm hs)

/-- **The discrete-time Fourier transform at a real frequency.** For $x\in\ell^1$ and
$\nu\in\mathbb R$, `dtft x` at the class of $\nu$ is
$\sum_{n\in\mathbb Z}x_n e^{-2\pi i\nu n}$. -/
lemma dtft_coe_real (x : ℓ¹(ℤ, ℂ)) (ν : ℝ) :
    dtft x (ν : UnitAddCircle) =
      ∑' n : ℤ, x n * Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * n) := by
  rw [dtft_apply]
  congr 1
  funext n
  rw [AddCircle.fourier_coe_apply]
  congr 2
  simp only [Int.cast_neg, Complex.ofReal_one, div_one]
  ring

/-- **Continuity in real frequency.** For $x\in\ell^1$, the $1$-periodic lift of its
unit-circle transform to $\mathbb R$ is continuous. -/
lemma continuous_dtft_real (x : ℓ¹(ℤ, ℂ)) :
    Continuous fun ν : ℝ => dtft x (ν : UnitAddCircle) :=
  (dtft x).continuous.comp (AddCircle.continuous_mk' (1 : ℝ))

/-- **Period one in real frequency.** For $x\in\ell^1$, the transform at the class of
$\nu+1$ equals the transform at the class of $\nu$, for each real $\nu$. -/
lemma periodic_dtft_real (x : ℓ¹(ℤ, ℂ)) :
    Function.Periodic (fun ν : ℝ => dtft x (ν : UnitAddCircle)) 1 := by
  intro ν
  change dtft x ((ν + 1 : ℝ) : UnitAddCircle) = dtft x (ν : UnitAddCircle)
  rw [AddCircle.coe_add_period]

/-- **Fourier coefficients of the discrete-time Fourier transform.** For $x\in\ell^1$ and
$n\in\mathbb Z$, the $n$-th Fourier coefficient of `dtft x` is $x_{-n}$. The sign follows
from the use of negative characters in the forward transform. -/
lemma fourierCoeff_dtft (x : ℓ¹(ℤ, ℂ)) (n : ℤ) :
    AddCircle.fourierCoeff (dtft x) n = x (-n) := by
  have hs : Summable fun k : ℤ => ‖x (-k)‖ :=
    (Equiv.neg ℤ).summable_iff.mpr (summable_input_norm x)
  have h := congrFun (AddCircle.fourierCoeff_tsum_fourier_smul (T := (1 : ℝ)) hs) n
  rw [← h]
  congr 1
  funext u
  rw [dtft_apply]
  simpa only [Equiv.neg_apply, neg_neg, smul_eq_mul, mul_comm] using
    ((Equiv.neg ℤ).tsum_eq (fun k : ℤ => x k * AddCircle.fourier (-k) (u : UnitAddCircle))).symm

/-- **Wiener-algebra membership of the discrete-time Fourier transform.** If $x\in\ell^1$,
then the Fourier coefficients of `dtft x` are absolutely summable. -/
lemma dtft_inWienerAlgebra (x : ℓ¹(ℤ, ℂ)) : InWienerAlgebra (dtft x) := by
  have hs : Summable (fun n : ℤ => x (-n)) :=
    (Equiv.neg ℤ).summable_iff.mpr (summable_input_norm x).of_norm
  exact hs.congr fun n => (fourierCoeff_dtft x n).symm

/-- **Inversion of the discrete-time Fourier transform.** For $x\in\ell^1$ and
$n\in\mathbb Z$, the transform $X$ recovers the sample by
$x_n=\int_0^1 X(\nu)e^{2\pi i\nu n}\,d\nu$ with Lebesgue measure. -/
lemma dtft_inversion (x : ℓ¹(ℤ, ℂ)) (n : ℤ) :
    (∫ ν in (0 : ℝ)..1, dtft x (ν : UnitAddCircle) *
      Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * n)) = x n := by
  calc
    _ = AddCircle.fourierCoeff (dtft x) (-n) := by
      rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
      simp only [zero_add, one_div, inv_one, one_smul, neg_neg, smul_eq_mul]
      apply intervalIntegral.integral_congr
      intro ν _
      change _ = AddCircle.fourier (T := (1 : ℝ)) n (ν : UnitAddCircle) * dtft x (ν : UnitAddCircle)
      rw [AddCircle.fourier_coe_apply]
      simp only [Complex.ofReal_one, div_one]
      ring_nf
    _ = x n := by rw [fourierCoeff_dtft, neg_neg]

/-- **Agreement with the bilateral z-transform on the unit circle.** For $x\in\ell^1$ and
$\nu\in\mathbb R/\mathbb Z$, `dtft x` at $\nu$ is the bilateral z-transform of $x$ at
$z=e^{2\pi i\nu}$. -/
lemma dtft_eq_zTransform (x : ℓ¹(ℤ, ℂ)) (u : UnitAddCircle) :
    dtft x u = zTransform x (AddCircle.toCircle u : ℂ) := by
  rw [dtft_apply, zTransform]
  congr 1
  funext n
  simp only [zTerm, AddCircle.fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]

private lemma unit_mem_roc (x : ℓ¹(ℤ, ℂ)) (u : UnitAddCircle) :
    (AddCircle.toCircle u : ℂ) ∈ roc x := by
  refine ⟨Circle.coe_ne_zero _, ?_⟩
  simpa only [zTerm, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one] using
    summable_input_norm x

/-- **Convolution theorem for the discrete-time Fourier transform.** For $x,y\in\ell^1$,
the transform of their integer convolution is the pointwise product
$X(\nu)Y(\nu)$ on $\mathbb R/\mathbb Z$. -/
lemma dtft_l1Conv (x y : ℓ¹(ℤ, ℂ)) : dtft (l1Conv x y) = dtft x * dtft y := by
  ext u
  simp only [ContinuousMap.mul_apply, dtft_eq_zTransform]
  have hc : ((l1Conv x y : ℓ¹(ℤ, ℂ)) : ℤ → ℂ) = intConv x y := funext (l1Conv_apply x y)
  rw [hc]
  exact zTransform_intConv (unit_mem_roc x u) (unit_mem_roc y u)

end MathlibExt.Analysis.Fourier.DiscreteTimeFourier
