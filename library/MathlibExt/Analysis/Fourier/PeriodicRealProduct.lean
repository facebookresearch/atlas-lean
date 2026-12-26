/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Hilbert-basis argument in `hasSum_product` is adapted from
`MathlibExt/Analysis/Fourier/CircleProduct.lean`, which credits:

arnovich/gimle-forseti, commit d5239d8f0ebbc12b11616a1e3ce0228203fd231f,
`docs/spikes/353-scout-ks/round7/KSProjection/Product.lean`.
Authors: arnovich.
Copyright holder: arnovich.

The source snapshot contains no separate copyright or license notice.
The author contributes these adapted portions under the license in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
import MathlibExt.Analysis.Fourier.CircleProduct
import MathlibExt.Analysis.Fourier.AddCircle.C1FourierSummable
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Fourier coefficients of products of real periodic signals

Use the Fourier coefficients on `[0,T]` with the probability normalization `1/T`. The
convolution at a fixed frequency converges unconditionally by the Hilbert-basis identity;
no pointwise convergence or absolute summability of either signal's Fourier series is needed.
-/

@[expose] public section

open MeasureTheory AddCircle Complex
open scoped ComplexConjugate

namespace PeriodicRealFourier

local notation "ℱ" => fun {T : ℝ} (h : 0 < T) (f : ℝ → ℝ) ↦
  AddCircle.fourierCoeffOn h (fun t ↦ (f t : ℂ))

private theorem coeff_lift {T : ℝ} (hT : 0 < T) [Fact (0 < T)] (f : ℝ → ℝ) (k : ℤ) :
    AddCircle.fourierCoeff (liftIoc T 0 (fun t ↦ (f t : ℂ))) k = ℱ hT f k := by
  simpa only [zero_add] using
    AddCircle.fourierCoeff_liftIoc_eq (T := T) (a := 0) (fun t ↦ (f t : ℂ)) k

private theorem coeff_neg {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) (k : ℤ) :
    ℱ hT f (-k) = conj (ℱ hT f k) := by
  let _ : Fact (0 < T) := ⟨hT⟩
  rw [← coeff_lift hT, ← coeff_lift hT]
  simp only [AddCircle.fourierCoeff, neg_neg, smul_eq_mul, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with t
  simp [AddCircle.fourier_neg, liftIoc, -AddCircle.fourier_apply]

/-- The convolution of the Fourier coefficients of `f` and `g` at each integer `n` converges
to the `n`th Fourier coefficient of `f g`.

* `T > 0`.
* `f` is real, continuous, and `T`-periodic.
* `g` is real, continuous, and `T`-periodic.

Sources: Kuehn and Gross, arXiv:1105.3662, §6, proof of Proposition 6.1; the continuous case
follows here from the Hilbert-basis form of Parseval. -/
theorem hasSum_product {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (pf : Function.Periodic f T) (pg : Function.Periodic g T) (n : ℤ) :
    HasSum (fun k : ℤ ↦ ℱ hT f k * ℱ hT g (n - k)) (ℱ hT (fun t ↦ f t * g t) n) := by
  let _ : Fact (0 < T) := ⟨hT⟩
  let lift (s : ℝ → ℝ) (hs : Continuous s) (ps : Function.Periodic s T) : C(AddCircle T, ℂ) :=
    ⟨liftIoc T 0 (fun t ↦ (s t : ℂ)), liftIoc_zero_continuous
      (by simpa using congrArg Complex.ofReal (ps 0).symm)
      (Complex.continuous_ofReal.comp hs).continuousOn⟩
  let F := lift f hf pf
  let G := lift g hg pg
  let U := AddCircle.fourier (-n) * G
  let X := F.toLp 2 haarAddCircle ℂ
  let Y := U.toLp 2 haarAddCircle ℂ
  have hb (Z : Lp ℂ 2 (@haarAddCircle T _)) (k : ℤ) :
      inner ℂ (AddCircle.fourierBasis k) Z = AddCircle.fourierCoeff Z k := by
    rw [← HilbertBasis.repr_apply_apply, AddCircle.fourierBasis_repr]
  have hX (k : ℤ) : inner ℂ X (AddCircle.fourierBasis k) = ℱ hT f (-k) := by
    rw [← inner_conj_symm X (AddCircle.fourierBasis k), hb, AddCircle.fourierCoeff_toLp F]
    exact congrArg conj (coeff_lift hT f k) |>.trans (coeff_neg hT f k).symm
  have hY (k : ℤ) : inner ℂ (AddCircle.fourierBasis k) Y = ℱ hT g (k + n) := by
    rw [hb, AddCircle.fourierCoeff_toLp U, AddCircle.fourierCoeff_modulate G n k]
    exact coeff_lift hT g (k + n)
  have hXY : inner ℂ X Y = ℱ hT (fun t ↦ f t * g t) n := by
    rw [L2.inner_def, ← coeff_lift hT, AddCircle.fourierCoeff]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle F,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle U] with t hx hy
    change X t = F t at hx
    change Y t = U t at hy
    rw [hx, hy]
    simp only [U, ContinuousMap.mul_apply, RCLike.inner_apply', smul_eq_mul]
    change conj (f _ : ℂ) * (AddCircle.fourier (-n) t * (g _ : ℂ)) =
      AddCircle.fourier (-n) t * ((f _ * g _ : ℝ) : ℂ)
    rw [Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  apply (Equiv.neg ℤ).hasSum_iff.mp
  change HasSum (fun k : ℤ ↦ ℱ hT f (-k) * ℱ hT g (n - -k)) _
  simpa only [sub_neg_eq_add, add_comm n, hX, hY, hXY]
    using AddCircle.fourierBasis.hasSum_inner_mul_inner X Y

/-- The zero-frequency coefficient is the real period average of `f`.
The integral and coefficient use the same total Bochner-integral convention.

* `T > 0`; no regularity or periodicity of the real signal `f` is required.

Sources: Kuehn and Gross, arXiv:1105.3662, §2.3 following (16). -/
theorem coeff_zero {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    ℱ hT f 0 = ((T⁻¹ * ∫ t in 0..T, f t : ℝ) : ℂ) := by
  simp [AddCircle.fourierCoeffOn_eq_integral, intervalIntegral.integral_ofReal, real_smul]

/-- The mean of `f g` is the product of the real zero modes plus twice the sum, over
strictly positive frequencies, of `Re f̂ Re ĝ + Im f̂ Im ĝ`.

* `T > 0`.
* `f` is real, continuous, and `T`-periodic.
* `g` is real, continuous, and `T`-periodic.

Sources: Kuehn and Gross, arXiv:1105.3662, Proposition 7.2, (40)–(41), applied to two signals. -/
theorem mean_product {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (pf : Function.Periodic f T) (pg : Function.Periodic g T) :
    T⁻¹ * (∫ t in 0..T, f t * g t) =
      (ℱ hT f 0).re * (ℱ hT g 0).re + 2 * ∑' k : ℕ+,
        ((ℱ hT f k).re * (ℱ hT g k).re + (ℱ hT f k).im * (ℱ hT g k).im) := by
  let c (k : ℤ) := (ℱ hT f k).re * (ℱ hT g k).re + (ℱ hT f k).im * (ℱ hT g k).im
  have h := Complex.hasSum_re (hasSum_product hT hf hg pf pg 0)
  have hc : HasSum c (T⁻¹ * ∫ t in 0..T, f t * g t) := by
    simpa only [c, zero_sub, coeff_neg, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      mul_neg, sub_neg_eq_add, coeff_zero, Complex.ofReal_re] using h
  have hev : c.Even := by
    intro k
    simp [c, coeff_neg]
  rw [← hc.tsum_eq, tsum_int_eq_zero_add_two_mul_tsum_pnat hev hc.summable]
  simp [c, coeff_zero]

/-- At each integer `k`, including zero, the coefficient of `d` equals `2πik/T` times that of `f`.

* `T > 0`.
* The real signal `f` is `T`-periodic.
* `f` has derivative `d(t)` at every real `t`.
* `d` is continuous.

Sources: Kuehn and Gross, arXiv:1105.3662, §6, proof of Proposition 6.1. -/
theorem coeff_derivative {T : ℝ} (hT : 0 < T) {f d : ℝ → ℝ} (pf : Function.Periodic f T)
    (hd : ∀ t, HasDerivAt f (d t) t) (hc : Continuous d) (k : ℤ) :
    ℱ hT d k = (2 * Real.pi * I * k / T) * ℱ hT f k := by
  by_cases hk : k = 0
  · subst k
    have hz : f T = f 0 := by simpa using pf 0
    simp [coeff_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (hc.intervalIntegrable 0 T), hz]
  · have h :=
      MathlibExt.Analysis.Fourier.AddCircle.C1FourierSummable.fourierCoeffOn_eq_of_hasDerivAt
        hT (f := fun t ↦ (f t : ℂ)) (fun t ↦ congrArg Complex.ofReal (pf t))
        (fun t ↦ (hd t).ofReal_comp) ((Complex.continuous_ofReal.comp hc).intervalIntegrable 0 T) hk
    dsimp only
    rw [h]
    have hz : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hω : (2 * (Real.pi : ℂ) * I * k) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero) (by exact_mod_cast hk)
    field_simp

private theorem weighted_integrable {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : Continuous f)
    (n : ℤ) : IntervalIntegrable (fun x : ℝ ↦
      AddCircle.fourier (-n) (x : AddCircle (T - 0)) * (f x : ℂ)) volume 0 T := by
  let _ : Fact (0 < T - 0) := ⟨by simpa using hT⟩
  exact (((AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)).mul
    (Complex.continuous_ofReal.comp hf)).intervalIntegrable 0 T

/-- Fourier coefficients of the difference on `[0,T]` subtract pointwise.

* `T > 0`.
* The real signal `f` is continuous.
* The real signal `g` is continuous.

Sources: Kuehn and Gross, arXiv:1105.3662, §§2.3 and 6; linearity of (16). -/
theorem coeff_sub {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ℱ hT (f - g) = ℱ hT f - ℱ hT g := by
  funext n
  simp only [AddCircle.fourierCoeffOn_eq_integral, Pi.sub_apply, Complex.ofReal_sub, smul_eq_mul,
    mul_sub, intervalIntegral.integral_sub (weighted_integrable hT hf n)
      (weighted_integrable hT hg n), smul_sub]

/-- Fourier coefficients of the sum on `[0,T]` add pointwise.

* `T > 0`.
* The real signal `f` is continuous.
* The real signal `g` is continuous.

Sources: Kuehn and Gross, arXiv:1105.3662, §§2.3 and 6; linearity of (16). -/
theorem coeff_add {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ℱ hT (f + g) = ℱ hT f + ℱ hT g := by
  funext n
  simp only [AddCircle.fourierCoeffOn_eq_integral, Pi.add_apply, Complex.ofReal_add, smul_eq_mul,
    mul_add, intervalIntegral.integral_add (weighted_integrable hT hf n)
      (weighted_integrable hT hg n), smul_add]

end PeriodicRealFourier
