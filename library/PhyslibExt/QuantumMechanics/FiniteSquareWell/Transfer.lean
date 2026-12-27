/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Constant-potential transfer and exterior decay

## i. Overview

Wronskians propagate complex value and derivative data up to the interfaces.
On a half-line, square-integrability eliminates affine and oscillatory tails and
selects the decaying solution in the exponential case.
-/

open Set MeasureTheory Real

namespace FiniteSquareWell

/-! ## 1. Transfer of Schrödinger data across a constant potential -/

private theorem const_on_closure {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    {f : ℝ → ℂ} (hf : Continuous f) (hd : ∀ x ∈ s, HasDerivAt f 0 x)
    {t x : ℝ} (ht : t ∈ closure s) (hx : x ∈ closure s) : f x = f t := by
  obtain ⟨c, h⟩ := hs.exists_is_const_of_deriv_eq_zero hc
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun _ hx => (hd _ hx).deriv)
  have he : EqOn f (fun _ => c) s := h
  exact ((he.closure hf continuous_const) hx).trans ((he.closure hf continuous_const) ht).symm

private theorem transfer {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    {u v C S : ℝ → ℂ} {w : ℂ} {t x : ℝ} (hu : Continuous u) (hv : Continuous v)
    (hdu : ∀ y ∈ s, HasDerivAt u (v y) y) (hdv : ∀ y ∈ s, HasDerivAt v (w * u y) y)
    (hC : ∀ y, HasDerivAt C (w * S y) y) (hS : ∀ y, HasDerivAt S (C y) y)
    (ht : t ∈ closure s) (hx : x ∈ closure s) (hc₀ : C t = 1) (hs₀ : S t = 0)
    (hdet : C x ^ 2 - w * S x ^ 2 = 1) :
    u x = u t * C x + v t * S x ∧ v x = u t * w * S x + v t * C x := by
  have hc' : Continuous C := continuous_iff_continuousAt.mpr fun y => (hC y).continuousAt
  have hs' : Continuous S := continuous_iff_continuousAt.mpr fun y => (hS y).continuousAt
  have hA : u x * C x - v x * S x = u t := by
    have hd (y : ℝ) (hy : y ∈ s) :
        HasDerivAt (fun r => u r * C r - v r * S r) 0 y := by
      convert ((hdu y hy).mul (hC y)).sub ((hdv y hy).mul (hS y)) using 1
      ring
    simpa only [Pi.sub_apply, Pi.mul_apply, hc₀, hs₀, mul_one, mul_zero, sub_zero] using
      const_on_closure hs hc ((hu.mul hc').sub (hv.mul hs')) hd ht hx
  have hB : v x * C x - w * (u x * S x) = v t := by
    have hd (y : ℝ) (hy : y ∈ s) :
        HasDerivAt (fun r => v r * C r - w * (u r * S r)) 0 y := by
      convert ((hdv y hy).mul (hC y)).sub (((hdu y hy).mul (hS y)).const_mul w) using 1
      ring
    simpa only [Pi.sub_apply, Pi.mul_apply, hc₀, hs₀, mul_one, mul_zero, sub_zero] using
      const_on_closure hs hc ((hv.mul hc').sub (continuous_const.mul (hu.mul hs'))) hd ht hx
  rw [← hA, ← hB]
  constructor
  · linear_combination -(u x) * hdet
  · linear_combination -(v x) * hdet

/-- Across a constant oscillatory region, a solution of `u'' = -k²u` and its derivative
are obtained from their values at any other point of the closed region by the sine–cosine
transfer matrix. Only the open region is required to satisfy the differential equation.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §§2.3–2.3.1,
https://davidtong.org/teaching/quantum-mechanics/; the analytic statement is derived here. -/
public theorem oscillatory_transfer {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    {k t x : ℝ} (hk : k ≠ 0) {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (hdu : ∀ y ∈ s, HasDerivAt u (v y) y)
    (hdv : ∀ y ∈ s, HasDerivAt v (-(k : ℂ) ^ 2 * u y) y)
    (ht : t ∈ closure s) (hx : x ∈ closure s) :
    u x = u t * Real.cos (k * (x - t)) + v t * (Real.sin (k * (x - t)) / k : ℝ) ∧
    v x = u t * (-k * Real.sin (k * (x - t)) : ℝ) + v t * Real.cos (k * (x - t)) := by
  let C := fun r : ℝ => (Real.cos (k * (r - t)) : ℂ)
  let S := fun r : ℝ => ((Real.sin (k * (r - t)) / k : ℝ) : ℂ)
  have hlin (y : ℝ) : HasDerivAt (fun r => k * (r - t)) k y := by
    simpa using ((hasDerivAt_id y).sub_const t).const_mul k
  have hC (y : ℝ) : HasDerivAt C (-(k : ℂ) ^ 2 * S y) y := by
    convert ((hlin y).cos.ofReal_comp) using 1
    dsimp [S]
    push_cast
    field_simp [hk]
  have hS (y : ℝ) : HasDerivAt S (C y) y := by
    simpa [S, C, hk] using (((hlin y).sin.div_const k).ofReal_comp)
  have hdet : C x ^ 2 - (-(k : ℂ) ^ 2) * S x ^ 2 = 1 := by
    dsimp [C, S]
    norm_cast
    field_simp [hk]
    nlinarith [Real.sin_sq_add_cos_sq (k * (x - t))]
  obtain ⟨h₁, h₂⟩ := transfer hs hc hu hv hdu hdv hC hS ht hx
    (by simp [C]) (by simp [S]) hdet
  refine ⟨h₁, h₂.trans ?_⟩
  dsimp [S, C]
  push_cast
  field_simp [hk]

/-- In an exponential region satisfying `u'' = k²u`, the value and first derivative
propagate by the hyperbolic sine–cosine matrix, including the limiting data at interfaces.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §§2.3–2.3.1,
https://davidtong.org/teaching/quantum-mechanics/; the analytic statement is derived here. -/
public theorem exponential_transfer {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    {k t x : ℝ} (hk : k ≠ 0) {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (hdu : ∀ y ∈ s, HasDerivAt u (v y) y)
    (hdv : ∀ y ∈ s, HasDerivAt v ((k : ℂ) ^ 2 * u y) y)
    (ht : t ∈ closure s) (hx : x ∈ closure s) :
    u x = u t * Real.cosh (k * (x - t)) + v t * (Real.sinh (k * (x - t)) / k : ℝ) ∧
    v x = u t * (k * Real.sinh (k * (x - t)) : ℝ) + v t * Real.cosh (k * (x - t)) := by
  let C := fun r : ℝ => (Real.cosh (k * (r - t)) : ℂ)
  let S := fun r : ℝ => ((Real.sinh (k * (r - t)) / k : ℝ) : ℂ)
  have hlin (y : ℝ) : HasDerivAt (fun r => k * (r - t)) k y := by
    simpa using ((hasDerivAt_id y).sub_const t).const_mul k
  have hC (y : ℝ) : HasDerivAt C ((k : ℂ) ^ 2 * S y) y := by
    convert ((hlin y).cosh.ofReal_comp) using 1
    dsimp [S]
    push_cast
    field_simp [hk]
  have hS (y : ℝ) : HasDerivAt S (C y) y := by
    simpa [S, C, hk] using (((hlin y).sinh.div_const k).ofReal_comp)
  have hdet : C x ^ 2 - (k : ℂ) ^ 2 * S x ^ 2 = 1 := by
    dsimp [C, S]
    norm_cast
    field_simp [hk]
    nlinarith [Real.cosh_sq_sub_sinh_sq (k * (x - t))]
  obtain ⟨h₁, h₂⟩ := transfer hs hc hu hv hdu hdv hC hS ht hx
    (by simp [C]) (by simp [S]) hdet
  refine ⟨h₁, h₂.trans ?_⟩
  dsimp [S, C]
  push_cast
  field_simp [hk]

/-- In a threshold region where `u'' = 0`, the solution is affine and the derivative
is constant, up to either interface.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §§2.3–2.3.1,
https://davidtong.org/teaching/quantum-mechanics/; the analytic statement is derived here. -/
public theorem affine_transfer {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    {t x : ℝ} {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (hdu : ∀ y ∈ s, HasDerivAt u (v y) y) (hdv : ∀ y ∈ s, HasDerivAt v 0 y)
    (ht : t ∈ closure s) (hx : x ∈ closure s) :
    u x = u t + v t * (x - t : ℝ) ∧ v x = v t := by
  have h := transfer (w := 0) (C := fun _ => 1) (S := fun r => ((r - t : ℝ) : ℂ))
    hs hc hu hv hdu (by simpa using hdv) (by intro y; simpa using hasDerivAt_const y (1 : ℂ))
    (fun y => by simpa using ((hasDerivAt_id y).sub_const t).ofReal_comp)
    ht hx rfl (by simp) (by simp)
  simpa using h

/-! ## 2. Square-integrability on the exterior of the well -/

private theorem constant_tail {t : ℝ} {c : ℂ}
    (h : MemLp (fun _ : ℝ => c) 2 (volume.restrict (Ioi t))) : c = 0 := by
  simpa [memLp_const_iff (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)]
    using h

/-- Exponential decay away from a finite interface is square-integrable on the right half-line.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §§2.3–2.3.1,
https://davidtong.org/teaching/quantum-mechanics/; the analytic statement is derived here. -/
public theorem memLp_right_decay (t : ℝ) {k : ℝ} (hk : 0 < k) :
    MemLp (fun x : ℝ => (exp (-k * (x - t)) : ℂ)) 2 (volume.restrict (Ioi t)) := by
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
  have h := (exp_neg_integrableOn_Ioi t (b := 2 * k) (by positivity)).const_mul (exp (2 * k * t))
  refine h.congr (.of_forall fun x => ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, sq]
  congr 1
  ring

/-- A square-integrable affine tail has zero value and slope at its initial interface.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §§2.3–2.3.1,
https://davidtong.org/teaching/quantum-mechanics/; the analytic statement is derived here. -/
public theorem affine_tail_vanishes {u : ℝ → ℂ} {t : ℝ} {A B : ℂ} (h : MemLp u 2 volume)
    (hu : ∀ x ≥ t, u x = A + B * (x - t : ℝ)) : A = 0 ∧ B = 0 := by
  have hh : MemLp (fun x => u (x + 1)) 2 volume :=
    h.comp_measurePreserving (measurePreserving_add_right volume 1)
  have hB : B = 0 := by
    apply constant_tail (t := t)
    apply ((hh.sub h).mono_measure Measure.restrict_le_self).ae_eq
    apply (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun x hx => ?_)
    change u (x + 1) - u x = B
    rw [hu _ (by linarith [hx.out] : t ≤ x + 1), hu _ hx.le]
    push_cast
    ring
  refine ⟨?_, hB⟩
  apply constant_tail (t := t)
  apply (h.mono_measure Measure.restrict_le_self).ae_eq
  exact (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun x hx => by simp [hu x hx.le, hB])

private theorem rotation_norm (A B : ℂ) (θ : ℝ) :
    ‖A * cos θ + B * sin θ‖ ^ 2 + ‖A * (-sin θ : ℝ) + B * cos θ‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add]
  linear_combination (A.re ^ 2 + A.im ^ 2 + B.re ^ 2 + B.im ^ 2) * sin_sq_add_cos_sq θ

/-- A square-integrable oscillatory tail has both quadratures zero, even for complex
amplitudes.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §§2.3–2.3.1,
https://davidtong.org/teaching/quantum-mechanics/; the analytic statement is derived here. -/
public theorem oscillatory_tail_vanishes {u : ℝ → ℂ} {t k : ℝ} {A B : ℂ} (hk : 0 < k)
    (h : MemLp u 2 volume) (hu : ∀ x ≥ t, u x = A * cos (k * (x - t)) + B * sin (k * (x - t))) :
    A = 0 ∧ B = 0 := by
  let δ := π / (2 * k)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hh : MemLp (fun x => u (x + δ)) 2 volume :=
    h.comp_measurePreserving (measurePreserving_add_right volume δ)
  have H := h.norm.integrable_sq.add hh.norm.integrable_sq
  have hconst : IntegrableOn (fun _ : ℝ => ‖A‖ ^ 2 + ‖B‖ ^ 2) (Ioi t) := by
    apply H.integrableOn.congr_fun _ measurableSet_Ioi
    intro x hx
    change ‖u x‖ ^ 2 + ‖u (x + δ)‖ ^ 2 = _
    have harg : k * (x + δ - t) = k * (x - t) + π / 2 := by dsimp [δ]; field_simp; ring
    rw [hu _ hx.le, hu _ (by linarith [hx.out] : t ≤ x + δ), harg,
      cos_add_pi_div_two, sin_add_pi_div_two]
    exact rotation_norm A B _
  have hz : ‖A‖ ^ 2 + ‖B‖ ^ 2 = 0 := by
    simpa [integrableOn_const_iff] using hconst
  exact ⟨norm_eq_zero.mp (by nlinarith [sq_nonneg ‖B‖]),
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖A‖])⟩

/-- For a square-integrable exponential tail, the hyperbolic sine coefficient is the
negative of the hyperbolic cosine coefficient. Hence the entire tail is decaying.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §§2.3–2.3.1,
https://davidtong.org/teaching/quantum-mechanics/; the analytic statement is derived here. -/
public theorem exponential_tail_decays {u : ℝ → ℂ} {t k : ℝ} {A B : ℂ} (hk : 0 < k)
    (h : MemLp u 2 volume) (hu : ∀ x ≥ t, u x = A * cosh (k * (x - t)) + B * sinh (k * (x - t))) :
    B = -A ∧ ∀ x ≥ t, u x = A * exp (-k * (x - t)) := by
  let μ := volume.restrict (Ioi t)
  let C := (A + B) / 2
  let D := (A - B) / 2
  have he (x : ℝ) (hx : t ≤ x) : u x = C * exp (k * (x - t)) + D * exp (-k * (x - t)) := by
    rw [hu x hx, cosh_eq, sinh_eq, neg_mul]
    dsimp [C, D]
    push_cast
    ring
  have hg : MemLp (fun x => C * (exp (k * (x - t)) : ℂ)) 2 μ := by
    have hd := (memLp_right_decay t hk).const_mul D
    apply ((h.mono_measure Measure.restrict_le_self).sub hd).ae_eq
    apply (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun x hx => ?_)
    change u x - D * _ = _
    rw [he _ hx.le, add_sub_cancel_right]
  have hC : C = 0 := by
    apply constant_tail (t := t)
    apply hg.of_le aestronglyMeasurable_const
    apply (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun x hx => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact le_mul_of_one_le_right (norm_nonneg _)
      (one_le_exp (mul_nonneg hk.le (sub_nonneg.mpr hx.le)))
  have hB : B = -A := by
    change (A + B) / 2 = 0 at hC
    linear_combination 2 * hC
  refine ⟨hB, fun x hx => ?_⟩
  have hD : D = A := by dsimp [D]; rw [hB]; ring
  rw [he x hx, hC, zero_mul, zero_add, hD]

end FiniteSquareWell
