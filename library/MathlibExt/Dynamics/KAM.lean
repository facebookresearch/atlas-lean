/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Diophantine predicate and theorem statement are from LeanEval/Dynamics/KAM.lean
(leanprover/lean-eval, revision 38361be884302c7edce1908c4aef8296eb2cb27e),
problem `kam_invariant_curve`.
Copyright 2026 Lean FRO, LLC. Submitter: Kim Morrison.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Mathlib

/-!
# KAM persistence of an invariant curve

For a Diophantine rotation number `α` and real-analytic, 1-periodic, nonconstant forcing
`f` of mean zero, `MathlibExt.Dynamics.KAMWanted.Dynamics.kam_invariant_curve` gives a smooth,
strictly increasing solution `q` of `q(t + α) - 2q(t) + q(t - α) = c f(q(t))` for all
sufficiently small `|c|`. The displacement `q(t) - t` is 1-periodic.

The proof extends the forcing to a complex strip. Weighting the residual by the derivative
of the lift cancels its mean and factors the linearization into two first differences,
up to a term proportional to the residual derivative. Fourier division solves the first
differences on narrower strips. The Newton corrections converge uniformly on a fixed strip,
and the slope estimates give strict monotonicity on the real axis.
-/

@[expose] public section

namespace MathlibExt.Dynamics.KAMWanted
namespace Dynamics

open scoped ContDiff
set_option linter.dupNamespace false

/-- **Diophantine number.** A real number $\alpha$ is Diophantine (with exponent $2$, as used in
KAM theory) if there is $C > 0$ such that $C / q^2 \le |\alpha - p/q|$ for all integers $p$ and
$q$ with $q \neq 0$. -/
def IsDiophantine (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p q : ℤ, q ≠ 0 →
    C / (q : ℝ) ^ 2 ≤ |α - (p : ℝ) / (q : ℝ)|

private lemma deriv_periodic_of_add_one {q : ℝ → ℝ} (hq : ∀ x, q (x + 1) = q x + 1) :
    Function.Periodic (deriv q) 1 := by
  intro x
  calc
    deriv q (x + 1) = deriv (fun t ↦ q (t + 1)) x := (deriv_comp_add_const q 1 x).symm
    _ = deriv (fun t ↦ q t + 1) x := by rw [funext hq]
    _ = deriv q x := deriv_add_const _

private lemma integral_secondDifference_mul_deriv {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q)
    (hper : ∀ x, q (x + 1) = q x + 1) (α : ℝ) :
    (∫ t in (0 : ℝ)..1, (q (t + α) - 2 * q t + q (t - α)) * deriv q t) = 0 := by
  let d (t : ℝ) := q (t + α) - q t
  have hdper : Function.Periodic d 1 := by
    intro t
    change q (t + 1 + α) - q (t + 1) = q (t + α) - q t
    rw [add_right_comm, hper, hper]
    ring
  have hderiv (t : ℝ) : HasDerivAt q (deriv q t) t :=
    (hq.differentiable (by norm_num) t).hasDerivAt
  have hdc : Continuous d := (hq.continuous.comp (continuous_id.add continuous_const)).sub
    hq.continuous
  have hqc : Continuous (deriv q) := hq.continuous_deriv_one
  have hp : Function.Periodic (fun t ↦ d t * deriv q (t + α)) 1 := by
    intro t
    change d (t + 1) * deriv q (t + 1 + α) = _
    rw [hdper t, add_right_comm, deriv_periodic_of_add_one hper (t + α)]
  have hshift : (∫ t in (0 : ℝ)..1, d (t - α) * deriv q t) =
      ∫ t in (0 : ℝ)..1, d t * deriv q (t + α) := by
    calc
      _ = ∫ t in (0 : ℝ)..1, d (t - α) * deriv q (t - α + α) := by simp
      _ = ∫ t in 0 - α..1 - α, d t * deriv q (t + α) :=
        intervalIntegral.integral_comp_sub_right
          (f := fun t ↦ d t * deriv q (t + α)) α
      _ = _ := by simpa [sub_eq_add_neg, add_comm] using hp.intervalIntegral_add_eq (-α) 0
  have hd (t : ℝ) : HasDerivAt d (deriv q (t + α) - deriv q t) t := by
    exact ((hderiv (t + α)).comp_add_const t α).sub (hderiv t)
  have henergy (t : ℝ) : HasDerivAt (fun s ↦ -(d s ^ 2) / 2)
      (d t * (deriv q t - deriv q (t + α))) t := by
    convert (((hd t).pow 2).neg.div_const 2) using 1
    ring
  calc
    _ = ∫ t in (0 : ℝ)..1, d t * deriv q t - d (t - α) * deriv q t := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [d]
      rw [sub_add_cancel]
      ring
    _ = ∫ t in (0 : ℝ)..1, d t * (deriv q t - deriv q (t + α)) := by
      have h₁ : IntervalIntegrable (fun t ↦ d t * deriv q t) MeasureTheory.volume 0 1 :=
        (hdc.mul hqc).intervalIntegrable 0 1
      have h₂ : IntervalIntegrable (fun t ↦ d (t - α) * deriv q t) MeasureTheory.volume 0 1 :=
        ((hdc.comp (continuous_id.sub continuous_const)).mul hqc).intervalIntegrable 0 1
      have h₃ : IntervalIntegrable (fun t ↦ d t * deriv q (t + α)) MeasureTheory.volume 0 1 :=
        (hdc.mul (hqc.comp (continuous_id.add continuous_const))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub h₁ h₂, hshift]
      simp_rw [mul_sub]
      rw [intervalIntegral.integral_sub h₁ h₃]
    _ = -(d 1 ^ 2) / 2 - (-(d 0 ^ 2) / 2) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ henergy t)
      exact (hdc.mul (hqc.sub (hqc.comp (continuous_id.add continuous_const)))).intervalIntegrable
        0 1
    _ = 0 := by rw [show d 1 = d 0 by simpa using hdper 0, sub_self]

private lemma weighted_residual_mean_zero {f q : ℝ → ℝ} (hf : Continuous f)
    (hfper : Function.Periodic f 1) (hfmean : (∫ x in (0 : ℝ)..1, f x) = 0)
    (hq : ContDiff ℝ 1 q) (hqper : ∀ x, q (x + 1) = q x + 1) (α c : ℝ) :
    (∫ t in (0 : ℝ)..1, (q (t + α) - 2 * q t + q (t - α) - c * f (q t)) * deriv q t) = 0 := by
  have hq1 : q 1 = q 0 + 1 := by simpa using hqper 0
  have hqc : Continuous (deriv q) := hq.continuous_deriv_one
  have hsub : (∫ t in (0 : ℝ)..1, deriv q t * f (q t)) = 0 := by
    calc
      _ = ∫ x in q 0..q 1, f x := by
        simpa [smul_eq_mul, Function.comp_def] using
          intervalIntegral.integral_deriv_smul_comp
            (fun t _ ↦ (hq.differentiable (by norm_num) t).hasDerivAt) hqc.continuousOn hf
      _ = 0 := by
        rw [hq1, hfper.intervalIntegral_add_eq (q 0) 0]
        simpa using hfmean
  calc
    _ = ∫ t in (0 : ℝ)..1,
        (q (t + α) - 2 * q t + q (t - α)) * deriv q t - c * (deriv q t * f (q t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = 0 := by
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, hsub,
        integral_secondDifference_mul_deriv hq hqper, mul_zero, sub_zero]
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma weighted_linearization {R : Type*} [CommRing R]
    (hPrev h hNext vPrev v vNext a : R) :
    h * (hNext * vNext - 2 * (h * v) + hPrev * vPrev - a * (h * v)) =
      h * hNext * (vNext - v) - hPrev * h * (v - vPrev) +
        h * v * (hNext - 2 * h + hPrev - a * h) := by
  ring

private lemma diophantine_exp_sub_one {α : ℝ} (hα : IsDiophantine α) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℤ, n ≠ 0 →
      D / |(n : ℝ)| ≤ ‖Complex.exp ((2 * Real.pi * (n : ℝ) * α : ℝ) * Complex.I) - 1‖ := by
  obtain ⟨C, hC, h⟩ := hα
  refine ⟨4 * C, by positivity, fun n hn ↦ ?_⟩
  let x : ℝ := (n : ℝ) * α
  let m : ℤ := round x
  let d : ℝ := x - m
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hnA : 0 < |(n : ℝ)| := abs_pos.mpr hnR
  have hmul : ((n : ℝ) * (α - (m : ℝ) / n)) = d := by
    dsimp [d, x]
    field_simp
  have hdist : C / |(n : ℝ)| ≤ |d| := by
    have he := mul_le_mul_of_nonneg_left (h m n hn) hnA.le
    rw [← abs_mul, hmul, ← sq_abs] at he
    convert he using 1
    field_simp
  have hd : |d| ≤ 1 / 2 := abs_sub_round x
  have hsin := Real.mul_abs_le_abs_sin (x := Real.pi * d) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hd Real.pi_pos.le])
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hsin
  have hs : |Real.sin (Real.pi * d)| = |Real.sin (Real.pi * x)| := by
    rw [show Real.pi * d = Real.pi * x - (m : ℝ) * Real.pi by dsimp [d]; ring,
      Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
    norm_num
  have hphase : ((2 * Real.pi * (n : ℝ) * α : ℝ) * Complex.I : ℂ) =
      Complex.I * ((2 * (Real.pi * x) : ℝ) : ℂ) := by
    push_cast
    simp only [x, Complex.ofReal_mul, Complex.ofReal_intCast]
    ring
  rw [hphase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    mul_div_cancel_left₀ _ two_ne_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← hs]
  linarith only [hdist, hsin, show 4 * C / |(n : ℝ)| = 4 * (C / |(n : ℝ)|) by ring]

open Complex Set

/-- The open strip of complex numbers whose imaginary part has magnitude less than `r`. -/
private def strip (r : ℝ) : Set ℂ := {z | |z.im| < r}

private lemma isOpen_strip (r : ℝ) : IsOpen (strip r) :=
  isOpen_lt continuous_im.abs continuous_const

private lemma real_add_mem_strip {r : ℝ} {z : ℂ} (hz : z ∈ strip r) (a : ℝ) :
    z + (a : ℂ) ∈ strip r := by
  simpa [strip] using hz

/-- The holomorphic exponential at integer frequency `n`. -/
private noncomputable def mode (n : ℤ) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * I * n * z)

private lemma mode_add (n : ℤ) (z w : ℂ) : mode n (z + w) = mode n z * mode n w := by
  rw [mode, mul_add, Complex.exp_add]
  rfl

private lemma mode_periodic (n : ℤ) : Function.Periodic (mode n) 1 := by
  intro z
  rw [mode_add, show mode n 1 = 1 by
    unfold mode
    rw [mul_one, mul_comm, Complex.exp_int_mul_two_pi_mul_I], mul_one]

private lemma mode_norm (n : ℤ) (z : ℂ) :
    ‖mode n z‖ = Real.exp (-(2 * Real.pi * (n : ℝ)) * z.im) := by
  unfold mode
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma horizontal_integral_eq {r y : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (strip r))
    (hp : Function.Periodic g 1) (hy : |y| < r) :
    (∫ x : ℝ in (0 : ℝ)..1, g x) = ∫ x : ℝ in (0 : ℝ)..1, g ((x : ℂ) + y * I) := by
  let w : ℂ := 1 + (y : ℂ) * I
  have hwRe : w.re = 1 := by simp [w]
  have hwIm : w.im = y := by simp [w]
  have hsub : (uIcc (0 : ℂ).re w.re ×ℂ uIcc (0 : ℂ).im w.im) ⊆ strip r := by
    intro z hz
    have him : z.im ∈ uIcc 0 y := by
      simpa only [Complex.zero_im, hwIm] using (mem_reProdIm.mp hz).2
    exact (by simpa using abs_sub_left_of_mem_uIcc him : |z.im| ≤ |y|).trans_lt hy
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0 w (hg.mono hsub)
  simp only [Complex.zero_re, Complex.zero_im, hwRe, hwIm, Complex.ofReal_zero, Complex.ofReal_one,
    zero_mul, add_zero, zero_add] at h
  have he : (∫ s : ℝ in (0 : ℝ)..y, g (1 + (s : ℂ) * I)) =
      ∫ s : ℝ in (0 : ℝ)..y, g ((s : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro s _
    simpa only [add_comm] using hp ((s : ℂ) * I)
  rw [he, add_sub_cancel_right] at h
  exact sub_eq_zero.mp h

/-- Fourier coefficient computed on the real axis. -/
private noncomputable def coeff (g : ℂ → ℂ) (n : ℤ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..1, g x * mode (-n) x

private lemma coeff_eq_horizontal {r y : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (strip r))
    (hp : Function.Periodic g 1) (hy : |y| < r) (n : ℤ) :
    coeff g n = ∫ x : ℝ in (0 : ℝ)..1, g ((x : ℂ) + y * I) * mode (-n) ((x : ℂ) + y * I) := by
  have hm : Differentiable ℂ (mode (-n)) := by unfold mode; fun_prop
  exact horizontal_integral_eq (hg.mul hm.differentiableOn) (hp.mul (mode_periodic _)) hy

private lemma coeff_bound {r s M : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (strip r))
    (hp : Function.Periodic g 1) (hM : ∀ z ∈ strip r, ‖g z‖ ≤ M) (hs : 0 ≤ s) (hsr : s < r)
    (n : ℤ) : ‖coeff g n‖ ≤ M * Real.exp (-(2 * Real.pi * s * |(n : ℝ)|)) := by
  let y : ℝ := if 0 ≤ (n : ℝ) then -s else s
  have hy : |y| = s := by
    dsimp only [y]; split <;> simp [abs_of_nonneg hs]
  have hsign : (n : ℝ) * y = -(s * |(n : ℝ)|) := by
    dsimp only [y]
    split_ifs with hn
    · rw [abs_of_nonneg hn]; ring
    · rw [abs_of_neg (lt_of_not_ge hn)]; ring
  have hy' : |y| < r := hy.trans_lt hsr
  rw [coeff_eq_horizontal hg hp hy']
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := M * Real.exp (-(2 * Real.pi * s * |(n : ℝ)|)))
    (f := fun x : ℝ ↦ g ((x : ℂ) + y * I) * mode (-n) ((x : ℂ) + y * I))
  have hbound : ∀ x : ℝ, ‖g ((x : ℂ) + y * I) * mode (-n) ((x : ℂ) + y * I)‖ ≤
      M * Real.exp (-(2 * Real.pi * s * |(n : ℝ)|)) := by
    intro x
    have him : ((x : ℂ) + y * I).im = y := by simp
    have hx : (x : ℂ) + y * I ∈ strip r := by simpa [strip, him] using hy'
    rw [norm_mul, mode_norm, Int.cast_neg, him, mul_neg, neg_neg, mul_assoc, hsign, mul_neg]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hM _ hx) (Real.exp_pos _).le
  simpa using hb (fun x _ ↦ hbound x)

private lemma mode_neg_mul (n : ℤ) (z : ℂ) : mode (-n) z * mode n z = 1 := by
  rw [mode, mode, ← Complex.exp_add, Int.cast_neg]
  have he : 2 * (Real.pi : ℂ) * I * (-(n : ℂ)) * z + 2 * Real.pi * I * n * z = 0 := by
    ring
  rw [he, Complex.exp_zero]

private lemma mode_on_circle (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (1 : ℝ)) = mode n x := by
  rw [fourier_coe_apply]
  simp [mode]

private lemma fourier_recovers {r : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (strip r))
    (hp : Function.Periodic g 1) {z : ℂ} (hz : z ∈ strip r)
    (hs : Summable (fun n ↦ coeff g n * mode n (z.im * I))) :
    (∑' n : ℤ, coeff g n * mode n z) = g z := by
  let y : ℝ := z.im
  let v : ℝ → ℂ := fun x ↦ g ((x : ℂ) + y * I)
  have hy : |y| < r := hz
  have hmap : MapsTo (fun x : ℝ ↦ (x : ℂ) + y * I) univ (strip r) := by
    intro x _
    simpa [strip] using hy
  have hv : Continuous v := continuousOn_univ.mp (hg.continuousOn.comp
    (by fun_prop) hmap)
  have hvp : Function.Periodic v 1 := by
    intro x
    change g (↑(x + 1) + y * I) = g ((x : ℂ) + y * I)
    convert hp ((x : ℂ) + y * I) using 2
    push_cast
    ring
  have hlift : Continuous (hvp.lift : AddCircle (1 : ℝ) → ℂ) := by
    apply continuous_coinduced_dom.mpr
    change Continuous (fun x : ℝ ↦ hvp.lift (x : AddCircle (1 : ℝ)))
    simpa only [Function.Periodic.lift_coe] using hv
  let V : C(AddCircle (1 : ℝ), ℂ) := ⟨hvp.lift, hlift⟩
  let fact_period : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hV (x : ℝ) : V (x : AddCircle (1 : ℝ)) = v x := hvp.lift_coe x
  have hc (n : ℤ) : fourierCoeff V n = coeff g n * mode n (y * I) := by
    rw [fourierCoeff_eq_intervalIntegral V n 0, coeff_eq_horizontal hg hp hy,
      ← intervalIntegral.integral_mul_const]
    simp only [zero_add, div_one, one_smul, smul_eq_mul]
    apply intervalIntegral.integral_congr
    intro x _
    change fourier (-n) (x : AddCircle (1 : ℝ)) * V (x : AddCircle (1 : ℝ)) =
      g ((x : ℂ) + y * I) * mode (-n) ((x : ℂ) + y * I) * mode n (y * I)
    rw [mode_on_circle, hV, mode_add]
    change mode (-n) x * v x = v x * (mode (-n) x * mode (-n) (y * I)) * mode n (y * I)
    rw [mul_assoc, mul_assoc (mode (-n) x), mode_neg_mul, mul_one, mul_comm]
  have hsum : Summable (fourierCoeff V) := hs.congr fun n ↦ (hc n).symm
  have hf := (has_pointwise_sum_fourier_series_of_summable hsum (z.re : AddCircle (1 : ℝ))).tsum_eq
  rw [hV] at hf
  have hz' : (z.re : ℂ) + y * I = z := Complex.re_add_im z
  calc
    _ = ∑' n : ℤ, fourierCoeff V n • fourier n (z.re : AddCircle (1 : ℝ)) := by
      apply tsum_congr
      intro n
      have he : mode n z = mode n z.re * mode n (y * I) :=
        (congrArg (mode n) hz').symm.trans (mode_add n _ _)
      rw [hc, smul_eq_mul, mode_on_circle, he]
      ring
    _ = g z := hf.trans (congrArg g hz')

private lemma mode_norm_le {t : ℝ} {z : ℂ} (ht : z ∈ strip t) (n : ℤ) :
    ‖mode n z‖ ≤ Real.exp (2 * Real.pi * t * |(n : ℝ)|) := by
  rw [mode_norm]
  apply Real.exp_le_exp.mpr
  have hz : |z.im| ≤ t := (show |z.im| < t from ht).le
  calc
    _ ≤ |-(2 * Real.pi * (n : ℝ)) * z.im| := le_abs_self _
    _ = 2 * Real.pi * |(n : ℝ)| * |z.im| := by
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    _ ≤ _ := by
      rw [mul_right_comm (2 * Real.pi)]
      gcongr

private lemma exponential_loss {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) :
    u * Real.exp (-(δ * u)) ≤ 6 / δ ^ 3 * (1 / u ^ 2) := by
  have h := Real.pow_div_factorial_le_exp (δ * u) (mul_nonneg hδ.le hu.le) 3
  norm_num [Nat.factorial] at h
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have h' : ((δ * u) ^ 3 / 6) * (6 / δ ^ 3 * (1 / u ^ 2)) = u := by
    field_simp
  calc
    u = ((δ * u) ^ 3 / 6) * (6 / δ ^ 3 * (1 / u ^ 2)) := h'.symm
    _ ≤ _ := by simpa only [mul_comm (Real.exp _)] using
      mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 6 / δ ^ 3 * (1 / u ^ 2))

open scoped ComplexConjugate

private lemma mode_conj_real (n : ℤ) (x : ℝ) : conj (mode n x) = mode (-n) x := by
  simp only [mode, ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, map_intCast, Int.cast_neg]
  congr 1
  ring

private lemma coeff_conj {r : ℝ} {g : ℂ → ℂ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (strip r)) (hreal : ∀ x : ℝ, conj (g x) = g x) (n : ℤ) :
    conj (coeff g n) = coeff g (-n) := by
  have hgR : Continuous (fun x : ℝ ↦ g x) := continuousOn_univ.mp <|
    hg.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x _ ↦ by simpa [strip] using hr
  have hcont : Continuous (fun x : ℝ ↦ g x * mode (-n) x) := hgR.mul (by unfold mode; fun_prop)
  unfold coeff
  change Complex.conjCLE.toContinuousLinearMap (∫ x : ℝ in (0 : ℝ)..1, g x * mode (-n) x) = _
  rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    (hcont.intervalIntegrable 0 1)]
  apply intervalIntegral.integral_congr
  intro x _
  change conj (g x * mode (-n) x) = _
  rw [map_mul, hreal, mode_conj_real]

private lemma divisor_bound {α D : ℝ}
    (h : ∀ n : ℤ, n ≠ 0 →
      D / |(n : ℝ)| ≤ ‖Complex.exp ((2 * Real.pi * (n : ℝ) * α : ℝ) * I) - 1‖)
    (n : ℤ) (hn : n ≠ 0) : D / |(n : ℝ)| ≤ ‖mode n α - 1‖ := by
  convert h n hn using 3
  unfold mode
  push_cast
  congr 1
  ring

private lemma solve_firstDifference {α D r t M : ℝ} (hD : 0 < D)
    (hdiv : ∀ n : ℤ, n ≠ 0 → D / |(n : ℝ)| ≤ ‖mode n α - 1‖)
    (ht : 0 < t) (htr : t < r) (hM : 0 ≤ M) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (strip r)) (hp : Function.Periodic g 1)
    (hreal : ∀ x : ℝ, conj (g x) = g x) (hmean : coeff g 0 = 0)
    (hb : ∀ z ∈ strip r, ‖g z‖ ≤ M) :
    ∃ w : ℂ → ℂ, DifferentiableOn ℂ w (strip t) ∧ Function.Periodic w 1 ∧
      (∀ x : ℝ, conj (w x) = w x) ∧
      (∀ z ∈ strip t, w (z + α) - w z = g z) ∧
      ∀ z ∈ strip t, ‖w z‖ ≤ (6 / (D * Real.pi ^ 3) * ∑' n : ℤ, 1 / (n : ℝ) ^ 2) *
        M / (r - t) ^ 3 := by
  let d : ℤ → ℂ := fun n ↦ coeff g n / (mode n α - 1)
  let F (n : ℤ) (z : ℂ) := d n * mode n z
  let s := (r + t) / 2
  let δ := 2 * Real.pi * (s - t)
  have hst : t < s := by dsimp [s]; linarith
  have hsr : s < r := by dsimp [s]; linarith
  have hδ : 0 < δ := by exact mul_pos (by positivity) (sub_pos.mpr hst)
  let A := (M / D) * (6 / δ ^ 3)
  have hA : 0 ≤ A := by positivity [hδ]
  have hden (n : ℤ) (hn : n ≠ 0) : 0 < ‖mode n α - 1‖ :=
    (div_pos hD (abs_pos.mpr (Int.cast_ne_zero.mpr hn))).trans_le (hdiv n hn)
  have hFn (n : ℤ) (z : ℂ) (hz : z ∈ strip t) : ‖F n z‖ ≤ A * (1 / (n : ℝ) ^ 2) := by
    by_cases hn : n = 0
    · simp [F, d, hn, hmean]
    have hx : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have hdecay := coeff_bound hg hp hb (ht.le.trans hst.le) hsr n
    have hnormD : ‖d n‖ ≤ M * Real.exp (-(2 * Real.pi * s * |(n : ℝ)|)) / (D / |(n : ℝ)|) :=
      (norm_div ..).le.trans <| div_le_div₀ (by positivity) hdecay (div_pos hD hx) (hdiv n hn)
    calc
      ‖F n z‖ ≤ (M * Real.exp (-(2 * Real.pi * s * |(n : ℝ)|)) / (D / |(n : ℝ)|)) *
          Real.exp (2 * Real.pi * t * |(n : ℝ)|) := by
        change ‖d n * mode n z‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul hnormD (mode_norm_le hz n) (norm_nonneg _) (by positivity)
      _ = M / D * (|(n : ℝ)| * Real.exp (-(δ * |(n : ℝ)|))) := by
        have he : Real.exp (-(2 * Real.pi * s * |(n : ℝ)|)) *
            Real.exp (2 * Real.pi * t * |(n : ℝ)|) = Real.exp (-(δ * |(n : ℝ)|)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [δ]
          ring
        rw [← he]
        field_simp
      _ ≤ A * (1 / (n : ℝ) ^ 2) := by
        change _ ≤ ((M / D) * (6 / δ ^ 3)) * (1 / (n : ℝ) ^ 2)
        rw [mul_assoc (M / D), ← sq_abs (n : ℝ)]
        exact mul_le_mul_of_nonneg_left (exponential_loss hδ hx) (by positivity : 0 ≤ M / D)
  have hs : Summable (fun n : ℤ ↦ 1 / (n : ℝ) ^ 2) := Real.summable_one_div_int_pow.mpr (by decide)
  have hsA := hs.mul_left A
  let w (z : ℂ) := ∑' n, F n z
  have hwSum (z : ℂ) (hz : z ∈ strip t) : Summable (F · z) :=
    hsA.of_norm_bounded (fun n ↦ hFn n z hz)
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · refine (tendstoUniformlyOn_tsum hsA hFn).tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall ?_) (isOpen_strip t)
    intro N
    apply DifferentiableOn.fun_sum
    intro n _
    apply Differentiable.differentiableOn
    unfold F mode
    fun_prop
  · intro z
    apply tsum_congr
    intro n
    change d n * mode n (z + 1) = d n * mode n z
    rw [mode_periodic n z]
  · intro x
    have hx : (x : ℂ) ∈ strip t := by simpa [strip] using ht
    calc
      conj (w x) = ∑' n, conj (F n x) :=
        Complex.conjCLE.toContinuousLinearMap.map_tsum (hwSum _ hx)
      _ = ∑' n, F (-n) x := by
        apply tsum_congr
        intro n
        simp only [F, d, map_mul, map_div₀, map_sub, map_one, mode_conj_real,
          coeff_conj (ht.trans htr) hg hreal]
      _ = w x := (Equiv.neg ℤ).tsum_eq (F · x)
  · intro z hz
    have hz' := real_add_mem_strip hz α
    have hterm (n : ℤ) (u : ℂ) : F n (u + α) - F n u = coeff g n * mode n u := by
      by_cases hn : n = 0
      · simp [F, d, hn, hmean]
      have hm : mode n α - 1 ≠ 0 := norm_pos_iff.mp (hden n hn)
      change d n * mode n (u + α) - d n * mode n u = _
      rw [mode_add]
      simp only [d]
      field_simp
    have him : (z.im : ℂ) * I ∈ strip t := by simpa [strip] using hz
    have hsum := (hwSum _ (real_add_mem_strip him α)).sub (hwSum _ him)
    change (∑' n, F n (z + α)) - (∑' n, F n z) = g z
    rw [← (hwSum _ hz').tsum_sub (hwSum _ hz)]
    simpa only [hterm] using fourier_recovers hg hp (lt_trans hz htr) (hsum.congr fun n ↦ hterm n _)
  · intro z hz
    calc
      ‖w z‖ ≤ ∑' n, ‖F n z‖ := norm_tsum_le_tsum_norm (hsA.of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun n ↦ hFn n _ hz))
      _ ≤ ∑' n : ℤ, A * (1 / (n : ℝ) ^ 2) :=
        Summable.tsum_le_tsum (fun n ↦ hFn n _ hz)
          (hsA.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hFn n _ hz)) hsA
      _ = _ := by
        rw [tsum_mul_left]
        have hδ' : δ = Real.pi * (r - t) := by dsimp [δ, s]; ring
        dsimp [A]
        rw [hδ', mul_pow]
        field_simp

private lemma real_mem_strip {r : ℝ} (hr : 0 < r) (x : ℝ) : (x : ℂ) ∈ strip r := by
  simpa [strip] using hr

private lemma diffAt_on_strip {r : ℝ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (strip r))
    {z : ℂ} (hz : z ∈ strip r) : DifferentiableAt ℂ g z :=
  hg.differentiableAt ((isOpen_strip r).mem_nhds hz)

private lemma strip_deriv_le {r δ M : ℝ} {g : ℂ → ℂ} (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ g (strip r)) (hM : ∀ z ∈ strip r, ‖g z‖ ≤ M)
    {z : ℂ} (hz : z ∈ strip (r - δ)) : ‖deriv g z‖ ≤ M / δ := by
  have hb : Metric.closedBall z δ ⊆ strip r := by
    intro w hw
    have hgap := Metric.mem_closedBall.mp hw
    rw [dist_eq_norm] at hgap
    have him : w.im = z.im + (w - z).im := by simp
    change |w.im| < r
    rw [him]
    exact (abs_add_le _ _).trans_lt <| by
      linarith only [show |z.im| < r - δ from hz, (Complex.abs_im_le_norm _).trans hgap]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    ((hg.mono (Metric.closure_ball_subset_closedBall.trans hb)).diffContOnCl) fun w hw ↦
      hM w (hb (Metric.sphere_subset_closedBall hw))

private lemma smooth_real_restriction {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (strip r)) : ContDiff ℝ ∞ (fun x : ℝ ↦ (g x).re) := by
  have hd : ContDiffOn ℂ ∞ g (strip r) := hg.contDiffOn (isOpen_strip r)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have he := (hd.contDiffAt ((isOpen_strip r).mem_nhds (real_mem_strip hr x))).restrict_scalars ℝ
  exact Complex.reCLM.contDiff.contDiffAt.comp x (he.comp x Complex.ofRealCLM.contDiff.contDiffAt)

private lemma ofReal_deriv_restriction {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (strip r)) (hreal : ∀ x : ℝ, conj (g x) = g x) (x : ℝ) :
    (↑(deriv (fun t : ℝ ↦ (g t).re) x) : ℂ) = deriv g x := by
  have he : (fun t : ℝ ↦ ((g t).re : ℂ)) = fun t : ℝ ↦ g t :=
    funext fun t ↦ Complex.conj_eq_iff_re.mp (hreal t)
  have h₁ := ((diffAt_on_strip hg (real_mem_strip hr x)).hasDerivAt).comp_ofReal
  have h₂ := ((smooth_real_restriction hr hg).differentiable (by simp) x).hasDerivAt.ofReal_comp
  rw [he] at h₂
  exact h₂.unique h₁

private lemma deriv_periodic_complex {g : ℂ → ℂ} (hp : Function.Periodic g 1) :
    Function.Periodic (deriv g) 1 := by
  intro z
  rw [← deriv_comp_add_const g 1, funext hp]

/-- The residual of the twist-map equation evaluated on the lift `z + u z`. -/
private def residual (α c : ℝ) (F u : ℂ → ℂ) (z : ℂ) : ℂ :=
  u (z + α) - 2 * u z + u (z - α) - c * F (z + u z)

private lemma residual_periodic {α c : ℝ} {F u : ℂ → ℂ} (hF : Function.Periodic F 1)
    (hu : Function.Periodic u 1) : Function.Periodic (residual α c F u) 1 := by
  intro z
  unfold residual
  have ha : z + 1 - (α : ℂ) = z - α + 1 := by ring
  rw [add_right_comm z 1 (α : ℂ), ha, hu (z + α), hu (z - α), hu z, add_right_comm z 1, hF]

private lemma residual_real {α c : ℝ} {f : ℝ → ℝ} {F u : ℂ → ℂ}
    (hF : ∀ x : ℝ, F x = f x) (hu : ∀ x : ℝ, conj (u x) = u x) (x : ℝ) :
    residual α c F u x =
      ((u (x + α : ℝ)).re - 2 * (u x).re + (u (x - α : ℝ)).re - c * f (x + (u x).re) : ℝ) := by
  unfold residual
  push_cast
  have hp := Complex.conj_eq_iff_re.mp (hu (x + α))
  have hm := Complex.conj_eq_iff_re.mp (hu (x - α))
  have he := hF (x + (u x).re)
  rw [Complex.ofReal_add, Complex.conj_eq_iff_re.mp (hu x)] at he
  rw [he, ← Complex.ofReal_add, ← Complex.ofReal_sub, hp, hm, Complex.conj_eq_iff_re.mp (hu x)]

private lemma residual_hasDerivAt {α c R r : ℝ} {F u : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (strip R)) (hu : DifferentiableOn ℂ u (strip r))
    (hmap : ∀ z ∈ strip r, z + u z ∈ strip R) {z : ℂ} (hz : z ∈ strip r) :
    HasDerivAt (residual α c F u)
      (deriv u (z + α) - 2 * deriv u z + deriv u (z - α) -
        c * deriv F (z + u z) * (1 + deriv u z)) z := by
  have hz' : z - (α : ℂ) ∈ strip r := by simpa [sub_eq_add_neg] using real_add_mem_strip hz (-α)
  have h₀ := (diffAt_on_strip hu hz).hasDerivAt
  have hNext := ((diffAt_on_strip hu (real_add_mem_strip hz α)).hasDerivAt).comp_add_const z (α : ℂ)
  have hPrev : HasDerivAt (fun w ↦ u (w - (α : ℂ))) (deriv u (z - α)) z := by
    simpa only [sub_eq_add_neg] using
      ((diffAt_on_strip hu hz').hasDerivAt).comp_add_const z (-(α : ℂ))
  have hcomp := ((diffAt_on_strip hF (hmap z hz)).hasDerivAt).comp z ((hasDerivAt_id' z).add h₀)
  convert ((hNext.sub (h₀.const_mul 2)).add hPrev).sub (hcomp.const_mul (c : ℂ)) using 1
  · funext w
    rfl
  · ring

open scoped NNReal ENNReal

private lemma local_complex_extension {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    ∃ ρ > 0, ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball (x : ℂ) ρ) ∧
      ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) ρ → G y = f y := by
  obtain ⟨p, R, hp⟩ := hf
  obtain ⟨ρ, hρE, hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hρ : 0 < ρ := by exact_mod_cast hρE
  let a (n : ℕ) := p n (fun _ ↦ 1)
  let P := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (a n : ℂ))
  have hnorm (n : ℕ) : ‖P n‖ ≤ ‖p n‖ := by
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real]
    exact (p n).le_opNorm (fun _ ↦ (1 : ℝ)) |>.trans_eq (by simp)
  have hP : (ρ : ℝ≥0∞) ≤ P.radius := by
    apply P.le_radius_of_summable
    exact (p.summable_norm_mul_pow (hρR.trans_le hp.r_le)).of_nonneg_of_le
      (fun _ ↦ by positivity) (fun n ↦ mul_le_mul_of_nonneg_right (hnorm n) (by positivity))
  let G (z : ℂ) := P.sum (z - x)
  refine ⟨ρ, hρ, G, ?_, ?_⟩
  · have hS := (P.hasFPowerSeriesOnBall (lt_of_lt_of_le (by exact_mod_cast hρ) hP)).comp_sub
      (x : ℂ)
    apply hS.analyticOnNhd.mono
    simpa only [zero_add, Metric.eball_coe] using
      (Metric.eball_subset_eball hP : Metric.eball (x : ℂ) ρ ⊆ Metric.eball (x : ℂ) P.radius)
  · intro y hy
    have hy' : y - x ∈ Metric.eball (0 : ℝ) R := by
      have hyt : y - x ∈ Metric.ball (0 : ℝ) ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        simpa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub] using hy
      exact Metric.eball_subset_eball hρR.le (by simpa [Metric.eball_coe] using hyt)
    have hs := hp.hasSum hy'
    rw [show x + (y - x) = y by ring] at hs
    have hsC : HasSum (fun n ↦ (↑(p n (fun _ ↦ y - x)) : ℂ)) (f y : ℂ) :=
      Complex.ofRealCLM.hasSum hs
    refine (show (∑' n, P n (fun _ ↦ (y : ℂ) - x)) = (f y : ℂ) from ?_)
    refine (hsC.congr_fun ?_).tsum_eq
    intro n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    symm
    change (↑(p n (fun _ ↦ y - x)) : ℂ) = (a n : ℂ) * ((y : ℂ) - x) ^ n
    have ha : (fun _ : Fin n ↦ y - x) = fun i ↦ (y - x) • (fun _ : Fin n ↦ (1 : ℝ)) i := by
      simp [smul_eq_mul]
    rw [ha, ContinuousMultilinearMap.map_smul_univ]
    simp [a, smul_eq_mul, mul_comm]

private lemma agree_on_of_agree_on_reals {F G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPreconnected U) (hF : AnalyticOnNhd ℂ F U) (hG : AnalyticOnNhd ℂ G U)
    {x : ℝ} (hx : (x : ℂ) ∈ U) (h : ∀ y : ℝ, (y : ℂ) ∈ U → F y = G y) : EqOn F G U := by
  apply hF.eqOn_of_preconnected_of_mem_closure hG hconn hx
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hU (x : ℂ) hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let d := min ε ρ / 2
  have hd : 0 < d := half_pos (lt_min hε hρ)
  have hdist : dist (x : ℂ) (↑(x + d) : ℂ) = d := by
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq,
      show x - (x + d) = -d by ring, abs_neg, abs_of_pos hd]
  have hsmall : d < ρ := (half_lt_self (lt_min hε hρ)).trans_le (min_le_right ..)
  have hx' : (↑(x + d) : ℂ) ∈ U := hsub <| Metric.mem_ball.mpr (by rwa [dist_comm, hdist])
  refine ⟨(↑(x + d) : ℂ), ⟨h _ hx', ?_⟩, ?_⟩
  · rw [mem_singleton_iff, Complex.ofReal_inj]
    linarith
  · rw [hdist]
    exact (half_lt_self (lt_min hε hρ)).trans_le (min_le_left ..)

private lemma re_mem_ball {x : ℝ} {ρ : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (x : ℂ) ρ) :
    (↑z.re : ℂ) ∈ Metric.ball (x : ℂ) ρ := by
  rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq]
  exact (by simpa only [Complex.sub_re, Complex.ofReal_re] using
    Complex.abs_re_le_norm (z - (x : ℂ)) : |z.re - x| ≤ ‖z - (x : ℂ)‖).trans_lt
      (mem_ball_iff_norm.mp hz)

private lemma dist_realAxis (z : ℂ) : dist z (z.re : ℂ) = |z.im| := by
  rw [dist_eq_norm, show z - (z.re : ℂ) = (z.im : ℂ) * I by
    apply Complex.ext <;> simp]
  simp

private lemma periodic_complex_extension {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hp : Function.Periodic f 1) :
    ∃ R > 0, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip R) ∧
      Function.Periodic F 1 ∧ (∀ x : ℝ, F x = f x) := by
  classical
  choose ρ hρ G hG hGreal using fun x : ℝ ↦ local_complex_extension (hf x (mem_univ x))
  let K : Set ℂ := (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 1
  let U (x : ℝ) := Metric.ball (x : ℂ) (ρ x)
  have hcover : K ⊆ ⋃ x, U x := by
    rintro - ⟨x, _, rfl⟩
    exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hρ x)⟩
  obtain ⟨R, hR, hball⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc.image Complex.continuous_ofReal : IsCompact K)
    (fun _ ↦ Metric.isOpen_ball : ∀ x, IsOpen (U x)) hcover
  have hext (x : ℝ) : ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball (x : ℂ) R) ∧
      ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) R → H y = f y := by
    let n : ℤ := ⌊x⌋
    have hx : (↑(x - (n : ℝ)) : ℂ) ∈ K := by
      refine ⟨x - (n : ℝ), ⟨?_, ?_⟩, rfl⟩
      · exact sub_nonneg.mpr (Int.floor_le x)
      · linarith only [Int.lt_floor_add_one x]
    obtain ⟨a, ha⟩ := hball _ hx
    have hmap : MapsTo (fun z : ℂ ↦ z - n) (Metric.ball (x : ℂ) R) (U a) := by
      intro z hz
      apply ha
      rwa [Complex.ofReal_sub, Complex.ofReal_intCast, Metric.mem_ball, dist_sub_right]
    refine ⟨fun z ↦ G a (z - n), ?_, ?_⟩
    · intro z hz
      have hz' : AnalyticAt ℂ (fun z : ℂ ↦ z - (n : ℂ)) z := analyticAt_id.sub analyticAt_const
      exact AnalyticAt.comp (f := fun w : ℂ ↦ w - (n : ℂ)) (hG a _ (hmap hz)) hz'
    · intro y hy
      have he : ((y - (n : ℝ) : ℝ) : ℂ) ∈ U a := by push_cast; exact hmap hy
      change G a ((y : ℂ) - (n : ℂ)) = _
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, hGreal a _ he]
      congr 1
      simpa using hp.sub_int_mul_eq (x := y) n
  choose H hH hHreal using hext
  let F (z : ℂ) := if z ∈ strip R then H z.re z else 0
  have hB {z : ℂ} (hz : z ∈ strip R) : z ∈ Metric.ball (z.re : ℂ) R := by
    rwa [Metric.mem_ball, dist_realAxis]
  have hlocal {x : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (x : ℂ) R) (hz' : z ∈ strip R) :
      F z = H x z := by
    have h₁ := hB hz'
    have h₂ := re_mem_ball hz
    change (if z ∈ strip R then H z.re z else 0) = _
    rw [ite_eq_left hz']
    exact agree_on_of_agree_on_reals (Metric.isOpen_ball.inter Metric.isOpen_ball)
      ((convex_ball (z.re : ℂ) R).inter (convex_ball (x : ℂ) R)).isPreconnected
      ((hH z.re).mono inter_subset_left) ((hH x).mono inter_subset_right)
      ⟨Metric.mem_ball_self hR, h₂⟩
      (fun y hy ↦ (hHreal _ y hy.1).trans (hHreal _ y hy.2).symm) ⟨h₁, hz⟩
  refine ⟨R, hR, F, ?_, ?_, ?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply (hH z.re z (hB hz)).differentiableAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_strip R).mem_nhds hz, Metric.isOpen_ball.mem_nhds (hB hz)] with w hw hb
    exact hlocal hb hw
  · intro z
    have hmem : z + 1 ∈ strip R ↔ z ∈ strip R := by simp [strip]
    change (if z + 1 ∈ strip R then H (z + 1).re (z + 1) else 0) = F z
    rw [hmem]
    by_cases hz : z ∈ strip R
    · change (if z ∈ strip R then H (z + 1).re (z + 1) else 0) =
        (if z ∈ strip R then H z.re z else 0)
      simp only [ite_eq_left hz]
      have hmap : MapsTo (fun w : ℂ ↦ w + 1) (Metric.ball (z.re : ℂ) R)
          (Metric.ball ((z + 1).re : ℂ) R) := by
        intro w hw
        rwa [Complex.add_re, Complex.one_re, Complex.ofReal_add, Complex.ofReal_one,
          Metric.mem_ball, dist_add_right]
      apply agree_on_of_agree_on_reals Metric.isOpen_ball (convex_ball _ _).isPreconnected
        (fun w hw ↦ AnalyticAt.comp (f := fun u : ℂ ↦ u + 1) (hH _ _ (hmap hw))
          (analyticAt_id.add analyticAt_const)) (hH _)
        (Metric.mem_ball_self hR) _ (hB hz)
      intro y hy
      have hy' : (↑(y + 1) : ℂ) ∈ Metric.ball ((z + 1).re : ℂ) R := by
        push_cast
        exact hmap hy
      change H (z + 1).re ((y : ℂ) + 1) = H z.re y
      rw [show (y : ℂ) + 1 = ↑(y + 1) by push_cast; rfl, hHreal _ _ hy', hp, hHreal _ _ hy]
    · simp [F, hz]
  · intro x
    change (if (x : ℂ) ∈ strip R then H (x : ℂ).re x else 0) = _
    rw [ite_eq_left (real_mem_strip hR x), Complex.ofReal_re]
    exact hHreal _ _ (Metric.mem_ball_self hR)

/-- The average on one period along the real axis. -/
private noncomputable def average (g : ℂ → ℂ) : ℂ := ∫ x : ℝ in (0 : ℝ)..1, g x

private lemma coeff_zero_eq_average (g : ℂ → ℂ) : coeff g 0 = average g := by
  simp [coeff, mode, average]

private lemma realAxis_continuous {r : ℝ} {g : ℂ → ℂ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (strip r)) : Continuous (fun x : ℝ ↦ g x) :=
  continuousOn_univ.mp <| hg.continuousOn.comp Complex.continuous_ofReal.continuousOn
    (fun x _ ↦ real_mem_strip hr x)

private lemma average_of_real {g : ℂ → ℂ} {v : ℝ → ℝ} (hv : Continuous v)
    (h : ∀ x : ℝ, g x = (v x : ℂ)) : average g = Complex.ofReal (∫ x in (0 : ℝ)..1, v x) := by
  unfold average
  simp_rw [h]
  exact Complex.ofRealCLM.intervalIntegral_comp_comm (hv.intervalIntegrable 0 1)

private lemma average_real {g : ℂ → ℂ} (hg : Continuous fun x : ℝ ↦ g x)
    (hreal : ∀ x : ℝ, conj (g x) = g x) : conj (average g) = average g := by
  have he := average_of_real (Complex.continuous_re.comp hg)
    (fun x ↦ (Complex.conj_eq_iff_re.mp (hreal x)).symm)
  rw [he, Complex.conj_ofReal]

private lemma average_norm_le {g : ℂ → ℂ} {M : ℝ} (h : ∀ x : ℝ, ‖g x‖ ≤ M) :
    ‖average g‖ ≤ M := by
  simpa [average] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun x : ℝ ↦ g x) (fun x _ ↦ h x)

private lemma average_weighted_residual {α c r : ℝ} {f : ℝ → ℝ} {F u : ℂ → ℂ}
    (hr : 0 < r) (hf : Continuous f) (hfper : Function.Periodic f 1)
    (hfmean : (∫ x in (0 : ℝ)..1, f x) = 0) (hF : ∀ x : ℝ, F x = f x)
    (hu : DifferentiableOn ℂ u (strip r)) (hper : Function.Periodic u 1)
    (hreal : ∀ x : ℝ, conj (u x) = u x) :
    average (fun z ↦ (1 + deriv u z) * residual α c F u z) = 0 := by
  let q (x : ℝ) := x + (u x).re
  have huR := smooth_real_restriction hr hu
  have hq : ContDiff ℝ 1 q := contDiff_id.add (huR.of_le (by norm_num))
  have hqderiv (x : ℝ) : deriv q x = 1 + deriv (fun x : ℝ ↦ (u x).re) x :=
    ((hasDerivAt_id' x).add ((huR.differentiable (by simp) x).hasDerivAt)).deriv
  have hqper (x : ℝ) : q (x + 1) = q x + 1 := by
    have h := hper (x : ℂ)
    change u ((x : ℂ) + 1) = u x at h
    dsimp [q]
    rw [Complex.ofReal_add, Complex.ofReal_one, h]
    ring
  let g (x : ℝ) := (q (x + α) - 2 * q x + q (x - α) - c * f (q x)) * deriv q x
  have hc : Continuous g := by
    have hqc := hq.continuous
    have hqd := hq.continuous_deriv_one
    dsimp only [g]
    fun_prop
  have he := average_of_real hc (g := fun z ↦ (1 + deriv u z) * residual α c F u z) (by
    intro x
    have hE := residual_real (α := α) (c := c) hF hreal x
    have hder := ofReal_deriv_restriction hr hu hreal x
    rw [hE, ← hder]
    change _ = (↑(g x) : ℂ)
    simp only [g, hqderiv, q]
    push_cast
    ring)
  rw [he, weighted_residual_mean_zero hf hfper hfmean hq hqper, Complex.ofReal_zero]

private lemma norm_near_one {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 4) :
    (3 : ℝ) / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 5 / 4 := by
  have h₁ := norm_sub_le z (1 : ℂ)
  have h₂ := norm_sub_le (z - 1) (-1 : ℂ)
  have h₃ := norm_sub_le (z - 1) z
  simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one, sub_sub_cancel_left] at h₂ h₃
  constructor <;> linarith

private lemma real_near_one {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 4) :
    (3 : ℝ) / 4 ≤ z.re ∧ z.re ≤ 5 / 4 := by
  have h := Complex.abs_re_le_norm (z - 1)
  simp only [Complex.sub_re, Complex.one_re] at h
  have ha := abs_le.mp (h.trans hz)
  constructor <;> linarith

private lemma normalize_firstDifference {α t W : ℝ} {w h : ℂ → ℂ} (ht : 0 < t)
    (hw : DifferentiableOn ℂ w (strip t)) (hpw : Function.Periodic w 1)
    (hrw : ∀ x : ℝ, conj (w x) = w x) (hW : ∀ z ∈ strip t, ‖w z‖ ≤ W)
    (hh : DifferentiableOn ℂ h (strip t)) (hph : Function.Periodic h 1)
    (hrh : ∀ x : ℝ, conj (h x) = h x) (hclose : ∀ z ∈ strip t, ‖h z - 1‖ ≤ 1 / 4) :
    ∃ k : ℂ, let g := fun z ↦ (w z - k) / (h z * h (z + α))
      DifferentiableOn ℂ g (strip t) ∧ Function.Periodic g 1 ∧
      (∀ x : ℝ, conj (g x) = g x) ∧ average g = 0 ∧ ∀ z ∈ strip t, ‖g z‖ ≤ 10 * W := by
  let p (z : ℂ) := h z * h (z + α)
  have hp (z : ℂ) (hz : z ∈ strip t) : (3 / 4 : ℝ) ^ 2 ≤ ‖p z‖ := by
    change _ ≤ ‖h z * h (z + α)‖
    rw [norm_mul, sq]
    exact mul_le_mul (norm_near_one (hclose z hz)).1
      (norm_near_one (hclose _ (real_add_mem_strip hz α))).1 (by norm_num) (norm_nonneg _)
  have hnz (z : ℂ) (hz : z ∈ strip t) : p z ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < (3 / 4) ^ 2).trans_le (hp z hz))
  have hpDiff : DifferentiableOn ℂ p (strip t) := hh.mul <| hh.comp (by fun_prop)
    (fun _ hz ↦ real_add_mem_strip hz α)
  have hpPer : Function.Periodic p 1 := by
    intro z
    dsimp [p]
    rw [hph z, add_right_comm z 1, hph (z + α)]
  have hpreal (x : ℝ) : conj (p x) = p x := by
    dsimp [p]
    rw [map_mul, hrh, ← Complex.ofReal_add, hrh]
  have hb (z : ℂ) (hz : z ∈ strip t) : ‖(p z)⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_eq_one_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr (hnz z hz))).2
    linarith only [hp z hz]
  let b (z : ℂ) := (p z)⁻¹
  let A := average b
  let B := average (fun z ↦ w z * b z)
  have hbDiff : DifferentiableOn ℂ b (strip t) := hpDiff.inv hnz
  have hbReal (x : ℝ) : conj (b x) = b x := by simp only [b, map_inv₀, hpreal]
  have hbc := realAxis_continuous ht hbDiff
  have hWc := realAxis_continuous ht hw
  have hAreal : conj A = A := average_real hbc hbReal
  have hBreal : conj B = B :=
    average_real (hWc.mul hbc) (fun x ↦ by simp only [map_mul, hrw, hbReal])
  have hAr : A = Complex.ofReal (∫ x in (0 : ℝ)..1, (b x).re) :=
    average_of_real (Complex.continuous_re.comp hbc) (fun x ↦ (conj_eq_iff_re.mp (hbReal x)).symm)
  have hAlo : 1 / 2 ≤ A.re := by
    rw [hAr, Complex.ofReal_re]
    have hpos (x : ℝ) : 1 / 2 ≤ (b x).re := by
      have hx := real_mem_strip ht x
      have h₀ := real_near_one (hclose _ hx)
      have h₁ := real_near_one (hclose _ (real_mem_strip ht (x + α)))
      have h₀r := (conj_eq_iff_re.mp (hrh x)).symm
      have h₁r := (conj_eq_iff_re.mp (hrh (x + α))).symm
      rw [Complex.ofReal_add] at h₁r h₁
      change 1 / 2 ≤ ((h x * h ((x : ℂ) + α))⁻¹).re
      rw [h₀r, h₁r, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_re]
      rw [inv_eq_one_div]
      have hpos' : 0 < (h x).re * (h ((x : ℂ) + α)).re := mul_pos (by linarith) (by linarith)
      apply (le_div_iff₀ hpos').2
      linarith only [mul_le_mul h₀.2 h₁.2 ((by norm_num : 0 ≤ (3 : ℝ) / 4).trans h₁.1)
        (by norm_num)]
    simpa [intervalIntegral.integral_const] using intervalIntegral.integral_mono_on
      (μ := MeasureTheory.volume)
      (by norm_num : (0 : ℝ) ≤ 1)
      (continuous_const.intervalIntegrable 0 1)
      ((Complex.continuous_re.comp hbc).intervalIntegrable 0 1) (fun x _ ↦ hpos x)
  have hAnorm : 1 / 2 ≤ ‖A‖ := hAlo.trans (Complex.re_le_norm A)
  have hA : A ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hAnorm)
  have hBn : ‖B‖ ≤ 2 * W := average_norm_le fun x ↦ by
    rw [norm_mul, mul_comm 2]
    exact mul_le_mul (hW _ (real_mem_strip ht x)) (hb _ (real_mem_strip ht x))
      (norm_nonneg _) ((norm_nonneg _).trans (hW _ (real_mem_strip ht x)))
  let k := B / A
  have hk : ‖k‖ ≤ 4 * W := by
    rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hA)).2
    have hW₀ := (norm_nonneg _).trans (hW _ (real_mem_strip ht 0))
    linarith only [hBn, mul_le_mul_of_nonneg_left hAnorm (by positivity : 0 ≤ 4 * W)]
  refine ⟨k, (hw.sub (differentiableOn_const k)).div hpDiff hnz, ?_, ?_, ?_, ?_⟩
  · intro z
    change (w (z + 1) - k) / p (z + 1) = (w z - k) / p z
    rw [hpw, hpPer]
  · intro x
    change conj ((w x - k) / p x) = _
    simp only [k, map_div₀, map_sub, hrw, hAreal, hBreal, hpreal, p]
  · change average (fun z ↦ (w z - k) / p z) = 0
    unfold average
    change (∫ x : ℝ in (0 : ℝ)..1, (w x - k) * b x) = 0
    simp_rw [sub_mul]
    change (∫ x : ℝ in (0 : ℝ)..1, w x * b x - k * b x) = 0
    have h₁ : IntervalIntegrable (fun x : ℝ ↦ w x * b x) MeasureTheory.volume 0 1 :=
      (hWc.mul hbc).intervalIntegrable 0 1
    have h₂ : IntervalIntegrable (fun x : ℝ ↦ k * b x) MeasureTheory.volume 0 1 :=
      (continuous_const.mul hbc).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul]
    change B - B / A * A = 0
    rw [div_mul_cancel₀ _ hA, sub_self]
  · intro z hz
    change ‖(w z - k) / p z‖ ≤ _
    rw [div_eq_mul_inv, norm_mul]
    exact (mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hW _ hz) hk)) (hb _ hz)
      (norm_nonneg _) (by linarith [(norm_nonneg _).trans (hW _ hz)])).trans_eq (by ring)

/-- The uniform constant in the first-difference estimate. -/
private noncomputable def inverseConstant (D : ℝ) : ℝ :=
  6 / (D * Real.pi ^ 3) * ∑' n : ℤ, 1 / (n : ℝ) ^ 2

private lemma inverseConstant_nonneg {D : ℝ} (hD : 0 < D) : 0 ≤ inverseConstant D := by
  unfold inverseConstant
  exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)

private lemma mode_neg_arg (n : ℤ) (x : ℝ) : mode n (↑(-x) : ℂ) = mode (-n) (x : ℂ) := by
  unfold mode
  push_cast
  congr 1
  ring

private lemma solve_backwardDifference {α D r t M : ℝ} (hD : 0 < D)
    (hdiv : ∀ n : ℤ, n ≠ 0 → D / |(n : ℝ)| ≤ ‖mode n α - 1‖)
    (ht : 0 < t) (htr : t < r) (hM : 0 ≤ M) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (strip r)) (hp : Function.Periodic g 1)
    (hreal : ∀ x : ℝ, conj (g x) = g x) (hmean : average g = 0)
    (hb : ∀ z ∈ strip r, ‖g z‖ ≤ M) :
    ∃ w : ℂ → ℂ, DifferentiableOn ℂ w (strip t) ∧ Function.Periodic w 1 ∧
      (∀ x : ℝ, conj (w x) = w x) ∧ (∀ z ∈ strip t, w z - w (z - α) = g z) ∧
      ∀ z ∈ strip t, ‖w z‖ ≤ inverseConstant D * M / (r - t) ^ 3 := by
  have hh (n : ℤ) (hn : n ≠ 0) : D / |(n : ℝ)| ≤ ‖mode n (↑(-α) : ℂ) - 1‖ := by
    simpa only [mode_neg_arg, Int.cast_neg, abs_neg] using hdiv (-n) (neg_ne_zero.mpr hn)
  obtain ⟨v, hv, hvp, hvr, hve, hvb⟩ := solve_firstDifference hD hh ht htr hM
    hg hp hreal ((coeff_zero_eq_average _).trans hmean) hb
  exact ⟨-v, hv.neg, fun z ↦ congrArg Neg.neg (hvp z), fun x ↦ by simp [hvr x],
    fun z hz ↦ by simpa [sub_eq_add_neg, add_comm] using hve z hz,
    fun z hz ↦ by simpa [inverseConstant] using hvb z hz⟩

private lemma construct_correction {α D r δ ε : ℝ} {h E : ℂ → ℂ} (hD : 0 < D)
    (hdiv : ∀ n : ℤ, n ≠ 0 → D / |(n : ℝ)| ≤ ‖mode n α - 1‖)
    (hδ : 0 < δ) (hr : 0 < r - 2 * δ) (hε : 0 ≤ ε)
    (hh : DifferentiableOn ℂ h (strip r)) (hhp : Function.Periodic h 1)
    (hhr : ∀ x : ℝ, conj (h x) = h x) (hclose : ∀ z ∈ strip r, ‖h z - 1‖ ≤ 1 / 4)
    (he : DifferentiableOn ℂ E (strip r)) (hep : Function.Periodic E 1)
    (her : ∀ x : ℝ, conj (E x) = E x) (heb : ∀ z ∈ strip r, ‖E z‖ ≤ ε)
    (hme : average (fun z ↦ h z * E z) = 0) :
    ∃ v : ℂ → ℂ, DifferentiableOn ℂ v (strip (r - 2 * δ)) ∧ Function.Periodic v 1 ∧
      (∀ x : ℝ, conj (v x) = v x) ∧
      (∀ z ∈ strip (r - 2 * δ),
        h z * h (z + α) * (v (z + α) - v z) -
          h (z - α) * h z * (v z - v (z - α)) = -(h z * E z)) ∧
      ∀ z ∈ strip (r - 2 * δ), ‖v z‖ ≤ 20 * inverseConstant D ^ 2 * ε / δ ^ 6 := by
  have hK := inverseConstant_nonneg hD
  have ht : 0 < r - δ := by linarith
  have htr : r - δ < r := by linarith
  have hb (z : ℂ) (hz : z ∈ strip r) : ‖-(h z * E z)‖ ≤ 2 * ε := by
    rw [norm_neg, norm_mul]
    exact mul_le_mul ((norm_near_one (hclose z hz)).2.trans (by norm_num)) (heb z hz)
      (norm_nonneg _) (by norm_num)
  have hmean : average (fun z ↦ -(h z * E z)) = 0 := by
    unfold average at *
    rw [intervalIntegral.integral_neg, hme, neg_zero]
  obtain ⟨w, hw, hwp, hwr, hwe, hwb⟩ := solve_backwardDifference hD hdiv ht htr
    (by positivity : 0 ≤ 2 * ε) (hh.mul he).neg (fun z ↦ congrArg Neg.neg ((hhp.mul hep) z))
    (fun x ↦ by
      change conj (-(h x * E x)) = -(h x * E x)
      simp only [map_neg, map_mul, hhr, her]) hmean hb
  let W := inverseConstant D * (2 * ε) / δ ^ 3
  have hwb' (z : ℂ) (hz : z ∈ strip (r - δ)) : ‖w z‖ ≤ W := by
    simpa [W] using hwb z hz
  have hsub : strip (r - δ) ⊆ strip r := fun z hz ↦ lt_trans hz htr
  obtain ⟨k, hg, hgp, hgr, hgm, hgb⟩ := normalize_firstDifference (α := α) ht hw hwp hwr
    hwb' (hh.mono hsub) hhp hhr (fun z hz ↦ hclose z (hsub hz))
  have hW : 0 ≤ W := by positivity
  have hsmaller : r - 2 * δ < r - δ := by linarith
  obtain ⟨v, hv, hvp, hvr, hve, hvb⟩ := solve_firstDifference hD hdiv hr hsmaller
    (by positivity : 0 ≤ 10 * W) hg hgp hgr ((coeff_zero_eq_average _).trans hgm) hgb
  refine ⟨v, hv, hvp, hvr, ?_, ?_⟩
  · intro z hz
    have hz' : z - (α : ℂ) ∈ strip (r - 2 * δ) := by
      simpa [sub_eq_add_neg] using real_add_mem_strip hz (-α)
    have hn (x : ℂ) (hx : x ∈ strip r) : h x ≠ 0 :=
      norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (norm_near_one (hclose x hx)).1)
    have hzc : z ∈ strip r := hsub (lt_trans hz hsmaller)
    have hz'c : z - (α : ℂ) ∈ strip r := hsub (lt_trans hz' hsmaller)
    have heq (x : ℂ) (hx : x ∈ strip (r - 2 * δ)) (hx' : x ∈ strip r) :
        h x * h (x + α) * (v (x + α) - v x) = w x - k := by
      rw [mul_comm, hve x hx]
      exact div_mul_cancel₀ _ (mul_ne_zero (hn x hx') (hn _ (real_add_mem_strip hx' α)))
    have heqPrev := heq (z - α) hz' hz'c
    rw [sub_add_cancel] at heqPrev
    rw [heq z hz hzc, heqPrev]
    rw [sub_sub_sub_cancel_right]
    exact hwe z (lt_trans hz hsmaller)
  · intro z hz
    have hδ' : r - δ - (r - 2 * δ) = δ := by ring
    refine (hvb z hz).trans_eq ?_
    rw [hδ']
    change inverseConstant D * (10 * W) / δ ^ 3 = _
    unfold W
    field_simp
    ring

private lemma convex_strip (r : ℝ) : Convex ℝ (strip r) := by
  have he : strip r = Complex.imCLM.toLinearMap ⁻¹' Ioo (-r) r := by
    ext z
    change |z.im| < r ↔ -r < z.im ∧ z.im < r
    exact abs_lt
  rw [he]
  exact (convex_Ioo (-r) r).linear_preimage Complex.imCLM.toLinearMap

private lemma norm_taylor_remainder {R L : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (strip R)) (hL : ∀ z ∈ strip R, ‖deriv (deriv F) z‖ ≤ L)
    {z w : ℂ} (hz : z ∈ strip R) (hw : w ∈ strip R) :
    ‖F w - F z - deriv F z * (w - z)‖ ≤ L * ‖w - z‖ ^ 2 := by
  have hc := convex_strip R
  let s := segment ℝ z w
  have hs : s ⊆ strip R := hc.segment_subset hz hw
  have hsBall : s ⊆ Metric.closedBall z ‖w - z‖ :=
    (convex_closedBall z ‖w - z‖).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
      (by rw [Metric.mem_closedBall, dist_eq_norm])
  let G (y : ℂ) := F y - deriv F z * y
  have hG (y : ℂ) (hy : y ∈ s) : HasDerivAt G (deriv F y - deriv F z) y := by
    convert ((diffAt_on_strip hF (hs hy)).hasDerivAt.sub
      ((hasDerivAt_id' y).const_mul (deriv F z))) using 1
    simp
  have hL₀ := (norm_nonneg _).trans (hL z hz)
  have hGb (y : ℂ) (hy : y ∈ s) : ‖deriv G y‖ ≤ L * ‖w - z‖ := by
    rw [(hG y hy).deriv]
    have h := hc.norm_image_sub_le_of_norm_deriv_le
      (fun x hx ↦ diffAt_on_strip (hF.deriv (isOpen_strip R)) hx) hL hz (hs hy)
    have hd : ‖y - z‖ ≤ ‖w - z‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hsBall hy
    exact h.trans (mul_le_mul_of_nonneg_left hd hL₀)
  have h := (convex_segment z w).norm_image_sub_le_of_norm_deriv_le
    (fun y hy ↦ (hG y hy).differentiableAt) hGb
    (left_mem_segment ℝ z w) (right_mem_segment ℝ z w)
  convert h using 1
  · congr 1
    dsimp [G]
    ring
  · ring

private lemma bound_periodic_strip {R r : ℝ} {F : ℂ → ℂ} (hR : r < R)
    (hF : DifferentiableOn ℂ F (strip R)) (hper : Function.Periodic F 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ strip r, ‖F z‖ ≤ M := by
  let K := Icc (0 : ℝ) 1 ×ℂ Icc (-r) r
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hsub : K ⊆ strip R := fun z hz ↦ (abs_le.mpr (mem_reProdIm.mp hz).2).trans_lt hR
  obtain ⟨M, hM⟩ := hK.bddAbove_image (hF.continuousOn.norm.mono hsub)
  refine ⟨max 1 M, (zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_left _ _), fun z hz ↦ ?_⟩
  let n : ℤ := ⌊z.re⌋
  have hmem : z - (n : ℂ) ∈ K := by
    apply mem_reProdIm.mpr
    simp only [Complex.sub_re, Complex.intCast_re, Complex.sub_im, Complex.intCast_im, sub_zero]
    exact ⟨⟨sub_nonneg.mpr (Int.floor_le _), by linarith only [Int.lt_floor_add_one z.re]⟩,
      abs_le.mp (le_of_lt hz)⟩
  have hpe := hper.sub_int_mul_eq (x := z) n
  simp only [mul_one] at hpe
  rw [← hpe]
  exact (hM ⟨_, hmem, rfl⟩).trans (le_max_right _ _)

private lemma add_mem_strip_of_norm {r R B : ℝ} {z v : ℂ} (hz : z ∈ strip r)
    (hv : ‖v‖ ≤ B) (hR : r + B ≤ R) : z + v ∈ strip R := by
  change |(z + v).im| < R
  rw [Complex.add_im]
  exact (abs_add_le _ _).trans_lt <| by
    linarith only [show |z.im| < r from hz, (Complex.abs_im_le_norm v).trans hv, hR]

/-- A constant dominating the linear correction and quadratic error bounds. -/
private noncomputable def stepConstant (D L : ℝ) : ℝ :=
  let A := 40 * inverseConstant D ^ 2
  1 + A + L * A ^ 2

private lemma newton_step {α D c R r δ ε B L : ℝ} {f : ℝ → ℝ} {F u : ℂ → ℂ}
    (hD : 0 < D) (hdiv : ∀ n : ℤ, n ≠ 0 → D / |(n : ℝ)| ≤ ‖mode n α - 1‖)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r - 3 * δ) (hε : 0 ≤ ε) (hc : |c| ≤ 1) (hL₀ : 0 ≤ L)
    (hcorr : stepConstant D L * ε / δ ^ 12 ≤ B) (hroom : r + B + B ≤ R)
    (hf : Continuous f) (hfper : Function.Periodic f 1)
    (hfmean : ∫ x in (0 : ℝ)..1, f x = 0) (hFre : ∀ x : ℝ, F x = f x)
    (hFp : Function.Periodic F 1) (hF : DifferentiableOn ℂ F (strip R))
    (hL : ∀ z ∈ strip R, ‖deriv (deriv F) z‖ ≤ L)
    (hu : DifferentiableOn ℂ u (strip r)) (hup : Function.Periodic u 1)
    (hur : ∀ x : ℝ, conj (u x) = u x) (hub : ∀ z ∈ strip r, ‖u z‖ ≤ B)
    (hus : ∀ z ∈ strip r, ‖deriv u z‖ ≤ 1 / 4)
    (he : ∀ z ∈ strip r, ‖residual α c F u z‖ ≤ ε) :
    ∃ d : ℂ → ℂ, DifferentiableOn ℂ d (strip (r - 3 * δ)) ∧ Function.Periodic d 1 ∧
      (∀ x : ℝ, conj (d x) = d x) ∧
      (∀ z ∈ strip (r - 3 * δ), ‖d z‖ ≤ stepConstant D L * ε / δ ^ 12) ∧
      (∀ z ∈ strip (r - 3 * δ), ‖deriv d z‖ ≤ stepConstant D L * ε / δ ^ 12) ∧
      ∀ z ∈ strip (r - 3 * δ), ‖residual α c F (u + d) z‖ ≤ stepConstant D L * ε ^ 2 / δ ^ 12 := by
  let h (z : ℂ) := 1 + deriv u z
  let E := residual α c F u
  let A := 40 * inverseConstant D ^ 2
  let C := stepConstant D L
  have hA : 0 ≤ A := by positivity
  have hAC : A ≤ C := by
    change A ≤ 1 + A + L * A ^ 2
    linarith only [mul_nonneg hL₀ (sq_nonneg A)]
  have hr₀ : 0 < r := by linarith
  have hmap (z : ℂ) (hz : z ∈ strip r) : z + u z ∈ strip R :=
    add_mem_strip_of_norm hz (hub z hz) (by linarith [(norm_nonneg _).trans (hub z hz)])
  have hEd (z : ℂ) (hz : z ∈ strip r) := residual_hasDerivAt (α := α) (c := c) hF hu hmap hz
  have hE : DifferentiableOn ℂ E (strip r) :=
    fun z hz ↦ (hEd z hz).differentiableAt.differentiableWithinAt
  have hhr (x : ℝ) : conj (h x) = h x := by
    dsimp [h]
    rw [← ofReal_deriv_restriction hr₀ hu hur, map_add, map_one, Complex.conj_ofReal]
  have hhb (z : ℂ) (hz : z ∈ strip r) : ‖h z - 1‖ ≤ 1 / 4 := by simpa [h] using hus z hz
  have hhp : Function.Periodic h 1 :=
    fun z ↦ congrArg (fun a ↦ 1 + a) (deriv_periodic_complex hup z)
  have hhd : DifferentiableOn ℂ h (strip r) :=
    (differentiableOn_const 1).add (hu.deriv (isOpen_strip r))
  have hEr (x : ℝ) : conj (E x) = E x := by
    dsimp only [E]
    rw [residual_real hFre hur, Complex.conj_ofReal]
  obtain ⟨v, hv, hvp, hvr, hve, hvb⟩ := construct_correction hD hdiv hδ (by linarith) hε
    hhd hhp hhr hhb hE (residual_periodic hFp hup) hEr he
    (average_weighted_residual hr₀ hf hfper hfmean hFre hu hup hur)
  let d (z : ℂ) := h z * v z
  have hsmall : strip (r - 2 * δ) ⊆ strip r := fun _ hz ↦
    lt_trans hz (show r - 2 * δ < r by linarith)
  have hsmall' : strip (r - 3 * δ) ⊆ strip (r - 2 * δ) := fun _ hz ↦
    lt_trans hz (show r - 3 * δ < r - 2 * δ by linarith)
  have hd : DifferentiableOn ℂ d (strip (r - 2 * δ)) :=
    (hhd.mono hsmall).mul hv
  have hdb (z : ℂ) (hz : z ∈ strip (r - 2 * δ)) : ‖d z‖ ≤ A * ε / δ ^ 6 := by
    change ‖h z * v z‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul ((norm_near_one (hhb z (hsmall hz))).2.trans (by norm_num : 5 / 4 ≤ (2 : ℝ)))
      (hvb z hz) (norm_nonneg _) (by norm_num)).trans_eq ?_
    dsimp [A]
    ring
  have hpow {k : ℕ} (hk : k ≤ 12) : δ ^ 12 ≤ δ ^ k :=
    pow_le_pow_of_le_one hδ.le hδ₁ hk
  have hbound {k : ℕ} (hk : k ≤ 12) : A * ε / δ ^ k ≤ C * ε / δ ^ 12 :=
    (div_le_div_of_nonneg_left (mul_nonneg hA hε) (by positivity) (hpow hk)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hε) (by positivity))
  have hdu (z : ℂ) (hz : z ∈ strip (r - 3 * δ)) : ‖d z‖ ≤ C * ε / δ ^ 12 :=
    (hdb z (hsmall' hz)).trans (hbound (by decide : 6 ≤ 12))
  refine ⟨d, hd.mono hsmall', hhp.mul hvp,
    fun x ↦ by simp only [d, map_mul, hhr, hvr], hdu, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ strip (r - 2 * δ - δ) := by
      rwa [show r - 2 * δ - δ = r - 3 * δ by ring]
    calc
      _ ≤ A * ε / δ ^ 6 / δ := strip_deriv_le hδ hd hdb hz'
      _ = A * ε / δ ^ 7 := by rw [div_div, pow_succ δ 6]
      _ ≤ _ := hbound (by decide : 7 ≤ 12)
  · intro z hz
    have hz₀ := hsmall (hsmall' hz)
    have hz' : z ∈ strip (r - δ) := lt_trans hz (show r - 3 * δ < r - δ by linarith)
    have hne : h z ≠ 0 := norm_pos_iff.mp
      ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (norm_near_one (hhb z hz₀)).1)
    let a := (c : ℂ) * deriv F (z + u z)
    have hlin : E z + (d (z + α) - 2 * d z + d (z - α) - a * d z) = deriv E z * v z := by
      have hfact := weighted_linearization (h (z - α)) (h z) (h (z + α))
        (v (z - α)) (v z) (v (z + α)) a
      have hE' : h (z + α) - 2 * h z + h (z - α) - a * h z = deriv E z := by
        change _ = deriv (residual α c F u) z
        rw [(hEd z hz₀).deriv]
        dsimp [h, a]
        ring
      rw [hE', hve z (hsmall' hz)] at hfact
      apply mul_left_cancel₀ hne
      dsimp [d]
      linear_combination hfact
    have hw : z + (u z + d z) ∈ strip R := add_mem_strip_of_norm hz₀
      ((norm_add_le ..).trans (add_le_add (hub z hz₀) ((hdu z hz).trans hcorr))) (by linarith)
    let T := F (z + (u z + d z)) - F (z + u z) - deriv F (z + u z) * d z
    have hT : ‖T‖ ≤ L * ‖d z‖ ^ 2 := by
      have hb := norm_taylor_remainder hF hL (hmap z hz₀) hw
      rwa [show z + (u z + d z) - (z + u z) = d z by ring] at hb
    have heq : residual α c F (u + d) z = deriv E z * v z - (c : ℂ) * T := by
      rw [← hlin]
      dsimp [residual, E, T, a]
      ring
    rw [heq]
    have hder := strip_deriv_le hδ hE he hz'
    have hv' : ‖v z‖ ≤ A * ε / δ ^ 6 := (hvb z (hsmall' hz)).trans (by
      apply div_le_div_of_nonneg_right _ (by positivity)
      dsimp [A]
      nlinarith [mul_nonneg (sq_nonneg (inverseConstant D)) hε])
    have herr₁ : ‖deriv E z * v z‖ ≤ A * ε ^ 2 / δ ^ 12 := by
      rw [norm_mul]
      refine (mul_le_mul hder hv' (norm_nonneg _) (by positivity)).trans ?_
      calc
        ε / δ * (A * ε / δ ^ 6) = A * ε ^ 2 / δ ^ 7 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (hpow (by decide))
    have herr₂ : ‖(c : ℂ) * T‖ ≤ L * A ^ 2 * ε ^ 2 / δ ^ 12 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul hc hT (norm_nonneg _) (by norm_num)).trans ?_
      rw [one_mul]
      calc
        L * ‖d z‖ ^ 2 ≤ L * (A * ε / δ ^ 6) ^ 2 := by gcongr; exact hdb z (hsmall' hz)
        _ = _ := by rw [div_pow, ← pow_mul]; ring
    refine (norm_sub_le ..).trans ((add_le_add herr₁ herr₂).trans ?_)
    dsimp [C, stepConstant, A] at *
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg ε]

/-- A periodic approximation on a strip with bounds on its amplitude, slope, and residual. -/
private structure Approximation (α c : ℝ) (F : ℂ → ℂ) (r b ε : ℝ) where
  u : ℂ → ℂ
  holomorphic : DifferentiableOn ℂ u (strip r)
  periodic : Function.Periodic u 1
  real : ∀ x : ℝ, conj (u x) = u x
  norm_le : ∀ z ∈ strip r, ‖u z‖ ≤ b
  norm_deriv_le : ∀ z ∈ strip r, ‖deriv u z‖ ≤ b
  norm_residual_le : ∀ z ∈ strip r, ‖residual α c F u z‖ ≤ ε

open Filter
open scoped Topology

private lemma iterate_newton {α D R L M : ℝ} {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hD : 0 < D) (hdiv : ∀ n : ℤ, n ≠ 0 → D / |(n : ℝ)| ≤ ‖mode n α - 1‖)
    (hR : 0 < R) (hL₀ : 0 ≤ L) (hM : 0 < M)
    (hf : Continuous f) (hfper : Function.Periodic f 1) (hfmean : ∫ x in (0 : ℝ)..1, f x = 0)
    (hFre : ∀ x : ℝ, F x = f x) (hFp : Function.Periodic F 1)
    (hF : DifferentiableOn ℂ F (strip R)) (hL : ∀ z ∈ strip R, ‖deriv (deriv F) z‖ ≤ L)
    (hFb : ∀ z ∈ strip R, ‖F z‖ ≤ M) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, |c| < c₀ →
      ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ StrictMono q ∧
        Function.Periodic (fun t => q t - t) 1 ∧
        ∀ t : ℝ, q (t + α) - 2 * q t + q (t - α) = c * f (q t) := by
  let b := min (R / 4) (1 / 4)
  have hb₀ : 0 < b := lt_min (by positivity) (by norm_num)
  have hb₁ : b ≤ 1 / 4 := min_le_right _ _
  have hbR : 4 * b ≤ R := by linarith only [min_le_left (R / 4) (1 / 4 : ℝ)]
  let w := b / 6
  have hw : 0 < w := by positivity
  let C := stepConstant D L
  have hC : 0 < C := by unfold C stepConstant; positivity
  let A := C / w ^ 12
  have hA : 0 < A := by positivity
  let e := min (b / (2 * A)) (1 / ((2 : ℝ) ^ 13 * A))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have hAe : A * e ≤ b / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * A)).mp (min_le_left (b / (2 * A))
      (1 / ((2 : ℝ) ^ 13 * A)))
    change e * (2 * A) ≤ b at hh
    linarith only [hh]
  have hAe' : A * e ≤ 1 / (2 : ℝ) ^ 13 := by
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ 13)).mpr
    have hh := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ 13 * A)).mp
      (min_le_right (b / (2 * A)) (1 / ((2 : ℝ) ^ 13 * A)))
    change e * (2 ^ 13 * A) ≤ 1 at hh
    linarith only [hh]
  refine ⟨min 1 (e / M), lt_min zero_lt_one (by positivity), fun c hc ↦ ?_⟩
  have hc₁ : |c| ≤ 1 := hc.le.trans (min_le_left _ _)
  have hce : |c| * M ≤ e := (le_div_iff₀ hM).mp (hc.le.trans (min_le_right _ _))
  let r (n : ℕ) := b + b / (2 : ℝ) ^ n
  let δ (n : ℕ) := w / (2 : ℝ) ^ n
  let t (n : ℕ) := b - b / (2 : ℝ) ^ n
  let ε (n : ℕ) := e / ((2 : ℝ) ^ n) ^ 13
  have hbase (n : ℕ) : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hr (n : ℕ) : b < r n := lt_add_of_pos_right _ (div_pos hb₀ (by positivity))
  have hr' (n : ℕ) : r n ≤ 2 * b := by
    have h := (div_le_self hb₀.le (hbase n) : b / (2 : ℝ) ^ n ≤ b)
    dsimp [r]
    linarith
  have ht (n : ℕ) : t n ≤ b := by dsimp [t]; exact sub_le_self _ (by positivity)
  have ht' (n : ℕ) : t (n + 1) = t n + b / (2 * (2 : ℝ) ^ n) := by
    dsimp [t]
    rw [pow_succ]
    field_simp
    ring
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ₁ (n : ℕ) : δ n ≤ 1 := by
    refine (div_le_self hw.le (hbase n)).trans ?_
    dsimp [w]
    linarith
  have hrs (n : ℕ) : r (n + 1) = r n - 3 * δ n := by
    dsimp [r, δ, w]
    rw [pow_succ]
    field_simp
    ring
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hbnd (n : ℕ) : C * ε n / δ n ^ 12 = A * e / (2 : ℝ) ^ n := by
    dsimp [ε, δ, A]
    rw [div_pow]
    have hp := pow_succ ((2 : ℝ) ^ n) 12
    change ((2 : ℝ) ^ n) ^ 13 = ((2 : ℝ) ^ n) ^ 12 * 2 ^ n at hp
    rw [hp]
    field_simp
  have hcStep (n : ℕ) : C * ε n / δ n ^ 12 ≤ b / (2 * (2 : ℝ) ^ n) := by
    rw [hbnd, ← div_div]
    exact div_le_div_of_nonneg_right hAe (by positivity)
  have heStep (n : ℕ) : C * (ε n) ^ 2 / δ n ^ 12 ≤ ε (n + 1) := by
    calc
      _ = (C * ε n / δ n ^ 12) * ε n := by ring
      _ ≤ (1 / (2 : ℝ) ^ 13) * ε n := by
        rw [hbnd]
        exact mul_le_mul_of_nonneg_right ((div_le_self (by positivity) (hbase n)).trans hAe')
          (hε n).le
      _ = _ := by dsimp [ε]; rw [pow_succ (2 : ℝ) n, mul_pow]; ring
  let State := fun n ↦ Approximation α c F (r n) (t n) (ε n)
  let hinit : State 0 := by
    refine ⟨0, differentiableOn_const 0, fun _ ↦ rfl, fun _ ↦ by simp,
      fun _ _ ↦ by simp [t], fun _ _ ↦ by simp [t], ?_⟩
    intro z hz
    have hz' : z ∈ strip R := lt_trans hz ((hr' 0).trans_lt (by linarith))
    simpa [residual, ε, Complex.norm_real, Real.norm_eq_abs] using
      (mul_le_mul_of_nonneg_left (hFb z hz') (abs_nonneg c)).trans hce
  have hnext (n : ℕ) (u : State n) : ∃ v : State (n + 1),
      ∀ z ∈ strip b, ‖v.u z - u.u z‖ ≤ b / (2 * (2 : ℝ) ^ n) := by
    have hnewr : 0 < r n - 3 * δ n := by rw [← hrs]; exact hb₀.trans (hr _)
    have hc' : C * ε n / δ n ^ 12 ≤ b := (hcStep n).trans (div_le_self hb₀.le (by
      linarith only [hbase n]))
    have hroom : r n + b + b ≤ R := by linarith only [hr' n, hbR]
    obtain ⟨d, hd, hdp, hdr, hdb, hds, hde⟩ := newton_step hD hdiv (hδ n) (hδ₁ n)
      hnewr (hε n).le hc₁ hL₀ hc' hroom hf hfper hfmean hFre hFp hF hL u.holomorphic
      u.periodic u.real (fun z hz ↦ (u.norm_le z hz).trans (ht n))
      (fun z hz ↦ (u.norm_deriv_le z hz).trans ((ht n).trans hb₁)) u.norm_residual_le
    have hd' : DifferentiableOn ℂ d (strip (r (n + 1))) := by simpa only [hrs] using hd
    have hsub : strip (r (n + 1)) ⊆ strip (r n) := by
      intro z hz
      exact lt_trans hz (show r (n + 1) < r n by rw [hrs]; linarith only [hδ n])
    refine ⟨⟨u.u + d, (u.holomorphic.mono hsub).add hd', u.periodic.add hdp,
      fun x ↦ by simp only [Pi.add_apply, map_add, u.real, hdr], ?_, ?_, ?_⟩, ?_⟩
    · intro z hz
      have hz' : z ∈ strip (r n - 3 * δ n) := by simpa only [hrs] using hz
      exact ((norm_add_le ..).trans (add_le_add (u.norm_le z (hsub hz))
        ((hdb z hz').trans (hcStep n)))).trans_eq (ht' n).symm
    · intro z hz
      have hz' : z ∈ strip (r n - 3 * δ n) := by simpa only [hrs] using hz
      rw [deriv_add (diffAt_on_strip u.holomorphic (hsub hz)) (diffAt_on_strip hd' hz)]
      exact ((norm_add_le ..).trans (add_le_add (u.norm_deriv_le z (hsub hz))
        ((hds z hz').trans (hcStep n)))).trans_eq (ht' n).symm
    · intro z hz
      exact (hde z (by simpa only [hrs] using hz)).trans (heStep n)
    · intro z hz
      have hz' : z ∈ strip (r n - 3 * δ n) := by
        rw [← hrs]
        exact lt_trans hz (hr _)
      simpa only [Pi.add_apply, add_sub_cancel_left] using (hdb z hz').trans (hcStep n)
  let U : (n : ℕ) → State n := Nat.rec hinit (fun n u ↦ Classical.choose (hnext n u))
  let d (n : ℕ) (z : ℂ) := (U (n + 1)).u z - (U n).u z
  have hdb (n : ℕ) (z : ℂ) (hz : z ∈ strip b) : ‖d n z‖ ≤ b / (2 * (2 : ℝ) ^ n) :=
    Classical.choose_spec (hnext n (U n)) z hz
  have hs : Summable (fun n : ℕ ↦ b / (2 * (2 : ℝ) ^ n)) := by
    simpa only [div_div] using summable_geometric_two' b
  let u (z : ℂ) := ∑' n, d n z
  have hsum := tendstoUniformlyOn_tsum_nat hs hdb
  have htel (n : ℕ) : (fun z ↦ ∑ k ∈ Finset.range n, d k z) = (U n).u := by
    funext z
    dsimp only [d]
    rw [Finset.sum_range_sub (fun k ↦ (U k).u z)]
    change (U n).u z - (0 : ℂ) = _
    exact sub_zero _
  rw [funext htel] at hsum
  have hu : DifferentiableOn ℂ u (strip b) :=
    hsum.tendstoLocallyUniformlyOn.differentiableOn (.of_forall fun n ↦
      (U n).holomorphic.mono fun z hz ↦ lt_trans hz (hr n)) (isOpen_strip b)
  have hconv {z : ℂ} (hz : z ∈ strip b) : Tendsto (fun n ↦ (U n).u z) atTop (𝓝 (u z)) :=
    hsum.tendsto_at hz
  have hup (z : ℂ) : u (z + 1) = u z := by
    apply tsum_congr
    intro n
    change (U (n + 1)).u (z + 1) - (U n).u (z + 1) = _
    rw [(U (n + 1)).periodic z, (U n).periodic z]
  let q (x : ℝ) := x + (u x).re
  refine ⟨q, contDiff_id.add (smooth_real_restriction hb₀ hu), ?_, ?_, ?_⟩
  · intro x y hxy
    have hℓ (n : ℕ) : ‖(U n).u (y : ℂ) - (U n).u (x : ℂ)‖ ≤ (1 / 4) * ‖(y : ℂ) - x‖ :=
      (convex_strip _).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ diffAt_on_strip (U n).holomorphic hz)
        (fun z hz ↦ ((U n).norm_deriv_le z hz).trans ((ht n).trans hb₁))
        (real_mem_strip (hb₀.trans (hr n)) x) (real_mem_strip (hb₀.trans (hr n)) y)
    have hlim := le_of_tendsto (((hconv (real_mem_strip hb₀ y)).sub
      (hconv (real_mem_strip hb₀ x))).norm) (Eventually.of_forall hℓ)
    have hre := (abs_re_le_norm (u (y : ℂ) - u (x : ℂ))).trans hlim
    simp only [Complex.sub_re, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hxy)] at hre
    dsimp [q]
    linarith only [(abs_le.mp hre).1, hxy]
  · intro x
    dsimp [q]
    rw [Complex.ofReal_add, Complex.ofReal_one, hup]
    ring
  · intro x
    have hcv (y : ℝ) : Tendsto (fun n ↦ ((U n).u y).re) atTop (𝓝 (u y).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hconv (real_mem_strip hb₀ y))
    let g (n : ℕ) := (residual α c F (U n).u (x : ℂ)).re
    have hg (n : ℕ) : g n = ((U n).u (x + α : ℝ)).re - 2 * ((U n).u x).re +
        ((U n).u (x - α : ℝ)).re - c * f (x + ((U n).u x).re) :=
      congrArg Complex.re (residual_real hFre (U n).real x)
    have hglim : Tendsto g atTop (𝓝 ((u (x + α : ℝ)).re - 2 * (u x).re +
        (u (x - α : ℝ)).re - c * f (x + (u x).re))) := by
      rw [funext hg]
      exact (((hcv _).sub ((hcv _).const_mul 2)).add (hcv _)).sub
        ((hf.continuousAt.tendsto.comp ((hcv x).const_add x)).const_mul c)
    have he0 : Tendsto ε atTop (𝓝 0) := by
      change Tendsto (fun n : ℕ ↦ e / ((2 : ℝ) ^ n) ^ 13) atTop (𝓝 0)
      simp_rw [← pow_mul, Nat.mul_comm _ 13, pow_mul, div_eq_mul_inv, ← inv_pow]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ ((2 : ℝ) ^ 13)⁻¹)
        (by norm_num : ((2 : ℝ) ^ 13)⁻¹ < 1)).const_mul e
    have hg0 : Tendsto g atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n ↦ ?_) he0
      exact (abs_re_le_norm _).trans
        ((U n).norm_residual_le _ (real_mem_strip (hb₀.trans (hr n)) x))
    have heq := tendsto_nhds_unique hglim hg0
    dsimp [q]
    linarith only [heq]

/-- **KAM theorem for twist maps (persistence of an invariant curve).** Let $\alpha$ be a
Diophantine real number and let $f : \mathbb{R} \to \mathbb{R}$ be real-analytic, $1$-periodic and
not constant, with $\int_0^1 f(x)\,dx = 0$. Then there is $c_0 > 0$ such that for every real $c$
with $|c| < c_0$ there is a $C^\infty$, strictly increasing function $q : \mathbb{R} \to \mathbb{R}$
such that $t \mapsto q(t) - t$ is $1$-periodic and, for every real $t$,

$$q(t + \alpha) - 2q(t) + q(t - \alpha) = c\, f(q(t)).$$

Source: A. N. Kolmogorov (1954); V. I. Arnold (1963); J. Moser, *On invariant curves of
area-preserving mappings of an annulus*, Nachr. Akad. Wiss. Göttingen (1962). Knill, *Some
fundamental theorems in mathematics*, §83. Via leanprover/lean-eval@38361be, problem
`kam_invariant_curve`. -/
public theorem kam_invariant_curve
    (α : ℝ) (_hα : IsDiophantine α)
    (f : ℝ → ℝ)
    (_hf_analytic : AnalyticOnNhd ℝ f Set.univ)
    (_hf_per : Function.Periodic f 1)
    (_hf_nonconst : ¬ ∃ k : ℝ, ∀ x, f x = k)
    (_hf_mean : ∫ x in (0 : ℝ)..1, f x = 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, |c| < c₀ →
      ∃ q : ℝ → ℝ,
        ContDiff ℝ ∞ q ∧ StrictMono q ∧
        Function.Periodic (fun t => q t - t) 1 ∧
        ∀ t : ℝ, q (t + α) - 2 * q t + q (t - α) = c * f (q t) := by
  obtain ⟨D, hD, hdiv⟩ := diophantine_exp_sub_one _hα
  obtain ⟨R, hR, F, hF, hFp, hFre⟩ := periodic_complex_extension _hf_analytic _hf_per
  let s := R / 4
  have hs : 0 < s := by positivity
  have hsR : 3 * s < R := by dsimp [s]; linarith
  obtain ⟨M, hM, hFb⟩ := bound_periodic_strip (r := 3 * s) hsR hF hFp
  have hsub : strip (3 * s) ⊆ strip R := fun _ hz ↦ lt_trans hz hsR
  have hderiv (z : ℂ) (hz : z ∈ strip (2 * s)) : ‖deriv F z‖ ≤ M / s := by
    apply strip_deriv_le hs (hF.mono hsub) hFb
    rwa [show 3 * s - s = 2 * s by ring]
  have hDeriv : DifferentiableOn ℂ (deriv F) (strip (2 * s)) :=
    (hF.deriv (isOpen_strip R)).mono (fun _ hz ↦ lt_trans hz (show 2 * s < R by linarith))
  have hsecond (z : ℂ) (hz : z ∈ strip s) : ‖deriv (deriv F) z‖ ≤ M / s / s := by
    apply strip_deriv_le hs hDeriv hderiv
    rwa [show 2 * s - s = s by ring]
  have hf : Continuous f :=
    continuous_iff_continuousAt.mpr fun x ↦ (_hf_analytic x (Set.mem_univ x)).continuousAt
  exact iterate_newton hD (divisor_bound hdiv) hs (by positivity) hM hf _hf_per _hf_mean
    hFre hFp (hF.mono (fun _ hz ↦ lt_trans hz (show s < R by linarith))) hsecond
    (fun z hz ↦ hFb z (lt_trans hz (show s < 3 * s by linarith)))

end Dynamics
end MathlibExt.Dynamics.KAMWanted
