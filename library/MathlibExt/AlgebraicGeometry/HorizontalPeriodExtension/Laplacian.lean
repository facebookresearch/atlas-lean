/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Adjoints
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Logarithmic Laplacians on the complex plane

The factor of four in the real Laplacian comes from the half factors in both
Wirtinger derivatives. The logarithmic formula below is local and requires
positivity at the evaluation point.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

local notation "dz" => wirtinger (-Complex.I)
local notation "db" => wirtinger Complex.I
local notation "lap" => Laplacian.laplacian

variable {z : ℂ} {f : ℂ → ℂ}

/-- On a real C² complex-valued function, the planar Laplacian is four times the
mixed Wirtinger derivative by `InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane`. -/
theorem laplacian_mixed (hf : ContDiffAt ℝ 2 f z) :
    lap f z = 4 * db (dz f) z := by
  have h := hf.isSymmSndFDerivAt (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  conv_rhs => rw [wirtinger]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, wirtinger_fderiv _ hf, h.eq 1 Complex.I, smul_eq_mul]
  linear_combination (fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I) * Complex.I_sq

/-- Scalar case of `wirtinger_comp` for a complex differentiable outer function and a real
differentiable inner function. -/
theorem wirtinger_chain (a : ℂ) {g : ℂ → ℂ} {u : ℂ}
    (hg : HasDerivAt g u (f z)) (hf : DifferentiableAt ℝ f z) :
    wirtinger a (fun t => g (f t)) z = u * wirtinger a f z := by
  rw [wirtinger_comp a hg.hasFDerivAt hf]
  exact mul_comm _ _

/-- For a map real differentiable at a point and real-valued near it, the two
Wirtinger derivatives there are conjugate. -/
theorem wirtinger_real (hf : DifferentiableAt ℝ f z)
    (hr : ∀ᶠ t in nhds z, (f t).im = 0) : db f z = star (dz f z) := by
  have he : Filter.EventuallyEq (nhds z) f (fun t => star (f t)) := by
    filter_upwards [hr] with t ht
    apply Complex.ext <;> simp [ht]
  rw [wirtinger_congr _ he, wirtinger_star hf]
  simp

/-- The real Laplacian of the log norm at a real C² point with image in the slit
plane is four times the real part of the antiholomorphic derivative of the
logarithmic derivative. -/
theorem laplacian_log_norm (hf : ContDiffAt ℝ 2 f z) (hs : f z ∈ Complex.slitPlane) :
    lap (fun t => Real.log ‖f t‖) z = 4 * (db (fun t => (f t)⁻¹ * dz f t) z).re := by
  have d : ContDiffAt ℝ 2 (Complex.log ∘ f) z :=
    ((Complex.contDiffAt_log hs).restrict_scalars ℝ).comp z hf
  have he : Filter.EventuallyEq (nhds z) (dz (Complex.log ∘ f))
      (fun t => (f t)⁻¹ * dz f t) := by
    filter_upwards [hf.eventually (by simp),
      hf.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem hs)] with t ht hst
    exact wirtinger_chain _ (Complex.hasDerivAt_log hst) (ht.differentiableAt (by decide))
  simp_rw [← Complex.log_re]
  change lap (Complex.reCLM ∘ (Complex.log ∘ f)) z = _
  rw [d.laplacian_CLM_comp_left, Function.comp_apply, laplacian_mixed d, wirtinger_congr _ he]
  simp

/-- The logarithmic Laplacian formula for a real C² map that is real-valued
near the point and strictly positive there. -/
theorem laplacian_log_positive (hf : ContDiffAt ℝ 2 f z)
    (hr : ∀ᶠ t in nhds z, (f t).im = 0) (hp : 0 < (f z).re) :
    lap (fun t => Real.log (f t).re) z =
      4 * (((f z).re * (db (dz f) z).re - ‖dz f z‖ ^ 2) / (f z).re ^ 2) := by
  have he : Filter.EventuallyEq (nhds z) (fun t => Real.log (f t).re)
      (fun t => Real.log ‖f t‖) := by
    filter_upwards [hr, (Complex.continuous_re.continuousAt.comp hf.continuousAt).eventually
      (lt_mem_nhds hp)] with t ht hpos
    have h : f t = ((f t).re : ℂ) := by apply Complex.ext <;> simp [ht]
    change 0 < (f t).re at hpos
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, Complex.ofReal_re]
  have hs := Complex.mem_slitPlane_iff.mpr (Or.inl hp)
  have hd := hf.differentiableAt (by decide)
  have hn : f z ≠ 0 := fun h => by simp [h] at hp
  have hreal : f z = ((f z).re : ℂ) := by apply Complex.ext <;> simp [hr.self_of_nhds]
  rw [(InnerProductSpace.laplacian_congr_nhds he).self_of_nhds, laplacian_log_norm hf hs,
    wirtinger_mul _ (u := fun t => (f t)⁻¹) (hd.inv hn) (wirtinger_differentiableAt _ hf),
    wirtinger_chain _ (hasDerivAt_inv hn) hd, wirtinger_real hd hr,
    mul_assoc, Complex.star_def, Complex.conj_mul']
  have e : (f z)⁻¹ = (((f z).re)⁻¹ : ℝ) := by rw [Complex.ofReal_inv, ← hreal]
  rw [← inv_pow, e]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp
  ring

/-- The Laplacian of the logarithmic disk factor at points where the squared
distance to the center is strictly less than `R²`. -/
theorem laplacian_log_disk {c : ℂ} {R : ℝ} (h : 0 < R ^ 2 - ‖z - c‖ ^ 2) :
    lap (fun t => Real.log (R ^ 2 - ‖t - c‖ ^ 2)) z =
      -(4 * R ^ 2) / (R ^ 2 - ‖z - c‖ ^ 2) ^ 2 := by
  let g := fun t : ℂ => t - c
  let k := fun t => star (g t)
  let u := fun t => (R : ℂ) ^ 2 - g t * k t
  have eq (t) : u t = ((R ^ 2 - ‖t - c‖ ^ 2 : ℝ) : ℂ) := by
    simp only [u, g, k, Complex.star_def, Complex.mul_conj', Complex.ofReal_sub,
      Complex.ofReal_pow]
  have dg (t) : HasDerivAt g 1 t := (hasDerivAt_id' t).sub_const _
  have dr (t) := (dg t).differentiableAt.restrictScalars ℝ
  have dk (t) : DifferentiableAt ℝ k t :=
    Complex.conjCLE.differentiableAt.comp t (dr t)
  have d : ContDiffAt ℝ 2 u z := by
    have hg : ContDiffAt ℝ 2 g z := contDiffAt_id.sub contDiffAt_const
    have hk : ContDiffAt ℝ 2 k z := Complex.conjCLE.contDiff.contDiffAt.comp z hg
    exact contDiffAt_const.sub (hg.mul hk)
  have hv (t : ℂ) : dz u t = -k t := by
    have hh : DifferentiableAt ℝ (fun t => g t * k t) t := (dr t).mul (dk t)
    have d₁ := wirtinger_of_complex (dg t).differentiableAt
    have d₂ : dz k t = 0 := by
      unfold k
      rw [wirtinger_star (dr t)]
      simp [d₁.2]
    unfold u
    rw [wirtinger_sub _ (differentiableAt_const _) hh, wirtinger_mul _ (dr t) (dk t),
      d₂, d₁.1, (dg t).deriv]
    simp [wirtinger]
  have hmix : db (dz u) z = -1 := by
    rw [funext hv]
    have h₁ : db k z = 1 := by
      unfold k
      rw [wirtinger_star (dr z)]
      simp [(wirtinger_of_complex (dg z).differentiableAt).1, (dg z).deriv]
    rw [← h₁]
    simp only [wirtinger, fderiv_fun_neg, neg_apply, smul_neg, ← neg_add]
  have hi : ∀ᶠ t in nhds z, (u t).im = 0 :=
    Filter.Eventually.of_forall fun t => by rw [eq, Complex.ofReal_im]
  have hr : ∀ t, (u t).re = R ^ 2 - ‖t - c‖ ^ 2 := fun t => by rw [eq, Complex.ofReal_re]
  have hp := laplacian_log_positive d hi (by rwa [hr])
  simp only [hr, hmix, hv, k, g, norm_neg, norm_star, Complex.neg_re, Complex.one_re] at hp
  rw [hp]
  ring

/-- The logarithm of the imaginary coordinate has Laplacian `-1/y²` on the upper
half-plane. -/
theorem laplacian_log_height (hz : 0 < z.im) :
    lap (fun t : ℂ => Real.log t.im) z = -1 / z.im ^ 2 := by
  let u := Complex.ofRealCLM.comp Complex.imCLM
  have hd : dz u = fun _ => -Complex.I / 2 := by
    funext t
    rw [wirtinger, u.hasFDerivAt.fderiv]
    simp [u]
    ring
  have h := laplacian_log_positive u.contDiff.contDiffAt
    (Filter.Eventually.of_forall fun t => Complex.ofReal_im t.im) hz
  rw [hd] at h
  simp only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, Complex.ofRealCLM_apply,
    Complex.ofReal_re, wirtinger, fderiv_fun_const, Pi.zero_apply, zero_apply, smul_eq_mul,
    mul_zero, add_zero, Complex.zero_re, Complex.norm_div, norm_neg, Complex.norm_I,
    Complex.norm_ofNat, one_div, inv_pow, zero_sub, u] at h
  rw [h]
  ring

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
