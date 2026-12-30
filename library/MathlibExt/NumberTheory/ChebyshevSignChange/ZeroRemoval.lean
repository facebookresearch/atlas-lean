/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ChebyshevSignChange.Average
public import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Removing zeros of the completed beta function

When all zeros of the centered completed beta function lie on the imaginary axis, for each
`T > 0` we construct an entire factor with no zeros in `‖z‖ < 2T` and a finite set of real
ordinates. For real `x` with `|x| < 2T`, the real part of the logarithmic derivative at `x`
is the sum of the corresponding quantity for the factor and the masses of those ordinates.
-/

noncomputable section

namespace MathlibExt.NumberTheory.ChebyshevRace

open Complex Filter Finset Metric
open scoped Topology

private def fac (t : ℝ) (z : ℂ) := (z - t * I) ^ mult t * ((-(t * I)) ^ mult t)⁻¹
private def poly (E : Finset ℝ) : ℂ → ℂ := ∏ t ∈ E, fac t

private lemma poly_apply (E : Finset ℝ) (z : ℂ) : poly E z = ∏ t ∈ E, fac t z := by
  simp [poly, Finset.prod_apply]

private lemma poly_diff (E : Finset ℝ) : Differentiable ℂ (poly E) := by
  unfold poly fac
  fun_prop

private lemma ti_ne {t : ℝ} (ht : t ≠ 0) : (t : ℂ) * I ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr ht) I_ne_zero

private lemma fac_ne {t : ℝ} (ht : t ≠ 0) {z : ℂ} (hz : z ≠ t * I) : fac t z ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hz))
    (inv_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (ti_ne ht))))

private lemma poly_ne {E : Finset ℝ} (hE : ∀ t ∈ E, t ≠ 0) {z : ℂ} (hz : ∀ t ∈ E, z ≠ t * I) :
    poly E z ≠ 0 := by
  rw [poly_apply]
  exact prod_ne_zero_iff.mpr (fun t ht => fac_ne (hE t ht) (hz t ht))

private lemma split_zeros (E : Finset ℝ) (hE : ∀ t ∈ E, t ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ completed = poly E * g ∧ ∀ t ∈ E, g (t * I) ≠ 0 := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨completed, completed_entire, by simp [poly], by simp⟩
  | @insert t E ht ih =>
    have h0 := hE t (mem_insert_self _ _)
    have hE' (u : ℝ) (hu : u ∈ E) := hE u (mem_insert_of_mem hu)
    obtain ⟨g, hg, hfg, hg0⟩ := ih hE'
    let w := (t : ℂ) * I
    have hw : w ≠ 0 := ti_ne h0
    have htw (u : ℝ) (hu : u ∈ E) : w ≠ u * I := by
      intro h
      have he : t = u := by simpa [w] using congrArg im h
      exact ht (he.symm ▸ hu)
    have hp := poly_ne hE' htw
    obtain ⟨G, hG, hG0, hlocal⟩ := local_factor w
    let H (z : ℂ) := G z * (-w) ^ mult t / poly E z
    let f (z : ℂ) := if z = w then H z else g z / fac t z
    have hf (z : ℂ) (hz : z ≠ w) : f z = g z / fac t z := ite_eq_right hz
    have hfw : f w ≠ 0 := by
      rw [show f w = H w from ite_eq_left rfl]
      exact div_ne_zero (mul_ne_zero hG0 (pow_ne_zero _ (neg_ne_zero.mpr hw))) hp
    refine ⟨f, ?_, ?_, ?_⟩
    · intro z
      by_cases hz : z = w
      · subst z
        have dH : DifferentiableAt ℂ H w :=
          (hG.differentiableAt.mul_const _).div (poly_diff E w) hp
        apply dH.congr_of_eventuallyEq
        filter_upwards [hlocal, (poly_diff E w).continuousAt.eventually_ne hp] with z he hz
        by_cases h : z = w
        · exact ite_eq_left h
        rw [hf z h]
        change completed z = (z - w) ^ mult t * G z at he
        rw [hfg, Pi.mul_apply] at he
        change g z / ((z - w) ^ mult t * ((-w) ^ mult t)⁻¹) = G z * (-w) ^ mult t / poly E z
        field_simp [sub_ne_zero.mpr h, neg_ne_zero.mpr hw]
        linear_combination he
      · have hfac : DifferentiableAt ℂ (fac t) z := by unfold fac; fun_prop
        apply ((hg z).div hfac (fac_ne h0 hz)).congr_of_eventuallyEq
        filter_upwards [eventually_ne_nhds hz] with x hx using hf x hx
    · funext z
      rw [show poly (insert t E) = fac t * poly E by simp [poly, ht], Pi.mul_apply, Pi.mul_apply]
      by_cases hz : z = w
      · subst z
        have h := hlocal.self_of_nhds
        change completed w = (w - w) ^ mult t * G w at h
        rw [h, show f w = H w from ite_eq_left rfl]
        change _ = (w - w) ^ mult t * ((-w) ^ mult t)⁻¹ * poly E w *
          (G w * (-w) ^ mult t / poly E w)
        field_simp [neg_ne_zero.mpr hw]
      · rw [hfg, Pi.mul_apply, hf z hz]
        field_simp [fac_ne h0 hz]
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hfw
      rw [hf _ (htw u hu).symm]
      exact div_ne_zero (hg0 u hu) (fac_ne h0 (htw u hu).symm)

private lemma poly_zero {E : Finset ℝ} (hE : ∀ t ∈ E, t ≠ 0) : poly E 0 = 1 := by
  rw [poly_apply]
  apply prod_eq_one
  intro t ht
  rw [fac, zero_sub, mul_inv_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr (ti_ne (hE t ht))))]

private lemma poly_outer {E : Finset ℝ} {T : ℝ} (hE : ∀ t ∈ E, t ≠ 0) (hT : ∀ t ∈ E, |t| ≤ 2 * T)
    {z : ℂ} (hz : ‖z‖ = 4 * T) : 1 ≤ ‖poly E z‖ := by
  rw [poly_apply, norm_prod]
  refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
    (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) le_rfl (fun t ht => ?_)
  rw [fac, ← div_eq_mul_inv, ← div_pow, norm_pow]
  apply one_le_pow₀
  rw [norm_div, norm_neg, one_le_div (norm_pos_iff.mpr (ti_ne (hE t ht)))]
  refine le_trans ?_ (norm_sub_norm_le z (t * I))
  rw [hz, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  linarith [hT t ht]

private lemma real_ne {t : ℝ} (ht : t ≠ 0) (x : ℝ) : (x : ℂ) ≠ t * I := by
  intro h
  exact ht (by simpa using (congrArg im h).symm)

private lemma poly_log {E : Finset ℝ} (hE : ∀ t ∈ E, t ≠ 0) (x : ℝ) :
    (logDeriv (poly E) x).re = ∑ t ∈ E, mass x t := by
  rw [poly, logDeriv_prod (fun t ht => fac_ne (hE t ht) (real_ne (hE t ht) x))
    (fun t _ => by unfold fac; fun_prop), re_sum]
  refine sum_congr rfl fun t ht => ?_
  have hn := inv_ne_zero (pow_ne_zero (mult t) (neg_ne_zero.mpr (ti_ne (hE t ht))))
  unfold fac
  rw [logDeriv_mul_const _ _ hn,
    logDeriv_fun_pow (f := fun z : ℂ => z - t * I) (differentiableAt_id.sub_const _),
    logDeriv_apply, (hasDerivAt_id' (x : ℂ) |>.sub_const (t * I)).deriv]
  simp [mass, normSq_apply, mul_re, pow_two, mul_div_assoc]

/-- Assume all zeros of `completed` have real part zero and `T > 0`. There exist an entire
function `g` and a finite set `E` of reals such that `g 0 = completed 0`, `g` is nonzero on
`‖z‖ < 2T`, and `‖g z‖ ≤ ‖completed z‖` on `‖z‖ = 4T`. At real `x` with `|x| < 2T`, the real
part of the logarithmic derivative of `completed` equals that of `g` plus the sum of `mass x t`
over `t ∈ E`. -/
public theorem remove_zeros (haxis : ∀ z : ℂ, completed z = 0 → z.re = 0) {T : ℝ} (hT : 0 < T) :
    ∃ (g : ℂ → ℂ) (E : Finset ℝ), Differentiable ℂ g ∧ g 0 = completed 0 ∧
      (∀ z : ℂ, ‖z‖ < 2 * T → g z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ = 4 * T → ‖g z‖ ≤ ‖completed z‖) ∧
      ∀ x : ℝ, |x| < 2 * T → (logDeriv completed x).re =
        (∑ t ∈ E, mass x t) + (logDeriv g x).re := by
  let E := (finite_ordinates (2 * T) (by positivity)).toFinset
  have hmem (t : ℝ) : t ∈ E ↔ |t| ≤ 2 * T ∧ completed (t * I) = 0 := by simp [E]
  have hE (t : ℝ) (ht : t ∈ E) : t ≠ 0 := by
    rintro rfl
    exact completed_zero_ne (by simpa using ((hmem _).mp ht).2)
  obtain ⟨g, hg, hf, hn⟩ := split_zeros E hE
  have hne (z : ℂ) (hz : ‖z‖ < 2 * T) : g z ≠ 0 := by
    intro h
    have hfz : completed z = 0 := by rw [hf, Pi.mul_apply, h, mul_zero]
    have he : z.im * I = z := by simpa [haxis z hfz] using z.re_add_im
    have ht : z.im ∈ E := (hmem _).mpr ⟨(abs_im_le_norm z).trans hz.le, by rw [he, hfz]⟩
    exact hn _ ht (by rwa [he])
  refine ⟨g, E, hg, by rw [hf, Pi.mul_apply, poly_zero hE, one_mul], hne, ?_, ?_⟩
  · intro z hz
    rw [hf, Pi.mul_apply, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (poly_outer hE (fun t ht => ((hmem t).mp ht).1) hz)
  intro x hx
  have hp := poly_ne hE (fun t ht => real_ne (hE t ht) x)
  rw [hf, logDeriv_mul _ hp (hne _ (by simpa using hx)) (poly_diff E _) (hg _), add_re,
    poly_log hE]

end MathlibExt.NumberTheory.ChebyshevRace
