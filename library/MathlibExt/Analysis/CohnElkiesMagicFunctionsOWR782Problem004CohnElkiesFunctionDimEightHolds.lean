/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Viazovska's magic function in dimension 8

This file defines `IsCohnElkiesFunction` (the criteria of the Cohn-Elkies linear programming bound,
for a radial real Schwartz function) and `cohnElkiesFunctionDimEight` (a function meeting them
exists on `ℝ⁸` for the radius `√2`), and proves that such a function exists.

## Main results

* `cohnElkiesFunctionDimEight_holds`: there is a radial Schwartz function `f` on `ℝ⁸` with
  `f(0) = f̂(0) = 1`, `f(x) ≤ 0` for `‖x‖ ≥ √2` and `f̂ ≥ 0`.

## Proof

The unnormalized witness and its Fourier transform are the four-piece contour sums `ctr L L'` and
`ctr L' L` (`ctr_schwartz`), combining modular-form kernels built from `9 (D E₄)² / Δ` and fourth
powers of theta constants with `u⁻⁴ L(u)` against `e^{πis(e - 1/u)}` on the inverted pieces and
`L'(u)` on the vertical ray; taking real parts and scaling by `π / 8640` normalizes both values at
the origin (from `i∞` expansions) to `1`. Fourier transform exchanges `L` and `L'`. Moving the
contours
to the imaginary axis gives `2 cos(π‖x‖²) - 2` times a Laplace integral of constant sign for
`‖x‖² > 2` on the function side (extended to `‖x‖ = √2` by continuity) and for `‖ξ‖² > 0` on the
Fourier side, where the sign follows from a modular-form inequality proved via monotonicity and
its limit.

Source: A. Kumar (with H. Cohn), in Gitter und Anwendungen, Oberwolfach Reports 2 (2005), no. 1, p.
36, DOI 10.4171/OWR/2005/01. UnsolvedMath record UM-30000163 (`OWR-782-004`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
Proof literature: M. S. Viazovska, "The sphere packing problem in dimension 8", Ann. of Math. (2)
185 (2017), 991-1015, arXiv:1603.04246 (not read; unverified).
-/

namespace MathlibExt.Analysis.CohnElkiesMagicFunctionsOWR782Problem004Wanted

open FourierTransform

@[expose] public section

/-- A Cohn-Elkies auxiliary function in `ℝⁿ` for radius `r`: a radial real Schwartz function `f`
with `f(0) = f̂(0) = 1`, `f(x) ≤ 0` for `‖x‖ ≥ r` and `f̂ ≥ 0`, where
`f̂(ξ) = ∫ f(x) e^{-2πi⟨x, ξ⟩} dx` is real and nonnegative everywhere. -/
def IsCohnElkiesFunction {n : ℕ} (r : ℝ) (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) : Prop :=
  (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧ f 0 = 1 ∧ 𝓕 (fun x => (f x : ℂ)) 0 = 1 ∧
    (∀ x, r ≤ ‖x‖ → f x ≤ 0) ∧
    ∀ ξ, (𝓕 (fun x => (f x : ℂ)) ξ).im = 0 ∧ 0 ≤ (𝓕 (fun x => (f x : ℂ)) ξ).re

/-- Dimension `8`, radius `√2` (Oberwolfach Report 1/2005, p. 36): a Cohn-Elkies function proving
the optimality of the `E₈` packing exists. -/
def cohnElkiesFunctionDimEight : Prop :=
  ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 8)) ℝ, IsCohnElkiesFunction (Real.sqrt 2) f

end

section Laplace

open Complex MeasureTheory Set Filter
open scoped Topology Real SchwartzMap ContDiff

/-- The data of a contour: a weight `h` and a path `z` in the upper half plane, both functions of
`t > t₀`, where `h` decays exponentially, `z` grows at most linearly and `Im z` decays at most like
`1 / t`. -/
private structure Contour (t₀ δ B : ℝ) (h z : ℝ → ℂ) : Prop where
  pos : 0 < t₀
  dpos : 0 < δ
  bpos : 0 < B
  hc : ContinuousOn h (Ioi t₀)
  zc : ContinuousOn z (Ioi t₀)
  hb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t₀ < t → ‖h t‖ * t ^ n ≤ C * rexp (-δ * t)
  zb : ∀ t, t₀ < t → ‖z t‖ ≤ B * t
  im : ∃ c : ℝ, 0 < c ∧ ∀ t, t₀ < t → c / t ≤ (z t).im

private noncomputable def lap (t₀ : ℝ) (h z : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ t in Ioi t₀, h t * cexp (π * I * s * z t)

variable {t₀ δ B : ℝ} {h z : ℝ → ℂ}

private lemma Contour.mul (H : Contour t₀ δ B h z) :
    Contour t₀ δ B (fun t ↦ h t * (π * I * z t)) z where
  pos := H.pos
  dpos := H.dpos
  bpos := H.bpos
  hc := H.hc.mul (continuousOn_const.mul H.zc)
  zc := H.zc
  hb n := by
    obtain ⟨C, hC0, hC⟩ := H.hb (n + 1)
    refine ⟨π * B * C, by have := H.bpos; positivity, fun t ht ↦ ?_⟩
    have ht0 : 0 < t := H.pos.trans ht
    have h1 : ‖(π : ℂ) * I * z t‖ ≤ π * (B * t) := by
      rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      exact mul_le_mul_of_nonneg_left (H.zb t ht) Real.pi_pos.le
    calc ‖h t * (π * I * z t)‖ * t ^ n ≤ ‖h t‖ * (π * (B * t)) * t ^ n := by
          rw [norm_mul]; gcongr
      _ = π * B * (‖h t‖ * t ^ (n + 1)) := by ring
      _ ≤ π * B * (C * rexp (-δ * t)) := by
          have := H.bpos
          exact mul_le_mul_of_nonneg_left (hC t ht) (by positivity)
      _ = _ := by ring
  zb := H.zb
  im := H.im

private lemma Contour.mul_pow (H : Contour t₀ δ B h z) (n : ℕ) :
    Contour t₀ δ B (fun t ↦ h t * (π * I * z t) ^ n) z := by
  induction n with
  | zero => simpa using H
  | succ n ih => simpa [pow_succ, mul_assoc] using ih.mul

private lemma Contour.im_nonneg (H : Contour t₀ δ B h z) {t : ℝ} (ht : t₀ < t) : 0 < (z t).im := by
  obtain ⟨c, hc, h1⟩ := H.im
  exact (div_pos hc (H.pos.trans ht)).trans_le (h1 t ht)

private lemma norm_cexp_path (s : ℝ) (w : ℂ) : ‖cexp (π * I * s * w)‖ = rexp (-π * s * w.im) := by
  rw [Complex.norm_exp]; congr 1; simp

private lemma Contour.norm_le (H : Contour t₀ δ B h z) {s : ℝ} (hs : -(δ / (2 * π * B)) < s) :
    ∀ t, t₀ < t → ‖cexp (π * I * s * z t)‖ ≤ rexp (δ / 2 * t) := by
  intro t ht
  have ht0 : 0 < t := H.pos.trans ht
  have hB := H.bpos
  have hδ := H.dpos
  have him := H.im_nonneg ht
  have h1 : (z t).im ≤ B * t := (Complex.im_le_norm _).trans (H.zb t ht)
  rw [norm_cexp_path, Real.exp_le_exp]
  have h2 : -s ≤ δ / (2 * π * B) := by linarith
  calc -π * s * (z t).im = (-s) * (π * (z t).im) := by ring
    _ ≤ δ / (2 * π * B) * (π * (z t).im) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ δ / (2 * π * B) * (π * (B * t)) := by gcongr
    _ = δ / 2 * t := by field_simp

private lemma Contour.aesm (H : Contour t₀ δ B h z) (s : ℝ) :
    AEStronglyMeasurable (fun t ↦ h t * cexp (π * I * s * z t)) (volume.restrict (Ioi t₀)) :=
  (H.hc.mul (Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul H.zc))).aestronglyMeasurable measurableSet_Ioi

private lemma Contour.bound (H : Contour t₀ δ B h z) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ s : ℝ, -(δ / (2 * π * B)) < s → ∀ t, t₀ < t →
      ‖h t * cexp (π * I * s * z t)‖ ≤ C * rexp (-(δ / 2) * t) := by
  obtain ⟨C, hC0, hC⟩ := H.hb 0
  refine ⟨C, hC0, fun s hs t ht ↦ ?_⟩
  have h1 := hC t ht
  rw [pow_zero, mul_one] at h1
  calc _ = ‖h t‖ * ‖cexp (π * I * s * z t)‖ := norm_mul _ _
    _ ≤ C * rexp (-δ * t) * rexp (δ / 2 * t) :=
        mul_le_mul h1 (H.norm_le hs t ht) (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma Contour.integrable (H : Contour t₀ δ B h z) {s : ℝ}
    (hs : -(δ / (2 * π * B)) < s) :
    Integrable (fun t ↦ h t * cexp (π * I * s * z t)) (volume.restrict (Ioi t₀)) := by
  obtain ⟨C, -, hC⟩ := H.bound
  refine ((exp_neg_integrableOn_Ioi t₀ (half_pos H.dpos)).const_mul C).mono' (H.aesm s) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦ hC s hs t ht)

private lemma Contour.hasDerivAt (H : Contour t₀ δ B h z) {s : ℝ}
    (hs : -(δ / (2 * π * B)) < s) :
    HasDerivAt (lap t₀ h z) (lap t₀ (fun t ↦ h t * (π * I * z t)) z s) s := by
  obtain ⟨C, -, hC⟩ := H.mul.bound
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds hs)
    (Eventually.of_forall fun s ↦ H.aesm s) (H.integrable hs) (H.mul.aesm s)
    (bound := fun t ↦ C * rexp (-(δ / 2) * t))
    (F' := fun s t ↦ h t * (π * I * z t) * cexp (π * I * s * z t)) ?_
    ((exp_neg_integrableOn_Ioi t₀ (half_pos H.dpos)).const_mul C) ?_).2
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht s hs ↦ hC s hs t ht)
  · refine ae_of_all _ fun t s _ ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ (π : ℂ) * I * s * z t) (π * I * z t) s := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul ((π : ℂ) * I)).mul_const (z t)
      simpa using this
    have h2 := (h1.cexp).const_mul (h t)
    exact h2.congr_deriv (by ring)

private lemma Contour.contDiffOn (H : Contour t₀ δ B h z) :
    ContDiffOn ℝ ∞ (lap t₀ h z) (Ioi (-(δ / (2 * π * B)))) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing h with
  | zero =>
    exact contDiffOn_zero.mpr fun s hs ↦ (H.hasDerivAt hs).continuousAt.continuousWithinAt
  | succ n ih =>
    push_cast
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun s hs ↦ (H.hasDerivAt hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih H.mul).congr fun s hs ↦ (H.hasDerivAt hs).deriv

private lemma Contour.iteratedDerivWithin (H : Contour t₀ δ B h z) (n : ℕ) {s : ℝ}
    (hs : -(δ / (2 * π * B)) < s) :
    iteratedDerivWithin n (lap t₀ h z) (Ioi (-(δ / (2 * π * B)))) s =
      lap t₀ (fun t ↦ h t * (π * I * z t) ^ n) z s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have hcongr : EqOn (_root_.iteratedDerivWithin n (lap t₀ h z) (Ioi (-(δ / (2 * π * B)))))
        (lap t₀ (fun t ↦ h t * (π * I * z t) ^ n) z) (Ioi (-(δ / (2 * π * B)))) :=
      fun s hs ↦ ih hs
    rw [iteratedDerivWithin_succ, derivWithin_congr hcongr (ih hs),
      derivWithin_of_isOpen isOpen_Ioi hs, ((H.mul_pow n).hasDerivAt hs).deriv]
    simp only [pow_succ, mul_assoc]

private lemma Contour.decay (H : Contour t₀ δ B h z) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ s : ℝ, 0 ≤ s → ‖lap t₀ h z s‖ * (1 + s) ^ m ≤ C := by
  obtain ⟨C, hC0, hC⟩ := H.hb m
  obtain ⟨c, hc, him⟩ := H.im
  set K : ℝ := rexp (π * c / t₀) * m.factorial / (π * c) ^ m with hK
  have ht₀ := H.pos
  have hK0 : 0 ≤ K := by positivity
  have hint := (exp_neg_integrableOn_Ioi t₀ H.dpos).const_mul (K * C)
  refine ⟨∫ t in Ioi t₀, K * C * rexp (-δ * t),
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ by positivity, fun s hs ↦ ?_⟩
  have h1 : (0 : ℝ) < (1 + s) ^ m := by positivity
  rw [← le_div_iff₀ h1, ← integral_div]
  refine norm_integral_le_of_norm_le (hint.div_const _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t (ht : t₀ < t) ↦ ?_)
  have ht0 : 0 < t := H.pos.trans ht
  rw [le_div_iff₀ h1, norm_mul, norm_cexp_path]
  set a : ℝ := π * c / t with ha
  have ha0 : 0 < a := by positivity
  have h2 : rexp (-π * s * (z t).im) ≤ rexp a * rexp (-(a * (1 + s))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left (him t ht) (mul_nonneg Real.pi_pos.le hs)
    have h3 : a + -(a * (1 + s)) = -(π * s * (c / t)) := by rw [ha]; ring
    rw [h3]; linarith
  have h4 : (a * (1 + s)) ^ m * rexp (-(a * (1 + s))) ≤ m.factorial := by
    have := Real.pow_div_factorial_le_exp (a * (1 + s)) (by positivity) m
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rwa [div_le_iff₀ (by positivity), mul_comm (rexp _)] at this
  have h5 : rexp a ≤ rexp (π * c / t₀) := by
    rw [Real.exp_le_exp, ha]
    exact div_le_div_of_nonneg_left (by positivity) H.pos ht.le
  have h6 : rexp (-(a * (1 + s))) * (1 + s) ^ m ≤ m.factorial / a ^ m := by
    rw [le_div_iff₀ (by positivity)]
    calc _ = (a * (1 + s)) ^ m * rexp (-(a * (1 + s))) := by rw [_root_.mul_pow]; ring
      _ ≤ _ := h4
  calc ‖h t‖ * rexp (-π * s * (z t).im) * (1 + s) ^ m
      ≤ ‖h t‖ * (rexp a * rexp (-(a * (1 + s)))) * (1 + s) ^ m := by gcongr
    _ = ‖h t‖ * rexp a * (rexp (-(a * (1 + s))) * (1 + s) ^ m) := by ring
    _ ≤ ‖h t‖ * rexp (π * c / t₀) * (m.factorial / a ^ m) := by gcongr
    _ = K * (‖h t‖ * t ^ m) := by rw [hK, ha, div_pow]; field_simp
    _ ≤ K * (C * rexp (-δ * t)) := mul_le_mul_of_nonneg_left (hC t ht) hK0
    _ = K * C * rexp (-δ * t) := by ring

private lemma Contour.schwartz (H : Contour t₀ δ B h z) :
    ∃ f : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ), ∀ x, f x = lap t₀ h z (‖x‖ ^ 2) := by
  have hε : -(δ / (2 * π * B)) < 0 := by
    have := H.dpos; have := H.bpos
    rw [neg_lt_zero]; positivity
  have hsq : Function.HasTemperateGrowth fun x : EuclideanSpace ℝ (Fin 8) ↦ ‖x‖ ^ 2 := by
    fun_prop
  have hmaps : range (fun x : EuclideanSpace ℝ (Fin 8) ↦ ‖x‖ ^ 2) ⊆ Ioi (-(δ / (2 * π * B))) := by
    rintro _ ⟨x, rfl⟩
    exact hε.trans_le (sq_nonneg _)
  refine ⟨⟨fun x ↦ lap t₀ h z (‖x‖ ^ 2), H.contDiffOn.comp_contDiff hsq.1
    fun x ↦ hmaps ⟨x, rfl⟩, fun k n ↦ ?_⟩, fun x ↦ rfl⟩
  obtain ⟨l, C, hC0, hC⟩ := hsq.norm_iteratedFDeriv_le_uniform n
  choose A hA0 hA using fun i ↦ (H.mul_pow i).decay (k + l * n)
  set S : ℝ := ∑ i ∈ Finset.range (n + 1), A i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hA0 i
  refine ⟨n.factorial * S * (1 + C) ^ n * 2 ^ (k + l * n), fun x ↦ ?_⟩
  set r : ℝ := ‖x‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg x
  have hP : (0 : ℝ) < (1 + r ^ 2) ^ (k + l * n) := by positivity
  have h1 := norm_iteratedFDeriv_comp_le' (𝕜 := ℝ) (g := lap t₀ h z) hmaps
    isOpen_Ioi.uniqueDiffOn H.contDiffOn hsq.1 (n := n) (by exact_mod_cast le_top) x
    (C := S / (1 + r ^ 2) ^ (k + l * n)) (D := (1 + C) * (1 + r) ^ l)
    (fun i hi ↦ by
      rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
        H.iteratedDerivWithin i (hmaps ⟨x, rfl⟩), le_div_iff₀ hP]
      exact (hA i _ (sq_nonneg _)).trans (Finset.single_le_sum (f := A) (fun i _ ↦ hA0 i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))
    (fun i hi1 hi ↦ by
      have h2 : (1 : ℝ) ≤ (1 + C) * (1 + r) ^ l :=
        one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
      refine (hC i hi x).trans (le_trans ?_ (le_self_pow₀ h2 (by omega)))
      gcongr
      linarith)
  have h3 : r ^ k * (1 + r) ^ (l * n) ≤ 2 ^ (k + l * n) * (1 + r ^ 2) ^ (k + l * n) := by
    have h4 : r ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
    have h5 : 1 + r ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
    calc r ^ k * (1 + r) ^ (l * n) ≤ (2 * (1 + r ^ 2)) ^ k * (2 * (1 + r ^ 2)) ^ (l * n) := by
          gcongr
      _ = _ := by rw [← pow_add, _root_.mul_pow]
  calc r ^ k * ‖iteratedFDeriv ℝ n (fun x ↦ lap t₀ h z (‖x‖ ^ 2)) x‖
      ≤ r ^ k * (n.factorial * (S / (1 + r ^ 2) ^ (k + l * n)) * ((1 + C) * (1 + r) ^ l) ^ n) := by
        gcongr
        exact h1
    _ = n.factorial * S * (1 + C) ^ n * (r ^ k * (1 + r) ^ (l * n)) /
          (1 + r ^ 2) ^ (k + l * n) := by
        rw [_root_.mul_pow, ← pow_mul]; ring
    _ ≤ n.factorial * S * (1 + C) ^ n * (2 ^ (k + l * n) * (1 + r ^ 2) ^ (k + l * n)) /
          (1 + r ^ 2) ^ (k + l * n) := by gcongr
    _ = _ := by field_simp

end Laplace

section FourierSwap

open Complex MeasureTheory Set Filter
open scoped Topology Real SchwartzMap ContDiff RealInnerProductSpace

variable {t₀ δ B : ℝ} {h z : ℝ → ℂ}

private lemma gauss_integral {w : ℂ} (hw : 0 < w.im) :
    ∫ v : EuclideanSpace ℝ (Fin 8), rexp (-π * ‖v‖ ^ 2 * w.im) = (w.im ^ 4)⁻¹ := by
  have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin 8))
    (b := π * w.im) (by positivity)
  rw [finrank_euclideanSpace_fin] at h1
  rw [show ((8 : ℕ) / 2 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at h1
  calc _ = ∫ v : EuclideanSpace ℝ (Fin 8), rexp (-(π * w.im) * ‖v‖ ^ 2) := by
        congr 1; ext v; congr 1; ring
    _ = _ := by rw [h1]; field_simp

private lemma gauss_integrable {w : ℂ} (hw : 0 < w.im) :
    Integrable fun v : EuclideanSpace ℝ (Fin 8) ↦ cexp (π * I * (‖v‖ ^ 2 : ℝ) * w) := by
  have h1 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin 8)) (b := -(π * I * w)) (by simpa using by positivity) 0 0
  refine h1.congr (ae_of_all _ fun v ↦ ?_)
  simp only [inner_zero_left, ofReal_zero, mul_zero, add_zero, neg_neg, ofReal_pow]
  congr 1; ring

private lemma gauss_fourier {w : ℂ} (hw : 0 < w.im) (ξ : EuclideanSpace ℝ (Fin 8)) :
    𝓕 (fun v : EuclideanSpace ℝ (Fin 8) ↦ cexp (π * I * (‖v‖ ^ 2 : ℝ) * w)) ξ =
      (w ^ 4)⁻¹ * cexp (π * I * (‖ξ‖ ^ 2 : ℝ) * (-1 / w)) := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin 8))
    (b := -(π * I * w)) (by simpa using by positivity) ξ
  rw [finrank_euclideanSpace_fin, show ((8 : ℕ) / 2 : ℂ) = (4 : ℕ) by norm_num,
    Complex.cpow_natCast] at h1
  have h2 : (fun v : EuclideanSpace ℝ (Fin 8) ↦ cexp (π * I * (‖v‖ ^ 2 : ℝ) * w)) =
      fun v ↦ cexp (-(-(π * I * w)) * ‖v‖ ^ 2) := by
    funext v; congr 1; push_cast; ring
  have h3 : (π : ℂ) / -(π * I * w) = I / w := by
    rw [div_eq_div_iff (by simp [hπ, hw0]) hw0]
    linear_combination (π * w) * I_sq
  have h4 : -(π : ℂ) ^ 2 * ‖ξ‖ ^ 2 / -(π * I * w) = π * I * (‖ξ‖ ^ 2 : ℝ) * (-1 / w) := by
    rw [mul_div_assoc', div_eq_div_iff (by simp [hπ, hw0]) hw0]
    push_cast
    linear_combination (-(π : ℂ) ^ 2 * ‖ξ‖ ^ 2 * w) * I_sq
  rw [h2, h1, h3, h4, div_pow, I_pow_four, one_div]

private lemma Contour.fourier (H : Contour t₀ δ B h z) (ξ : EuclideanSpace ℝ (Fin 8)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 8) ↦ lap t₀ h z (‖x‖ ^ 2)) ξ =
      lap t₀ (fun t ↦ h t * (z t ^ 4)⁻¹) (fun t ↦ -1 / z t) (‖ξ‖ ^ 2) := by
  set Φ : EuclideanSpace ℝ (Fin 8) → ℝ → ℂ := fun v t ↦
    Real.fourierChar (-⟪v, ξ⟫) • (h t * cexp (π * I * (‖v‖ ^ 2 : ℝ) * z t)) with hΦ
  have hnorm : ∀ v t, ‖Φ v t‖ = ‖h t‖ * rexp (-π * ‖v‖ ^ 2 * (z t).im) := by
    intro v t
    rw [hΦ, Circle.norm_smul, norm_mul, norm_cexp_path]
  have hmeas : AEStronglyMeasurable (Function.uncurry Φ)
      ((volume : Measure (EuclideanSpace ℝ (Fin 8))).prod (volume.restrict (Ioi t₀))) := by
    have h1 : ((volume : Measure (EuclideanSpace ℝ (Fin 8))).prod (volume.restrict (Ioi t₀))) =
        (((volume : Measure (EuclideanSpace ℝ (Fin 8))).prod volume).restrict
          (univ ×ˢ Ioi t₀)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [h1]
    refine ContinuousOn.aestronglyMeasurable ?_ (MeasurableSet.univ.prod measurableSet_Ioi)
    have c1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 8) × ℝ ↦ h p.2) (univ ×ˢ Ioi t₀) :=
      H.hc.comp continuousOn_snd fun p hp ↦ hp.2
    have c2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 8) × ℝ ↦ z p.2) (univ ×ˢ Ioi t₀) :=
      H.zc.comp continuousOn_snd fun p hp ↦ hp.2
    have c3 : Continuous fun p : EuclideanSpace ℝ (Fin 8) × ℝ ↦ Real.fourierChar (-⟪p.1, ξ⟫) :=
      Real.continuous_fourierChar.comp (by fun_prop)
    have c4 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 8) × ℝ ↦
        h p.2 * cexp (π * I * (‖p.1‖ ^ 2 : ℝ) * z p.2)) (univ ×ˢ Ioi t₀) := by
      refine c1.mul (Complex.continuous_exp.comp_continuousOn (ContinuousOn.mul ?_ c2))
      fun_prop
    exact c3.continuousOn.smul c4
  have hint : Integrable (Function.uncurry Φ)
      ((volume : Measure (EuclideanSpace ℝ (Fin 8))).prod (volume.restrict (Ioi t₀))) := by
    rw [integrable_prod_iff' hmeas]
    constructor
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦ ?_)
      have h1 := ((gauss_integrable (H.im_nonneg ht)).const_mul (h t))
      refine h1.mono ?_ (ae_of_all _ fun v ↦ ?_)
      · refine Continuous.aestronglyMeasurable ?_
        simp only [Function.uncurry, hΦ]
        exact (Real.continuous_fourierChar.comp (by fun_prop)).smul (by fun_prop)
      · simp only [Function.uncurry, hnorm, norm_mul, norm_cexp_path, le_refl]
    · obtain ⟨c, hc, him⟩ := H.im
      obtain ⟨C, hC0, hC⟩ := H.hb 4
      have h2 : ∀ t, t₀ < t → ∫ v, ‖Function.uncurry Φ (v, t)‖ = ‖h t‖ * ((z t).im ^ 4)⁻¹ := by
        intro t ht
        simp only [Function.uncurry, hnorm]
        rw [integral_const_mul, gauss_integral (H.im_nonneg ht)]
      have h3 : ContinuousOn (fun t ↦ ‖h t‖ * ((z t).im ^ 4)⁻¹) (Ioi t₀) :=
        H.hc.norm.mul (((Complex.continuous_im.comp_continuousOn H.zc).pow 4).inv₀
          fun t ht ↦ (pow_pos (H.im_nonneg ht) 4).ne')
      have h4 : IntegrableOn (fun t ↦ ‖h t‖ * ((z t).im ^ 4)⁻¹) (Ioi t₀) := by
        refine ((exp_neg_integrableOn_Ioi t₀ H.dpos).const_mul ((c ^ 4)⁻¹ * C)).mono'
          (h3.aestronglyMeasurable measurableSet_Ioi) ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t (ht : t₀ < t) ↦ ?_)
        have ht0 : 0 < t := H.pos.trans ht
        have h5 : ((z t).im ^ 4)⁻¹ ≤ ((c / t) ^ 4)⁻¹ := by
          gcongr
          exact him t ht
        rw [Real.norm_of_nonneg (by have := H.im_nonneg ht; positivity)]
        calc ‖h t‖ * ((z t).im ^ 4)⁻¹ ≤ ‖h t‖ * ((c / t) ^ 4)⁻¹ := by gcongr
          _ = (c ^ 4)⁻¹ * (‖h t‖ * t ^ 4) := by field_simp
          _ ≤ (c ^ 4)⁻¹ * (C * rexp (-δ * t)) :=
              mul_le_mul_of_nonneg_left (hC t ht) (by positivity)
          _ = _ := by ring
      exact h4.congr ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun t ht ↦ (h2 t ht).symm))
  calc 𝓕 (fun x : EuclideanSpace ℝ (Fin 8) ↦ lap t₀ h z (‖x‖ ^ 2)) ξ
      = ∫ v, ∫ t in Ioi t₀, Φ v t := by
        rw [Real.fourier_eq]
        congr 1; ext v
        simp only [hΦ, lap, Circle.smul_def]
        rw [integral_smul]
    _ = ∫ t in Ioi t₀, ∫ v, Φ v t := integral_integral_swap hint
    _ = _ := by
        rw [lap]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have h6 := gauss_fourier (H.im_nonneg ht) ξ
        rw [Real.fourier_eq] at h6
        simp only [hΦ]
        have h7 : ∀ v : EuclideanSpace ℝ (Fin 8), Real.fourierChar (-⟪v, ξ⟫) •
            (h t * cexp (π * I * (‖v‖ ^ 2 : ℝ) * z t)) =
            h t * (Real.fourierChar (-⟪v, ξ⟫) • cexp (π * I * (‖v‖ ^ 2 : ℝ) * z t)) := by
          intro v; simp only [Circle.smul_def, smul_eq_mul]; ring
        simp only [h7]
        rw [integral_const_mul, h6]; ring

end FourierSwap

section Paths

open Complex MeasureTheory Set Filter
open scoped Topology Real SchwartzMap ContDiff

/-- Continuity in the upper half plane and exponential decay on the strip `|Re w| ≤ 1`. -/
private structure Dec (L : ℂ → ℂ) : Prop where
  cont : ContinuousOn L {w | 0 < w.im}
  dec : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, |w.re| ≤ 1 → 1 / 2 ≤ w.im → ‖L w‖ ≤ C * rexp (-π * w.im)

private lemma line_im (a t : ℝ) : ((a : ℂ) + t * I).im = t := by simp

private lemma line_re (a t : ℝ) : ((a : ℂ) + t * I).re = a := by simp

private lemma line_ne {a t : ℝ} (ht : 0 < t) : (a : ℂ) + t * I ≠ 0 := by
  intro h
  have := line_im a t
  rw [h, Complex.zero_im] at this
  exact ht.ne this

private lemma le_norm_line {a t : ℝ} (ht : 0 < t) : t ≤ ‖(a : ℂ) + t * I‖ := by
  have := Complex.abs_im_le_norm ((a : ℂ) + t * I)
  rwa [line_im, abs_of_pos ht] at this

private lemma exp_poly (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    rexp (-π * t) * t ^ n ≤ n.factorial * rexp (-1 * t) := by
  have h1 := Real.pow_div_factorial_le_exp t ht n
  rw [div_le_iff₀ (by positivity)] at h1
  calc rexp (-π * t) * t ^ n ≤ rexp (-π * t) * (rexp t * n.factorial) := by gcongr
    _ = n.factorial * rexp (-π * t + t) := by rw [Real.exp_add]; ring
    _ ≤ n.factorial * rexp (-1 * t) := by
        gcongr
        nlinarith [Real.two_le_pi]

private lemma cont_line (a : ℝ) : Continuous fun t : ℝ ↦ (a : ℂ) + t * I := by fun_prop

private lemma Dec.arc {L : ℂ → ℂ} (hL : Dec L) {a e t₀ : ℝ} (ha : |a| ≤ 1 / 2) (he : |e| ≤ 1)
    (ht₀ : 1 / 2 ≤ t₀) (c : ℂ) :
    Contour t₀ 1 6 (fun t ↦ c * (((a : ℂ) + t * I) ^ 4)⁻¹ * L (a + t * I))
      (fun t ↦ e + -1 / ((a : ℂ) + t * I)) where
  pos := by linarith
  dpos := one_pos
  bpos := by norm_num
  hc := by
    have h0 : ∀ t ∈ Ioi t₀, (a : ℂ) + t * I ≠ 0 := fun t (ht : t₀ < t) ↦ line_ne (by linarith)
    refine (continuousOn_const.mul (((cont_line a).continuousOn.pow 4).inv₀
      fun t ht ↦ pow_ne_zero 4 (h0 t ht))).mul (hL.cont.comp (cont_line a).continuousOn ?_)
    intro t (ht : t₀ < t)
    simp only [mem_ofPred_eq, line_im]; linarith
  zc := by
    have h0 : ∀ t ∈ Ioi t₀, (a : ℂ) + t * I ≠ 0 := fun t (ht : t₀ < t) ↦ line_ne (by linarith)
    exact continuousOn_const.add (continuousOn_const.div (cont_line a).continuousOn h0)
  hb n := by
    obtain ⟨C, hC0, hC⟩ := hL.dec
    refine ⟨‖c‖ * 16 * C * n.factorial, by positivity, fun t ht ↦ ?_⟩
    have ht0 : 0 < t := by linarith
    have h1 : ‖(((a : ℂ) + t * I) ^ 4)⁻¹‖ ≤ 16 := by
      rw [norm_inv, norm_pow]
      have h2 : 1 / 2 ≤ ‖(a : ℂ) + t * I‖ := by
        have := le_norm_line (a := a) ht0; linarith
      calc (‖(a : ℂ) + t * I‖ ^ 4)⁻¹ ≤ ((1 / 2 : ℝ) ^ 4)⁻¹ := by gcongr
        _ = 16 := by norm_num
    have h3 := hC (a + t * I) (by rw [line_re]; linarith) (by rw [line_im]; linarith)
    rw [line_im] at h3
    calc ‖c * (((a : ℂ) + t * I) ^ 4)⁻¹ * L (a + t * I)‖ * t ^ n
        ≤ ‖c‖ * 16 * (C * rexp (-π * t)) * t ^ n := by
          rw [norm_mul, norm_mul]; gcongr
      _ = ‖c‖ * 16 * C * (rexp (-π * t) * t ^ n) := by ring
      _ ≤ ‖c‖ * 16 * C * (n.factorial * rexp (-1 * t)) :=
          mul_le_mul_of_nonneg_left (exp_poly n ht0.le) (by positivity)
      _ = _ := by ring
  zb t ht := by
    have ht0 : 0 < t := by linarith
    have h1 : ‖(e : ℂ)‖ ≤ 1 := by rwa [norm_real]
    have h2 : ‖-1 / ((a : ℂ) + t * I)‖ ≤ 1 / t := by
      rw [norm_div, norm_neg, norm_one]
      exact one_div_le_one_div_of_le ht0 (le_norm_line ht0)
    have h3 : 1 / t ≤ 2 := by rw [div_le_iff₀ ht0]; linarith
    calc _ ≤ ‖(e : ℂ)‖ + ‖-1 / ((a : ℂ) + t * I)‖ := norm_add_le _ _
      _ ≤ 6 * t := by linarith
  im := by
    refine ⟨1 / 2, by norm_num, fun t ht ↦ ?_⟩
    have ht0 : 0 < t := by linarith
    have h1 : (-1 / ((a : ℂ) + t * I)).im = t / (a ^ 2 + t ^ 2) := by
      rw [neg_div, neg_im, one_div, inv_im, line_im, normSq_apply, line_re, line_im]
      ring
    have h2 : a ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs a]; gcongr; linarith
    rw [add_im, ofReal_im, zero_add, h1, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

private lemma Dec.vert {L : ℂ → ℂ} (hL : Dec L) (c : ℂ) :
    Contour 1 1 6 (fun t ↦ c * L (((0 : ℝ) : ℂ) + t * I)) (fun t ↦ ((0 : ℝ) : ℂ) + t * I) where
  pos := one_pos
  dpos := one_pos
  bpos := by norm_num
  hc := continuousOn_const.mul (hL.cont.comp (cont_line 0).continuousOn fun t (ht : 1 < t) ↦ by
    simp only [mem_ofPred_eq, line_im]; linarith)
  zc := (cont_line 0).continuousOn
  hb n := by
    obtain ⟨C, hC0, hC⟩ := hL.dec
    refine ⟨‖c‖ * C * n.factorial, by positivity, fun t ht ↦ ?_⟩
    have h3 := hC ((0 : ℝ) + t * I) (by rw [line_re]; simp) (by rw [line_im]; linarith)
    rw [line_im] at h3
    calc _ ≤ ‖c‖ * (C * rexp (-π * t)) * t ^ n := by rw [norm_mul]; gcongr
      _ = ‖c‖ * C * (rexp (-π * t) * t ^ n) := by ring
      _ ≤ ‖c‖ * C * (n.factorial * rexp (-1 * t)) :=
          mul_le_mul_of_nonneg_left (exp_poly n (by linarith)) (by positivity)
      _ = _ := by ring
  zb t ht := by
    have : ‖((0 : ℝ) : ℂ) + t * I‖ = t := by
      rw [ofReal_zero, zero_add, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [this]; linarith
  im := by
    refine ⟨1 / 2, by norm_num, fun t ht ↦ ?_⟩
    rw [line_im, div_le_iff₀ (by linarith)]
    nlinarith

/-- The contour integral attached to a pair `L`, `L'`, as a function of `s = ‖x‖²`: two circular
arcs from `±1` to `i`, the segment from `0` to `i` and the half line from `i` to `i∞`. -/
private noncomputable def ctr (L L' : ℂ → ℂ) (s : ℝ) : ℂ :=
  lap (1 / 2) (fun t ↦ -I * ((((-(1 / 2) : ℝ) : ℂ) + t * I) ^ 4)⁻¹ *
      L (((-(1 / 2) : ℝ) : ℂ) + t * I))
      (fun t ↦ ((-1 : ℝ) : ℂ) + -1 / (((-(1 / 2) : ℝ) : ℂ) + t * I)) s +
    lap (1 / 2) (fun t ↦ -I * ((((1 / 2 : ℝ) : ℂ) + t * I) ^ 4)⁻¹ * L (((1 / 2 : ℝ) : ℂ) + t * I))
      (fun t ↦ ((1 : ℝ) : ℂ) + -1 / (((1 / 2 : ℝ) : ℂ) + t * I)) s +
    lap 1 (fun t ↦ 2 * I * ((((0 : ℝ) : ℂ) + t * I) ^ 4)⁻¹ * L (((0 : ℝ) : ℂ) + t * I))
      (fun t ↦ ((0 : ℝ) : ℂ) + -1 / (((0 : ℝ) : ℂ) + t * I)) s +
    lap 1 (fun t ↦ 2 * I * L' (((0 : ℝ) : ℂ) + t * I)) (fun t ↦ ((0 : ℝ) : ℂ) + t * I) s

private lemma alg_one {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (c l : ℂ) :
    c * (q ^ 4)⁻¹ * l * ((p / q) ^ 4)⁻¹ = c * (p ^ 4)⁻¹ * l := by
  field_simp

private lemma alg_two {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (c l : ℂ) :
    c * (q ^ 4)⁻¹ * l * ((-p / q) ^ 4)⁻¹ = c * (p ^ 4)⁻¹ * l := by
  field_simp

private lemma ctr_schwartz {L L' : ℂ → ℂ} (hL : Dec L) (hL' : Dec L')
    (h1 : ∀ w : ℂ, 0 < w.im → L' (w + 1) = L w) (h2 : ∀ w : ℂ, 0 < w.im → L' (w - 1) = L w) :
    ∃ f : 𝓢(EuclideanSpace ℝ (Fin 8), ℂ), (∀ x, f x = ctr L L' (‖x‖ ^ 2)) ∧
      ∀ ξ, 𝓕 (fun x ↦ f x) ξ = ctr L' L (‖ξ‖ ^ 2) := by
  have c1 := hL.arc (a := -(1 / 2)) (e := -1) (t₀ := 1 / 2) (by norm_num [abs_of_pos])
    (by norm_num) le_rfl (-I)
  have c2 := hL.arc (a := 1 / 2) (e := 1) (t₀ := 1 / 2) (by norm_num [abs_of_pos])
    (by norm_num) le_rfl (-I)
  have c3 := hL.arc (a := 0) (e := 0) (t₀ := 1) (by norm_num) (by norm_num) (by norm_num) (2 * I)
  have c4 := hL'.vert (2 * I)
  obtain ⟨f1, hf1⟩ := c1.schwartz
  obtain ⟨f2, hf2⟩ := c2.schwartz
  obtain ⟨f3, hf3⟩ := c3.schwartz
  obtain ⟨f4, hf4⟩ := c4.schwartz
  refine ⟨f1 + f2 + f3 + f4, fun x ↦ ?_, fun ξ ↦ ?_⟩
  · simp only [add_apply, hf1, hf2, hf3, hf4, ctr]
  have e : (fun x ↦ (f1 + f2 + f3 + f4) x) = (⇑f1 + ⇑f2 + ⇑f3 + ⇑f4) := rfl
  have i1 := f1.integrable (μ := volume)
  have i2 := f2.integrable (μ := volume)
  have i3 := f3.integrable (μ := volume)
  have i4 := f4.integrable (μ := volume)
  have g1 : (⇑f1 : EuclideanSpace ℝ (Fin 8) → ℂ) = _ := funext hf1
  have g2 : (⇑f2 : EuclideanSpace ℝ (Fin 8) → ℂ) = _ := funext hf2
  have g3 : (⇑f3 : EuclideanSpace ℝ (Fin 8) → ℂ) = _ := funext hf3
  have g4 : (⇑f4 : EuclideanSpace ℝ (Fin 8) → ℂ) = _ := funext hf4
  have F : ∀ {p q : EuclideanSpace ℝ (Fin 8) → ℂ}, Integrable p → Integrable q →
      𝓕 (p + q) ξ = 𝓕 p ξ + 𝓕 q ξ := fun hp hq ↦ by
    simp only [Real.fourier_eq, Pi.add_apply, smul_add]
    refine integral_add ?_ ?_
    · exact (Real.fourierIntegral_convergent_iff ξ).mpr hp
    · exact (Real.fourierIntegral_convergent_iff ξ).mpr hq
  rw [e, F ((i1.add i2).add i3) i4, F (i1.add i2) i3, F i1 i2, g1, g2, g3, g4, c1.fourier,
    c2.fourier, c3.fourier, c4.fourier, ctr, add_comm (lap (1 / 2) _ _ _) (lap (1 / 2) _ _ _),
    add_assoc (lap (1 / 2) _ _ _ + lap (1 / 2) _ _ _),
    add_assoc (lap (1 / 2) _ _ _ + lap (1 / 2) _ _ _), add_comm (lap 1 _ _ _) (lap 1 _ _ _)]
  have key : ∀ {t₀ : ℝ} {p q u v : ℝ → ℂ}, (∀ t, t₀ < t → p t = q t ∧ u t = v t) →
      lap t₀ p u (‖ξ‖ ^ 2) = lap t₀ q v (‖ξ‖ ^ 2) := fun hpq ↦
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      simp only [(hpq t ht).1, (hpq t ht).2]
  have w1 : ∀ t : ℝ, ((-(1 / 2) : ℝ) : ℂ) + t * I + 1 = ((1 / 2 : ℝ) : ℂ) + t * I := by
    intro t; push_cast; ring
  have w2 : ∀ t : ℝ, ((1 / 2 : ℝ) : ℂ) + t * I - 1 = ((-(1 / 2) : ℝ) : ℂ) + t * I := by
    intro t; push_cast; ring
  congr 1
  · congr 1
    · refine key fun t ht ↦ ?_
      have ht0 : 0 < t := by linarith
      have n1 := line_ne (a := -(1 / 2)) ht0
      have n2 := line_ne (a := 1 / 2) ht0
      have e1 := h2 _ (show 0 < (((1 / 2 : ℝ) : ℂ) + t * I).im by rwa [line_im])
      rw [w2] at e1
      rw [← e1]
      have e2 : ((1 : ℝ) : ℂ) + -1 / (((1 / 2 : ℝ) : ℂ) + t * I) =
          (((-(1 / 2) : ℝ) : ℂ) + t * I) / (((1 / 2 : ℝ) : ℂ) + t * I) := by
        rw [← w2]; field_simp; push_cast; ring
      rw [e2]
      refine ⟨alg_one n1 n2 _ _, ?_⟩
      rw [← w1]; rw [← w1] at n2
      generalize ((-(1 / 2) : ℝ) : ℂ) + t * I = p at n1 n2 ⊢
      field_simp; push_cast; ring
    · refine key fun t ht ↦ ?_
      have ht0 : 0 < t := by linarith
      have n1 := line_ne (a := -(1 / 2)) ht0
      have n2 := line_ne (a := 1 / 2) ht0
      have e1 := h1 _ (show 0 < (((-(1 / 2) : ℝ) : ℂ) + t * I).im by rwa [line_im])
      rw [w1] at e1
      rw [← e1]
      have e2 : ((-1 : ℝ) : ℂ) + -1 / (((-(1 / 2) : ℝ) : ℂ) + t * I) =
          -(((1 / 2 : ℝ) : ℂ) + t * I) / (((-(1 / 2) : ℝ) : ℂ) + t * I) := by
        rw [← w1]; field_simp; push_cast; ring
      rw [e2]
      refine ⟨alg_two n2 n1 _ _, ?_⟩
      rw [← w2]; rw [← w2] at n1
      generalize ((1 / 2 : ℝ) : ℂ) + t * I = p at n1 n2 ⊢
      field_simp; push_cast; ring
  · congr 1
    · exact key fun t ht ↦ ⟨by ring, by push_cast; ring⟩
    · refine key fun t ht ↦ ?_
      have n0 := line_ne (a := 0) (show 0 < t by linarith)
      rw [ofReal_zero, zero_add] at n0 ⊢
      generalize (t : ℂ) * I = p at n0 ⊢
      rw [zero_add]
      constructor
      · field_simp
      · field_simp

end Paths

section Evaluation

open Complex MeasureTheory Set Filter
open scoped Topology Real SchwartzMap ContDiff

/-- The relations between `K`, `L`, `L'` used to evaluate the contour integral. -/
private structure Trip (K L L' : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ K {w | 0 < w.im}
  decL : Dec L
  decL' : Dec L'
  inv : ∀ w : ℂ, 0 < w.im → K (-1 / w) = (w ^ 2)⁻¹ * L w
  diff : ∀ w : ℂ, 0 < w.im → K (w + 1) + K (w - 1) - 2 * K w = 2 * L' w

variable {K L L' : ℂ → ℂ}

private lemma exists_primitive (hK : DifferentiableOn ℂ K {w | 0 < w.im}) (s : ℝ) :
    ∃ P : ℂ → ℂ, ∀ w : ℂ, 0 < w.im → HasDerivAt P (K w * cexp (π * I * s * w)) w := by
  have ho : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ (fun w ↦ K w * cexp (π * I * s * w)) {w | 0 < w.im} :=
    hK.mul (by fun_prop)
  obtain ⟨P, hP⟩ := (convex_halfSpace_im_gt 0).exists_forall_hasDerivWithinAt hd
  exact ⟨P, fun w hw ↦ (hP w hw).hasDerivAt (ho.mem_nhds hw)⟩

private lemma im_neg_inv {w : ℂ} (hw : 0 < w.im) : 0 < (-1 / w).im := by
  have h0 : w ≠ 0 := by rintro rfl; simp at hw
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
  exact div_pos hw (normSq_pos.mpr h0)

/-- The primitive read through the inversion. -/
private lemma hasDerivAt_cusp (hT : Trip K L L') {s : ℝ} {P : ℂ → ℂ}
    (hP : ∀ w : ℂ, 0 < w.im → HasDerivAt P (K w * cexp (π * I * s * w)) w) {w : ℂ}
    (hw : 0 < w.im) :
    HasDerivAt (fun w ↦ P (-1 / w)) ((w ^ 4)⁻¹ * L w * cexp (π * I * s * (-1 / w))) w := by
  have h0 : w ≠ 0 := by rintro rfl; simp at hw
  have h1 : HasDerivAt (fun w : ℂ ↦ -1 / w) ((w ^ 2)⁻¹) w := by
    have := (hasDerivAt_inv h0).const_mul (-1 : ℂ)
    simpa [div_eq_mul_inv] using this
  have h2 := (hP _ (im_neg_inv hw)).comp w h1
  rw [hT.inv w hw] at h2
  exact h2.congr_deriv (by field_simp)

private lemma hasDerivAt_line (a t : ℝ) : HasDerivAt (fun t : ℝ ↦ (a : ℂ) + t * I) I t := by
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (a : ℂ)

private lemma arc_integral (hT : Trip K L L') {s : ℝ} {P : ℂ → ℂ}
    (hP : ∀ w : ℂ, 0 < w.im → HasDerivAt P (K w * cexp (π * I * s * w)) w) (a e : ℝ) (c : ℂ)
    {t₀ T : ℝ} (ht₀ : 0 < t₀) (hT₀ : t₀ ≤ T) :
    ∫ t in t₀..T, c * I * (((a : ℂ) + t * I) ^ 4)⁻¹ * L (a + t * I) *
      cexp (π * I * s * (e + -1 / ((a : ℂ) + t * I))) =
    c * cexp (π * I * s * e) * (P (-1 / ((a : ℂ) + T * I)) - P (-1 / ((a : ℂ) + t₀ * I))) := by
  rw [mul_sub]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ c * cexp (π * I * s * e) * P (-1 / ((a : ℂ) + t * I))) ?_ ?_
  · intro t ht
    rw [uIcc_of_le hT₀] at ht
    have ht0 : 0 < t := ht₀.trans_le ht.1
    have h1 := (hasDerivAt_cusp hT hP (w := a + t * I) (by rwa [line_im])).comp_of_eq t
      (hasDerivAt_line a t) rfl
    refine (h1.const_mul (c * cexp (π * I * s * e))).congr_deriv ?_
    rw [mul_add, Complex.exp_add]
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT₀]
    have h0 : ∀ t ∈ Icc t₀ T, (a : ℂ) + t * I ≠ 0 := fun t ht ↦ line_ne (ht₀.trans_le ht.1)
    refine ((continuousOn_const.mul (((cont_line a).continuousOn.pow 4).inv₀
      fun t ht ↦ pow_ne_zero 4 (h0 t ht))).mul (hT.decL.cont.comp (cont_line a).continuousOn
      fun t ht ↦ ?_)).mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (continuousOn_const.add (continuousOn_const.div (cont_line a).continuousOn h0))))
    rw [mem_ofPred_eq, line_im]; exact ht₀.trans_le ht.1

private lemma vert_integral (hT : Trip K L L') {s : ℝ} {P : ℂ → ℂ}
    (hP : ∀ w : ℂ, 0 < w.im → HasDerivAt P (K w * cexp (π * I * s * w)) w)
    {T : ℝ} (hT₀ : 1 ≤ T) :
    ∫ t in (1 : ℝ)..T, 2 * I * L' (((0 : ℝ) : ℂ) + t * I) *
      cexp (π * I * s * (((0 : ℝ) : ℂ) + t * I)) =
    (cexp (-(π * I * s)) * P (((1 : ℝ) : ℂ) + T * I) +
        cexp (π * I * s) * P (((-1 : ℝ) : ℂ) + T * I) - 2 * P (((0 : ℝ) : ℂ) + T * I)) -
      (cexp (-(π * I * s)) * P (((1 : ℝ) : ℂ) + (1 : ℝ) * I) +
        cexp (π * I * s) * P (((-1 : ℝ) : ℂ) + (1 : ℝ) * I) -
          2 * P (((0 : ℝ) : ℂ) + (1 : ℝ) * I)) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ cexp (-(π * I * s)) * P (((1 : ℝ) : ℂ) + t * I) +
        cexp (π * I * s) * P (((-1 : ℝ) : ℂ) + t * I) - 2 * P (((0 : ℝ) : ℂ) + t * I)) ?_ ?_
  · intro t ht
    rw [uIcc_of_le hT₀] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h1 : ∀ a : ℝ, HasDerivAt (fun t : ℝ ↦ P ((a : ℂ) + t * I))
        (K (a + t * I) * cexp (π * I * s * (a + t * I)) * I) t := fun a ↦
      (hP (a + t * I) (by rwa [line_im])).comp_of_eq t (hasDerivAt_line a t) rfl
    have h2 := (((h1 1).const_mul (cexp (-(π * I * s)))).add
      ((h1 (-1)).const_mul (cexp (π * I * s)))).sub ((h1 0).const_mul 2)
    refine h2.congr_deriv ?_
    have h3 := hT.diff (((0 : ℝ) : ℂ) + t * I) (by rwa [line_im])
    have e1 : ((0 : ℝ) : ℂ) + t * I + 1 = ((1 : ℝ) : ℂ) + t * I := by push_cast; ring
    have e2 : ((0 : ℝ) : ℂ) + t * I - 1 = ((-1 : ℝ) : ℂ) + t * I := by push_cast; ring
    rw [e1, e2] at h3
    have e3 : cexp (π * I * s * (((1 : ℝ) : ℂ) + t * I)) =
        cexp (π * I * s) * cexp (π * I * s * (((0 : ℝ) : ℂ) + t * I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e4 : cexp (π * I * s * (((-1 : ℝ) : ℂ) + t * I)) =
        cexp (-(π * I * s)) * cexp (π * I * s * (((0 : ℝ) : ℂ) + t * I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e5 : cexp (-(π * I * s)) * cexp (π * I * s) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [e3, e4]
    linear_combination (I * cexp (π * I * s * (((0 : ℝ) : ℂ) + t * I))) * h3 +
      (K (((1 : ℝ) : ℂ) + t * I) + K (((-1 : ℝ) : ℂ) + t * I)) * I *
        cexp (π * I * s * (((0 : ℝ) : ℂ) + t * I)) * e5
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT₀]
    refine (continuousOn_const.mul (hT.decL'.cont.comp (cont_line 0).continuousOn
      fun t ht ↦ ?_)).mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (cont_line 0).continuousOn))
    rw [mem_ofPred_eq, line_im]; linarith [ht.1]

/-- The truncated contour integral, written with a primitive. -/
private lemma tendsto_trunc (hT : Trip K L L') {s : ℝ} (hs : 0 ≤ s) {P : ℂ → ℂ}
    (hP : ∀ w : ℂ, 0 < w.im → HasDerivAt P (K w * cexp (π * I * s * w)) w) :
    Tendsto (fun T : ℝ ↦
      cexp (-(π * I * s)) * (P (((1 : ℝ) : ℂ) + T * I) - P (-1 / (((-(1 / 2) : ℝ) : ℂ) + T * I))) +
      cexp (π * I * s) * (P (((-1 : ℝ) : ℂ) + T * I) - P (-1 / (((1 / 2 : ℝ) : ℂ) + T * I))) -
      2 * (P (((0 : ℝ) : ℂ) + T * I) - P (-1 / (((0 : ℝ) : ℂ) + T * I))))
      atTop (𝓝 (ctr L L' s)) := by
  have c1 := hT.decL.arc (a := -(1 / 2)) (e := -1) (t₀ := 1 / 2) (by norm_num [abs_of_pos])
    (by norm_num) le_rfl (-I)
  have c2 := hT.decL.arc (a := 1 / 2) (e := 1) (t₀ := 1 / 2) (by norm_num [abs_of_pos])
    (by norm_num) le_rfl (-I)
  have c3 := hT.decL.arc (a := 0) (e := 0) (t₀ := 1) (by norm_num) (by norm_num) (by norm_num)
    (2 * I)
  have c4 := hT.decL'.vert (2 * I)
  have hs' : -((1 : ℝ) / (2 * π * 6)) < s := by
    have : 0 < (1 : ℝ) / (2 * π * 6) := by positivity
    linarith
  have l1 := intervalIntegral_tendsto_integral_Ioi _ (c1.integrable hs') tendsto_id
  have l2 := intervalIntegral_tendsto_integral_Ioi _ (c2.integrable hs') tendsto_id
  have l3 := intervalIntegral_tendsto_integral_Ioi _ (c3.integrable hs') tendsto_id
  have l4 := intervalIntegral_tendsto_integral_Ioi _ (c4.integrable hs') tendsto_id
  refine (((l1.add l2).add l3).add l4).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT1
  have a1 := arc_integral hT hP (-(1 / 2)) (-1) (-1) (t₀ := 1 / 2) (T := T) (by norm_num)
    (by linarith)
  have a2 := arc_integral hT hP (1 / 2) 1 (-1) (t₀ := 1 / 2) (T := T) (by norm_num)
    (by linarith)
  have a3 := arc_integral hT hP 0 0 2 (t₀ := 1) (T := T) (by norm_num) hT1
  have a4 := vert_integral hT hP hT1
  have p1 : -1 / (((-(1 / 2) : ℝ) : ℂ) + (1 / 2 : ℝ) * I) = ((1 : ℝ) : ℂ) + (1 : ℝ) * I := by
    rw [div_eq_iff (line_ne (by norm_num))]
    push_cast; linear_combination (-1 / 2 : ℂ) * I_sq
  have p2 : -1 / (((1 / 2 : ℝ) : ℂ) + (1 / 2 : ℝ) * I) = ((-1 : ℝ) : ℂ) + (1 : ℝ) * I := by
    rw [div_eq_iff (line_ne (by norm_num))]
    push_cast; linear_combination (-1 / 2 : ℂ) * I_sq
  have p3 : -1 / (((0 : ℝ) : ℂ) + (1 : ℝ) * I) = ((0 : ℝ) : ℂ) + (1 : ℝ) * I := by
    rw [div_eq_iff (line_ne (by norm_num))]
    push_cast; linear_combination (-1 : ℂ) * I_sq
  rw [p1] at a1
  rw [p2] at a2
  rw [p3] at a3
  simp only [neg_one_mul] at a1 a2
  simp only [id]
  rw [a1, a2, a3, a4]
  have q1 : (π : ℂ) * I * s * ((-1 : ℝ) : ℂ) = -(π * I * s) := by push_cast; ring
  have q2 : (π : ℂ) * I * s * ((1 : ℝ) : ℂ) = π * I * s := by push_cast; ring
  have q3 : (π : ℂ) * I * s * ((0 : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [q1, q2, q3, Complex.exp_zero]
  ring

private lemma strip_convex (T : ℝ) : Convex ℝ {w : ℂ | w.im = T ∧ |w.re| ≤ 1} := by
  have h1 : {w : ℂ | w.im = T ∧ |w.re| ≤ 1} =
      Complex.imCLM ⁻¹' {T} ∩ Complex.reCLM ⁻¹' Icc (-1) 1 := by
    ext w; simp [abs_le]
  rw [h1]
  exact ((convex_singleton T).linear_preimage Complex.imCLM.toLinearMap).inter
    ((convex_Icc (-1 : ℝ) 1).linear_preimage Complex.reCLM.toLinearMap)

private lemma line_mem {a : ℝ} (ha : |a| ≤ 1) (T : ℝ) :
    (a : ℂ) + T * I ∈ {w : ℂ | w.im = T ∧ |w.re| ≤ 1} := by
  rw [mem_ofPred_eq, line_im, line_re]; exact ⟨rfl, ha⟩

private lemma line_sub_norm {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (T : ℝ) :
    ‖((a : ℂ) + T * I) - (b + T * I)‖ ≤ 2 := by
  rw [show ((a : ℂ) + T * I) - (b + T * I) = ((a - b : ℝ) : ℂ) by push_cast; ring, norm_real]
  exact (norm_sub_le a b).trans (by simp only [Real.norm_eq_abs]; linarith)

/-- Near the cusp `0`, the primitive values at `-1 / (a + i T)` and `-1 / (i T)` differ by a
quantity tending to `0` as `T → ∞` for fixed `|a| ≤ 1`. -/
private lemma cusp_limit (hT : Trip K L L') {s : ℝ} (hs : 0 ≤ s) {P : ℂ → ℂ}
    (hP : ∀ w : ℂ, 0 < w.im → HasDerivAt P (K w * cexp (π * I * s * w)) w) {a : ℝ}
    (ha : |a| ≤ 1) :
    Tendsto (fun T : ℝ ↦ P (-1 / ((a : ℂ) + T * I)) - P (-1 / (((0 : ℝ) : ℂ) + T * I)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := hT.decL.dec
  have hlim : Tendsto (fun T : ℝ ↦ C * rexp (-π * T) * 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ rexp (-π * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by simp [Real.pi_pos]))
    simpa using (h1.const_mul C).mul_const 2
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT1
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := {w : ℂ | w.im = T ∧ |w.re| ≤ 1})
    (f := fun w ↦ P (-1 / w)) (C := C * rexp (-π * T))
    (f' := fun w ↦ (w ^ 4)⁻¹ * L w * cexp (π * I * s * (-1 / w)))
    (fun w hw ↦ (hasDerivAt_cusp hT hP (by rw [hw.1]; linarith)).hasDerivWithinAt)
    (fun w hw ↦ by
      have hw0 : 0 < w.im := by rw [hw.1]; linarith
      have h2 := hC w hw.2 (by rw [hw.1]; linarith)
      have h3 : 1 ≤ ‖w‖ := by
        have := Complex.abs_im_le_norm w
        rw [hw.1, abs_of_pos (by linarith)] at this
        linarith
      have h4 : ‖(w ^ 4)⁻¹‖ ≤ 1 := by
        rw [norm_inv, norm_pow]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ h3)
      have h5 : ‖cexp (π * I * s * (-1 / w))‖ ≤ 1 := by
        rw [norm_cexp_path, Real.exp_le_one_iff]
        have := mul_nonneg (mul_nonneg Real.pi_pos.le hs) (im_neg_inv hw0).le
        linarith
      rw [hw.1] at h2
      calc _ ≤ 1 * (C * rexp (-π * T)) * 1 := by
            rw [norm_mul, norm_mul]; gcongr
        _ = _ := by ring)
    (strip_convex T) (line_mem (a := 0) (by simp) T) (line_mem ha T)
  exact h1.trans (mul_le_mul_of_nonneg_left (line_sub_norm ha (by simp) T) (by positivity))

/-- Evaluation of the contour integral when `K e^{πisz}` tends to zero at `i∞`. -/
private lemma tendsto_eval (hT : Trip K L L') {s : ℝ} (hs : 0 ≤ s) {P : ℂ → ℂ}
    (hP : ∀ w : ℂ, 0 < w.im → HasDerivAt P (K w * cexp (π * I * s * w)) w)
    (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ w : ℂ, w.im = T → |w.re| ≤ 1 →
      ‖K w * cexp (π * I * s * w)‖ ≤ ε) :
    Tendsto (fun T : ℝ ↦ (cexp (-(π * I * s)) + cexp (π * I * s) - 2) *
      (P (((0 : ℝ) : ℂ) + T * I) - P (-1 / (((0 : ℝ) : ℂ) + T * I))))
      atTop (𝓝 (ctr L L' s)) := by
  have hor : ∀ a : ℝ, |a| ≤ 1 →
      Tendsto (fun T : ℝ ↦ P ((a : ℂ) + T * I) - P (((0 : ℝ) : ℂ) + T * I)) atTop (𝓝 0) := by
    intro a ha
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hK (ε / 4) (by positivity), eventually_ge_atTop (1 : ℝ)] with T hKT hT1
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := {w : ℂ | w.im = T ∧ |w.re| ≤ 1}) (f := P) (C := ε / 4)
      (fun w hw ↦ (hP w (by rw [hw.1]; linarith)).hasDerivWithinAt)
      (fun w hw ↦ hKT w hw.1 hw.2) (strip_convex T) (line_mem (a := 0) (by simp) T) (line_mem ha T)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (line_sub_norm ha (by simp) T)
      (show 0 ≤ ε / 4 by positivity))
    rw [dist_zero_right]
    linarith
  have t0 := tendsto_trunc hT hs hP
  have r1 := ((hor 1 (by simp)).sub (cusp_limit hT hs hP (a := -(1 / 2))
    (by norm_num [abs_of_pos]))).const_mul (cexp (-(π * I * s)))
  have r2 := ((hor (-1) (by simp)).sub (cusp_limit hT hs hP (a := 1 / 2)
    (by norm_num [abs_of_pos]))).const_mul (cexp (π * I * s))
  have := (t0.sub r1).sub r2
  simp only [sub_zero, mul_zero] at this
  refine this.congr fun T ↦ ?_
  ring

/-- Sign of the contour integral, when `K(it) = i k(t)` with `k` real of constant sign `σ`. -/
private lemma ctr_sign (hT : Trip K L L') {s : ℝ} (hs : 0 ≤ s)
    (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ w : ℂ, w.im = T → |w.re| ≤ 1 →
      ‖K w * cexp (π * I * s * w)‖ ≤ ε) {k : ℝ → ℝ} (σ : ℝ)
    (hk : ∀ t : ℝ, 0 < t → K (((0 : ℝ) : ℂ) + t * I) = I * k t) (hσ : ∀ t, 0 < t → 0 ≤ σ * k t) :
    0 ≤ σ * (ctr L L' s).re := by
  obtain ⟨P, hP⟩ := exists_primitive hT.holo s
  have h1 := (Complex.continuous_re.tendsto _).comp (tendsto_eval hT hs hP hK)
  refine ge_of_tendsto (h1.const_mul σ) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT1
  have hT0 : 0 < T := by linarith
  have h2 : -1 / (((0 : ℝ) : ℂ) + T * I) = ((0 : ℝ) : ℂ) + (T⁻¹ : ℝ) * I := by
    rw [div_eq_iff (line_ne hT0)]
    have e : ((T⁻¹ : ℝ) : ℂ) * T = 1 := by
      rw [← ofReal_mul, inv_mul_cancel₀ hT0.ne', ofReal_one]
    rw [ofReal_zero]
    linear_combination (-1 : ℂ) * I_sq - I ^ 2 * e
  have hle : T⁻¹ ≤ T := (inv_le_one_of_one_le₀ hT1).trans hT1
  have hi : 0 < T⁻¹ := inv_pos.mpr hT0
  have hcK : ContinuousOn (fun t : ℝ ↦ K (((0 : ℝ) : ℂ) + t * I)) (Icc T⁻¹ T) :=
    hT.holo.continuousOn.comp (cont_line 0).continuousOn fun t ht ↦ by
      rw [mem_ofPred_eq, line_im]; exact hi.trans_le ht.1
  have h3 : P (((0 : ℝ) : ℂ) + T * I) - P (((0 : ℝ) : ℂ) + (T⁻¹ : ℝ) * I) =
      ((-∫ t in T⁻¹..T, k t * rexp (-π * s * t) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_ofReal]
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ P (((0 : ℝ) : ℂ) + t * I)) ?_ ?_
    · intro t ht
      rw [uIcc_of_le hle] at ht
      have ht0 : 0 < t := hi.trans_le ht.1
      refine ((hP (((0 : ℝ) : ℂ) + t * I) (by rwa [line_im])).comp_of_eq t
        (hasDerivAt_line 0 t) rfl).congr_deriv ?_
      have h4 : cexp (π * I * s * (((0 : ℝ) : ℂ) + t * I)) = ((rexp (-π * s * t) : ℝ) : ℂ) := by
        rw [ofReal_exp]; congr 1; push_cast; linear_combination (π * s * t : ℂ) * I_sq
      rw [hk t ht0, h4]
      push_cast
      linear_combination (k t * cexp (-π * s * t) : ℂ) * I_sq
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hle]
      have h5 : ContinuousOn (fun t : ℝ ↦ (I * K (((0 : ℝ) : ℂ) + t * I)) *
          ((rexp (-π * s * t) : ℝ) : ℂ)) (Icc T⁻¹ T) :=
        (continuousOn_const.mul hcK).mul (by fun_prop)
      refine h5.congr fun t ht ↦ ?_
      simp only
      rw [hk t (hi.trans_le ht.1)]
      push_cast
      linear_combination (-(k t * cexp (-π * s * t)) : ℂ) * I_sq
  have h6 : cexp (-(π * I * s)) + cexp (π * I * s) - 2 = ((2 * Real.cos (π * s) - 2 : ℝ) : ℂ) := by
    push_cast
    rw [Complex.two_cos]
    ring_nf
  simp only [Function.comp_apply]
  rw [h2, h3, h6, ← ofReal_mul, ofReal_re]
  have h7 : 0 ≤ ∫ t in T⁻¹..T, σ * (k t * rexp (-π * s * t)) := by
    refine intervalIntegral.integral_nonneg hle fun t ht ↦ ?_
    rw [← mul_assoc]
    exact mul_nonneg (hσ t (hi.trans_le ht.1)) (Real.exp_pos _).le
  rw [intervalIntegral.integral_const_mul] at h7
  have h8 := mul_nonneg (show 0 ≤ 2 - 2 * Real.cos (π * s) by linarith [Real.cos_le_one (π * s)]) h7
  linarith

/-- Value of the contour integral at `s = 0`. -/
private lemma ctr_zero (hT : Trip K L L') {c₀ : ℂ}
    (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ w : ℂ, w.im = T → |w.re| ≤ 1 →
      ‖K w - K (w - 1) - c₀‖ ≤ ε) :
    ctr L L' 0 = c₀ := by
  obtain ⟨P, hP⟩ := exists_primitive hT.holo 0
  have t0 := tendsto_trunc hT le_rfl hP
  have hP' : ∀ w : ℂ, 0 < w.im → HasDerivAt P (K w) w := fun w hw ↦ by simpa using hP w hw
  have r1 := cusp_limit hT le_rfl hP (a := -(1 / 2)) (by norm_num [abs_of_pos])
  have r2 := cusp_limit hT le_rfl hP (a := 1 / 2) (by norm_num [abs_of_pos])
  have r3 : Tendsto (fun T : ℝ ↦ P (((1 : ℝ) : ℂ) + T * I) + P (((-1 : ℝ) : ℂ) + T * I) -
      2 * P (((0 : ℝ) : ℂ) + T * I) - c₀) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hK (ε / 4) (by positivity), eventually_ge_atTop (1 : ℝ)] with T hKT hT1
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := {w : ℂ | w.im = T ∧ |w.re| ≤ 1})
      (f := fun w ↦ P w - P (w - 1) - c₀ * w) (C := ε / 4) (f' := fun w ↦ K w - K (w - 1) - c₀)
      (fun w hw ↦ by
        have hw0 : 0 < w.im := by rw [hw.1]; linarith
        have d1 : HasDerivAt (fun w ↦ P (w - 1)) (K (w - 1)) w :=
          (hP' (w - 1) (by simpa using hw0)).comp_sub_const w 1
        have d2 : HasDerivAt (fun w ↦ c₀ * w) c₀ w := by
          simpa using (hasDerivAt_id w).const_mul c₀
        exact (((hP' w hw0).sub d1).sub d2).hasDerivWithinAt)
      (fun w hw ↦ hKT w hw.1 hw.2) (strip_convex T)
      (line_mem (a := 0) (by simp) T) (line_mem (a := 1) (by simp) T)
    have h3 := h1.trans (mul_le_mul_of_nonneg_left (line_sub_norm (by simp) (by simp) T)
      (show 0 ≤ ε / 4 by positivity))
    rw [dist_zero_right]
    refine lt_of_le_of_lt (le_trans (le_of_eq ?_) h3) (by linarith)
    have e1 : ((1 : ℝ) : ℂ) + T * I - 1 = ((0 : ℝ) : ℂ) + T * I := by push_cast; ring
    have e2 : ((0 : ℝ) : ℂ) + T * I - 1 = ((-1 : ℝ) : ℂ) + T * I := by push_cast; ring
    simp only [e1, e2]
    congr 1
    push_cast
    ring
  have t1 := (t0.add r1).add r2
  have t2 := t1.sub r3
  simp only [add_zero, sub_zero] at t2
  refine tendsto_nhds_unique t2 (tendsto_const_nhds.congr fun T ↦ ?_)
  simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul]
  ring

end Evaluation

section Theta

open UpperHalfPlane hiding I
open Complex Filter Asymptotics ModularForm EisensteinSeries Derivative
open scoped Manifold MatrixGroups Topology Real

private noncomputable def thU (τ : ℍ) : ℂ := jacobiTheta τ ^ 4

private noncomputable def thW (τ : ℍ) : ℂ := jacobiTheta (1 + τ) ^ 4

private noncomputable def thV (τ : ℍ) : ℂ := cexp (π * I * τ) * jacobiTheta₂ (τ / 2) τ ^ 4

private lemma coe_T (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = 1 + τ := by
  rw [modular_T_smul, coe_vadd]; simp

private lemma coe_S (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / τ := by
  rw [modular_S_smul]; simp [neg_div, inv_neg]

private lemma thU_T (τ : ℍ) : thU (ModularGroup.T • τ) = thW τ := by
  rw [thU, thW, coe_T]

private lemma thW_T (τ : ℍ) : thW (ModularGroup.T • τ) = thU τ := by
  rw [thU, thW, coe_T, ← add_assoc, show (1 : ℂ) + 1 = 2 by norm_num, jacobiTheta_two_add]

private lemma thV_T (τ : ℍ) : thV (ModularGroup.T • τ) = -thV τ := by
  have h1 : jacobiTheta₂ ((1 + (τ : ℂ)) / 2) (1 + τ) = jacobiTheta₂ (τ / 2) τ := by
    refine tsum_congr fun n ↦ ?_
    obtain ⟨m, hm⟩ : ∃ m : ℤ, n * (n + 1) = 2 * m := by
      obtain ⟨m, hm⟩ := Int.even_mul_succ_self n
      exact ⟨m, by rw [hm]; ring⟩
    have hm' : (n : ℂ) * (n + 1) = 2 * m := by exact_mod_cast hm
    rw [jacobiTheta₂_term, jacobiTheta₂_term, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by linear_combination π * I * hm'⟩
  rw [thV, thV, coe_T, h1, show π * I * (1 + (τ : ℂ)) = π * I + π * I * τ by ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma csqrt_pow_four (τ : ℍ) : ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 4 = -(τ : ℂ) ^ 2 := by
  have h : ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = -I * τ := by
    rw [← Complex.cpow_nat_mul]; norm_num
  calc _ = (((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 2) ^ 2 := by ring
    _ = _ := by rw [h, mul_pow, neg_sq, I_sq]; ring

private lemma thU_S (τ : ℍ) : thU (ModularGroup.S • τ) = -(τ : ℂ) ^ 2 * thU τ := by
  rw [thU, jacobiTheta_S_smul, mul_pow, csqrt_pow_four, thU]

private lemma jacobiTheta_one_add (z : ℂ) : jacobiTheta (1 + z) = jacobiTheta₂ (1 / 2) z := by
  refine tsum_congr fun n ↦ ?_
  obtain ⟨m, hm⟩ : ∃ m : ℤ, n * (n - 1) = 2 * m := by
    obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
    exact ⟨m, by rw [hm]; ring⟩
  have hm' : (n : ℂ) * (n - 1) = 2 * m := by exact_mod_cast hm
  rw [jacobiTheta₂_term, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨m, by linear_combination π * I * hm'⟩

private lemma thV_S (τ : ℍ) : thV (ModularGroup.S • τ) = -(τ : ℂ) ^ 2 * thW τ := by
  have h0 : (τ : ℂ) ≠ 0 := ne_zero τ
  have h1 : ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ≠ 0 := by
    intro h
    have := csqrt_pow_four τ
    rw [h] at this
    simp [h0] at this
  have h2 := jacobiTheta₂_functional_equation (1 / 2) τ
  have h3 : jacobiTheta₂ (1 / 2 / (τ : ℂ)) (-1 / τ) =
      jacobiTheta₂ ((-1 / (τ : ℂ)) / 2) (-1 / τ) := by
    rw [← jacobiTheta₂_neg_left]; congr 1; ring
  rw [thV, thW, jacobiTheta_one_add, h2, coe_S, h3, mul_pow, mul_pow, div_pow, csqrt_pow_four,
    ← Complex.exp_nat_mul]
  have h4 : ((4 : ℕ) : ℂ) * (-π * I * (1 / 2) ^ 2 / τ) = π * I * (-1 / τ) := by
    push_cast; ring
  rw [h4]
  field_simp

private lemma S_S_smul (τ : ℍ) : ModularGroup.S • ModularGroup.S • τ = τ := by
  ext1
  rw [coe_S, coe_S]
  have h0 : (τ : ℂ) ≠ 0 := ne_zero τ
  field_simp

private lemma thW_S (τ : ℍ) : thW (ModularGroup.S • τ) = -(τ : ℂ) ^ 2 * thV τ := by
  have h0 : (τ : ℂ) ≠ 0 := ne_zero τ
  have h := thV_S (ModularGroup.S • τ)
  rw [S_S_smul, coe_S] at h
  rw [h]
  field_simp

private lemma mdiff_thU : MDiff thU := by
  have h : thU = (jacobiTheta ∘ (↑) : ℍ → ℂ) ^ 4 := by ext; simp [thU]
  rw [h]
  exact mdifferentiable_jacobiTheta.pow 4

private lemma mdiff_of_differentiableAt {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z)
    : MDiff (fun τ : ℍ ↦ f τ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  refine ((hf z hz).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  simp [ofComplex_apply_of_im_pos hw]

private lemma mdiff_thW : MDiff thW := by
  refine mdiff_of_differentiableAt (f := fun z ↦ jacobiTheta (1 + z) ^ 4) fun z hz ↦ ?_
  have : DifferentiableAt ℂ jacobiTheta (1 + z) := differentiableAt_jacobiTheta (by simpa using hz)
  exact (DifferentiableAt.comp z this (by fun_prop)).pow 4

private lemma mdiff_thV : MDiff thV := by
  refine mdiff_of_differentiableAt
    (f := fun z ↦ cexp (π * I * z) * jacobiTheta₂ (z / 2) z ^ 4) fun z hz ↦ ?_
  have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2) (z / 2, z) :=
    (hasFDerivAt_jacobiTheta₂ (z / 2) hz).differentiableAt
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ jacobiTheta₂ (w / 2) w) z :=
    DifferentiableAt.comp z (f := fun w : ℂ ↦ (w / 2, w)) h1 (by fun_prop)
  exact DifferentiableAt.mul (by fun_prop) (h2.pow 4)

/-! Behaviour at `i∞`. -/

private lemma thU_sub_one : (fun τ ↦ thU τ - 1) =O[atImInfty] fun τ ↦ rexp (-π * τ.im) := by
  have h := isBigO_at_im_infty_jacobiTheta_sub_one.comp_tendsto tendsto_coe_atImInfty
  have h1 : Tendsto (fun τ : ℍ ↦ rexp (-π * τ.im)) atImInfty (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_comap.const_mul_atTop_of_neg (by simp [Real.pi_pos])
  have h2 : Tendsto (fun τ : ℍ ↦ jacobiTheta τ) atImInfty (𝓝 1) := by
    have := (h.trans_tendsto h1).add_const 1
    simpa using this
  have h3 : Tendsto (fun τ : ℍ ↦ jacobiTheta τ ^ 3 + jacobiTheta τ ^ 2 + jacobiTheta τ + 1)
      atImInfty (𝓝 (1 ^ 3 + 1 ^ 2 + 1 + 1)) := (((h2.pow 3).add (h2.pow 2)).add h2).add_const 1
  refine ((h3.isBigO_one ℝ).mul h).congr (fun τ ↦ ?_) fun τ ↦ ?_
  · simp only [Function.comp_apply, thU]; ring
  · simp

private lemma tendsto_exp_im {c : ℝ} (hc : c < 0) :
    Tendsto (fun τ : ℍ ↦ rexp (c * τ.im)) atImInfty (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_comap.const_mul_atTop_of_neg hc)

private lemma tendsto_thU : Tendsto thU atImInfty (𝓝 1) := by
  have := (thU_sub_one.trans_tendsto (tendsto_exp_im (by simp [Real.pi_pos]))).add_const 1
  simpa using this

private lemma im_T (τ : ℍ) : (ModularGroup.T • τ).im = τ.im := by
  rw [modular_T_smul, vadd_im]

private lemma tendsto_T : Tendsto (fun τ : ℍ ↦ ModularGroup.T • τ) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  refine Tendsto.congr (fun τ ↦ ?_) tendsto_comap
  simp only [Function.comp_apply, im_T]

private lemma thW_sub_one : (fun τ ↦ thW τ - 1) =O[atImInfty] fun τ ↦ rexp (-π * τ.im) := by
  refine (thU_sub_one.comp_tendsto tendsto_T).congr (fun τ ↦ ?_) fun τ ↦ ?_
  · simp only [Function.comp_apply, thU_T]
  · simp only [Function.comp_apply, im_T]

private lemma tendsto_thW : Tendsto thW atImInfty (𝓝 1) := by
  have := (thW_sub_one.trans_tendsto (tendsto_exp_im (by simp [Real.pi_pos]))).add_const 1
  simpa using this

private lemma thV_isBigO : thV =O[atImInfty] fun τ ↦ rexp (-π * τ.im) := by
  have hs : Summable fun n : ℤ ↦ ‖jacobiTheta₂_term n (I / 2) I‖ :=
    ((summable_jacobiTheta₂_term_iff (I / 2) I).mpr (by simp)).norm
  have key : ∀ τ : ℍ, 1 ≤ τ.im →
      ‖jacobiTheta₂ (τ / 2) τ‖ ≤ ∑' n : ℤ, ‖jacobiTheta₂_term n (I / 2) I‖ := by
    intro τ hτ
    refine tsum_of_norm_bounded hs.hasSum fun n ↦ ?_
    rw [norm_jacobiTheta₂_term, norm_jacobiTheta₂_term, Real.exp_le_exp]
    have h1 : (0 : ℝ) ≤ (n : ℝ) ^ 2 + n := by
      have : 0 ≤ n ^ 2 + n := by nlinarith [Int.even_mul_succ_self n, sq_nonneg (2 * n + 1)]
      exact_mod_cast this
    have h2 : ((τ : ℂ) / 2).im = τ.im / 2 := by simp
    have h3 : ((I : ℂ) / 2).im = 1 / 2 := by simp
    rw [h2, h3, coe_im, Complex.I_im]
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le h1, mul_nonneg (mul_nonneg Real.pi_pos.le h1)
      (sub_nonneg.mpr hτ)]
  refine IsBigO.of_bound ((∑' n : ℤ, ‖jacobiTheta₂_term n (I / 2) I‖) ^ 4) ?_
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (1 : ℝ))] with τ hτ
  rw [thV, norm_mul, norm_pow, Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  have h4 : (π * I * (τ : ℂ)).re = -π * τ.im := by simp
  rw [h4]
  gcongr
  exact key τ hτ

private lemma tendsto_thV : Tendsto thV atImInfty (𝓝 0) :=
  thV_isBigO.trans_tendsto (tendsto_exp_im (by simp [Real.pi_pos]))

end Theta

section Identities

open UpperHalfPlane hiding I
open Complex Filter Asymptotics ModularForm EisensteinSeries Derivative
open scoped Manifold MatrixGroups Topology Real

private lemma slash_S_apply (f : ℍ → ℂ) (k : ℤ) (τ : ℍ) :
    (f ∣[k] ModularGroup.S) τ = f (ModularGroup.S • τ) * (τ : ℂ) ^ (-k) := by
  rw [SL_slash_apply, ModularGroup.denom_S]

private lemma slash_T_apply (f : ℍ → ℂ) (k : ℤ) (τ : ℍ) :
    (f ∣[k] ModularGroup.T) τ = f (ModularGroup.T • τ) := by
  have h : denom (ModularGroup.T : GL (Fin 2) ℝ) τ = 1 := by
    simp [denom, ModularGroup.T]
  rw [SL_slash_apply, h, one_zpow, mul_one]

/-- A holomorphic function of level one and weight below twelve that vanishes at the cusp is
zero. -/
private lemma levelOne_zero {k : ℕ} (hk : k < 12) {f : ℍ → ℂ} (hf : MDiff f)
    (hS : ∀ τ : ℍ, f (ModularGroup.S • τ) = (τ : ℂ) ^ k * f τ)
    (hT : ∀ τ : ℍ, f (ModularGroup.T • τ) = f τ) (h0 : Tendsto f atImInfty (𝓝 0)) (τ : ℍ) :
    f τ = 0 := by
  have hS' : f ∣[(k : ℤ)] ModularGroup.S = f := by
    ext τ
    have h0 : (τ : ℂ) ≠ 0 := ne_zero τ
    rw [slash_S_apply, hS, zpow_neg, zpow_natCast]
    field_simp
  have hT' : f ∣[(k : ℤ)] ModularGroup.T = f := by
    ext τ; rw [slash_T_apply, hT]
  have hγ := SlashInvariantForm.slash_action_generators_SL2Z hS' hT'
  let g : CuspForm 𝒮ℒ (k : ℤ) :=
    { toFun := f
      slash_action_eq' := fun _ ⟨γ, hγ'⟩ ↦ hγ' ▸ hγ γ
      holo' := hf
      zero_at_cusps' := fun hc ↦ by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hγ γ]
        exact h0 }
  have hg : g = 0 := rank_zero_iff_forall_zero.mp
    (CuspForm.rank_eq_zero_of_weight_lt_twelve (by exact_mod_cast hk)) g
  have : (g : ℍ → ℂ) τ = 0 := by rw [hg]; rfl
  exact this

private lemma modularForm_S {k : ℕ} (F : ModularForm 𝒮ℒ (k : ℤ)) (τ : ℍ) :
    F (ModularGroup.S • τ) = (τ : ℂ) ^ k * F τ := by
  have h0 : (τ : ℂ) ≠ 0 := ne_zero τ
  have h : (F : ℍ → ℂ) ∣[(k : ℤ)] ModularGroup.S = F := F.slash_action_eq' _ ⟨ModularGroup.S, rfl⟩
  have h1 := congrFun h τ
  rw [slash_S_apply, zpow_neg, zpow_natCast] at h1
  rw [← h1]
  field_simp

private lemma modularForm_T {k : ℕ} (F : ModularForm 𝒮ℒ (k : ℤ)) (τ : ℍ) :
    F (ModularGroup.T • τ) = F τ := by
  have h : (F : ℍ → ℂ) ∣[(k : ℤ)] ModularGroup.T = F := F.slash_action_eq' _ ⟨ModularGroup.T, rfl⟩
  have h1 := congrFun h τ
  rwa [slash_T_apply] at h1

private lemma jacobi_identity (τ : ℍ) : thU τ = thV τ + thW τ := by
  have h := levelOne_zero (k := 4) (by norm_num) (f := (thU - thV - thW) ^ 2)
    (((mdiff_thU.sub mdiff_thV).sub mdiff_thW).pow 2)
    (fun τ ↦ by simp only [Pi.pow_apply, Pi.sub_apply, thU_S, thV_S, thW_S]; ring)
    (fun τ ↦ by simp only [Pi.pow_apply, Pi.sub_apply, thU_T, thV_T, thW_T]; ring)
    (by simpa using! (((tendsto_thU.sub tendsto_thV).sub tendsto_thW).pow 2)) τ
  have h1 : thU τ - thV τ - thW τ = 0 := by
    simpa using h
  linear_combination h1

private lemma E4_eq (τ : ℍ) : E₄ τ = thV τ ^ 2 + thV τ * thW τ + thW τ ^ 2 := by
  have h := levelOne_zero (k := 4) (by norm_num)
    (f := (thV ^ 2 + thV * thW + thW ^ 2) - ⇑E₄)
    ((((mdiff_thV.pow 2).add (mdiff_thV.mul mdiff_thW)).add (mdiff_thW.pow 2)).sub E₄.holo')
    (fun τ ↦ by
      have := modularForm_S (k := 4) E₄ τ
      simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, thV_S, thW_S]
      rw [this]; ring)
    (fun τ ↦ by
      have := modularForm_T (k := 4) E₄ τ
      simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, thV_T, thW_T]
      rw [this, jacobi_identity]; ring)
    (by
      have := (((tendsto_thV.pow 2).add (tendsto_thV.mul tendsto_thW)).add
        (tendsto_thW.pow 2)).sub (tendsto_E_atImInfty (k := 4))
      simpa using! this) τ
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at h
  linear_combination -h

private lemma E6_eq (τ : ℍ) : E₆ τ =
    (2 * thV τ + thW τ) * (thV τ + 2 * thW τ) * (thW τ - thV τ) / 2 := by
  have h := levelOne_zero (k := 6) (by norm_num)
    (f := (2⁻¹ : ℂ) • ((thU + thV) * (thU + thW) * (thW - thV)) - ⇑E₆)
    (((((mdiff_thU.add mdiff_thV).mul (mdiff_thU.add mdiff_thW)).mul
      (mdiff_thW.sub mdiff_thV)).const_smul _).sub E₆.holo')
    (fun τ ↦ by
      have := modularForm_S (k := 6) E₆ τ
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
        thU_S, thV_S, thW_S]
      rw [this]; ring)
    (fun τ ↦ by
      have := modularForm_T (k := 6) E₆ τ
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
        thU_T, thV_T, thW_T]
      rw [this]; ring)
    (by
      have := ((((tendsto_thU.add tendsto_thV).mul (tendsto_thU.add tendsto_thW)).mul
        (tendsto_thW.sub tendsto_thV)).const_mul (2⁻¹ : ℂ)).sub (tendsto_E_atImInfty (k := 6))
      norm_num at this
      simpa using! this) τ
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    jacobi_identity] at h
  linear_combination -h

private lemma disc_eq (τ : ℍ) : discriminant τ = (thU τ * thV τ * thW τ) ^ 2 / 256 := by
  rw [discriminant_eq_E₄_cube_sub_E₆_sq, E4_eq, E6_eq, jacobi_identity]
  ring

private lemma serre_slash {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G) {γ : SL(2, ℤ)} {c : ℂ}
    (h : F ∣[(2 : ℤ)] γ = c • G) :
    serreDerivative 2 F ∣[(4 : ℤ)] γ = c • serreDerivative 2 G := by
  have h1 := serreDerivative_slash_equivariant (k := 2) hF (γ := γ)
  rw [h, serreDerivative_smul _ _ hG] at h1
  exact_mod_cast h1

private lemma serre_S {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (h : ∀ τ : ℍ, F (ModularGroup.S • τ) = -(τ : ℂ) ^ 2 * G τ) (τ : ℍ) :
    serreDerivative 2 F (ModularGroup.S • τ) = -(τ : ℂ) ^ 4 * serreDerivative 2 G τ := by
  have h0 : (τ : ℂ) ≠ 0 := ne_zero τ
  have h1 := congrFun (serre_slash hF hG (γ := ModularGroup.S) (c := -1) (by
    ext τ
    have h0 : (τ : ℂ) ≠ 0 := ne_zero τ
    rw [slash_S_apply, h, Pi.smul_apply, smul_eq_mul, zpow_neg, zpow_ofNat]
    field_simp)) τ
  rw [slash_S_apply, Pi.smul_apply, smul_eq_mul, zpow_neg, zpow_ofNat] at h1
  field_simp at h1
  linear_combination h1

private lemma serre_T {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G) {c : ℂ}
    (h : ∀ τ : ℍ, F (ModularGroup.T • τ) = c * G τ) (τ : ℍ) :
    serreDerivative 2 F (ModularGroup.T • τ) = c * serreDerivative 2 G τ := by
  have h1 := congrFun (serre_slash hF hG (γ := ModularGroup.T) (c := c) (by
    ext τ
    rw [slash_T_apply, h, Pi.smul_apply, smul_eq_mul])) τ
  rwa [slash_T_apply] at h1

private noncomputable def dA : ℍ → ℂ :=
  serreDerivative 2 thU - (6⁻¹ : ℂ) • (thU * (thV - thW))

private noncomputable def dB : ℍ → ℂ :=
  serreDerivative 2 thV - (6⁻¹ : ℂ) • (thV * (thU + thW))

private noncomputable def dC : ℍ → ℂ :=
  serreDerivative 2 thW + (6⁻¹ : ℂ) • (thW * (thU + thV))

private lemma tendsto_serre {F : ℍ → ℂ} {c : ℂ} (hF : MDiff F) (h : Tendsto F atImInfty (𝓝 c)) :
    Tendsto (serreDerivative 2 F) atImInfty (𝓝 (-(c / 6))) := by
  have h1 := (isZeroAtImInfty_normalizedDerivOfComplex hF (h.isBigO_one ℝ)).sub
    ((tendsto_E2_atImInfty.const_mul ((2 : ℂ) * 12⁻¹)).mul h)
  have h2 : (0 : ℂ) - 2 * 12⁻¹ * 1 * c = -(c / 6) := by ring
  rw [h2] at h1
  simpa [serreDerivative] using! h1

private lemma sum_sq_zero (τ : ℍ) : dA τ ^ 2 + dB τ ^ 2 + dC τ ^ 2 = 0 := by
  have mA : MDiff dA := (serreDerivative_mdifferentiable 2 mdiff_thU).sub
    ((mdiff_thU.mul (mdiff_thV.sub mdiff_thW)).const_smul _)
  have mB : MDiff dB := (serreDerivative_mdifferentiable 2 mdiff_thV).sub
    ((mdiff_thV.mul (mdiff_thU.add mdiff_thW)).const_smul _)
  have mC : MDiff dC := (serreDerivative_mdifferentiable 2 mdiff_thW).add
    ((mdiff_thW.mul (mdiff_thU.add mdiff_thV)).const_smul _)
  have h := levelOne_zero (k := 8) (by norm_num) (f := dA ^ 2 + dB ^ 2 + dC ^ 2)
    (((mA.pow 2).add (mB.pow 2)).add (mC.pow 2))
    (fun τ ↦ by
      simp only [dA, dB, dC, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply, serre_S mdiff_thU mdiff_thU thU_S, serre_S mdiff_thV mdiff_thW thV_S,
        serre_S mdiff_thW mdiff_thV thW_S, thU_S, thV_S, thW_S]
      ring)
    (fun τ ↦ by
      simp only [dA, dB, dC, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply, serre_T (c := 1) mdiff_thU mdiff_thW (fun τ ↦ by rw [thU_T, one_mul]),
        serre_T (c := -1) mdiff_thV mdiff_thV (fun τ ↦ by rw [thV_T, neg_one_mul]),
        serre_T (c := 1) mdiff_thW mdiff_thU (fun τ ↦ by rw [thW_T, one_mul]), thU_T, thV_T, thW_T]
      ring)
    (by
      have tA := (tendsto_serre mdiff_thU tendsto_thU).sub
        ((tendsto_thU.mul (tendsto_thV.sub tendsto_thW)).const_mul (6⁻¹ : ℂ))
      have tB := (tendsto_serre mdiff_thV tendsto_thV).sub
        ((tendsto_thV.mul (tendsto_thU.add tendsto_thW)).const_mul (6⁻¹ : ℂ))
      have tC := (tendsto_serre mdiff_thW tendsto_thW).add
        ((tendsto_thW.mul (tendsto_thU.add tendsto_thV)).const_mul (6⁻¹ : ℂ))
      have := ((tA.pow 2).add (tB.pow 2)).add (tC.pow 2)
      have h0 : (-((1 : ℂ) / 6) - 6⁻¹ * (1 * (0 - 1))) ^ 2 + (-(0 / 6) - 6⁻¹ * (0 * (1 + 1))) ^ 2 +
        (-(1 / 6) + 6⁻¹ * (1 * (1 + 0))) ^ 2 = 0 := by norm_num
      rw [h0] at this
      exact this) τ
  simpa using h

private lemma mdiff_E4 : MDiff (E₄ : ℍ → ℂ) := E₄.holo'

/-- The normalised derivative of `E₄` under inversion. -/
private lemma DE4_S (τ : ℍ) : normalizedDerivOfComplex E₄ (ModularGroup.S • τ) =
    (τ : ℂ) ^ 6 * normalizedDerivOfComplex E₄ τ + 2 / (π * I) * (τ : ℂ) ^ 5 * E₄ τ := by
  have h0 : (τ : ℂ) ≠ 0 := ne_zero τ
  have h : (E₄ : ℍ → ℂ) ∣[(4 : ℤ)] ModularGroup.S = E₄ :=
    E₄.slash_action_eq' _ ⟨ModularGroup.S, rfl⟩
  have h1 := congrFun (normalizedDerivOfComplex_SL_slash (k := 4) mdiff_E4
    (γ := ModularGroup.S)) τ
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : (ModularGroup.S 1 0 : ℂ) = 1 := by simp [ModularGroup.S]
  have h3 : (τ : ℂ) ^ (-(4 + 2) : ℤ) = ((τ : ℂ) ^ 6)⁻¹ := by
    rw [show (-(4 + 2) : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  simp only [Pi.sub_apply] at h1
  rw [h, slash_S_apply, ModularGroup.denom_S, h2, h3, Int.cast_ofNat] at h1
  generalize normalizedDerivOfComplex (⇑E₄) (ModularGroup.S • τ) = x at h1 ⊢
  rw [h1]
  field_simp
  ring

private lemma DE4_T (τ : ℍ) : normalizedDerivOfComplex E₄ (ModularGroup.T • τ) =
    normalizedDerivOfComplex E₄ τ := by
  have h : (E₄ : ℍ → ℂ) ∣[(4 : ℤ)] ModularGroup.T = E₄ :=
    E₄.slash_action_eq' _ ⟨ModularGroup.T, rfl⟩
  have h1 := congrFun (normalizedDerivOfComplex_SL_slash (k := 4) mdiff_E4
    (γ := ModularGroup.T)) τ
  simp only [Pi.sub_apply] at h1
  rw [h, slash_T_apply] at h1
  have h2 : (ModularGroup.T 1 0 : ℂ) = 0 := by simp [ModularGroup.T]
  rw [h2] at h1
  simpa using h1.symm

end Identities

section Axis

open UpperHalfPlane hiding I
open Complex Filter Asymptotics ModularForm EisensteinSeries Derivative Set
open scoped Manifold MatrixGroups Topology Real ComplexConjugate

/-- The point `i t` on the imaginary axis in the upper half-plane (for `t > 0`). -/
private noncomputable def ax (t : ℝ) : ℍ := ofComplex (t * I)

private lemma coe_ax {t : ℝ} (ht : 0 < t) : (ax t : ℂ) = t * I := by
  rw [ax, ofComplex_apply_of_im_pos (by simpa using ht)]

private lemma im_ax {t : ℝ} (ht : 0 < t) : (ax t).im = t := by
  rw [← coe_im, coe_ax ht]; simp

private lemma ax_inv {t : ℝ} (ht : 0 < t) : ax t⁻¹ = ModularGroup.S • ax t := by
  ext1
  rw [coe_S, coe_ax ht, coe_ax (inv_pos.mpr ht)]
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  field_simp
  rw [I_sq]

private lemma tendsto_ax : Tendsto ax atTop atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (im_ax ht).symm

/-- A holomorphic function that is real on the imaginary axis has a real normalised derivative
there, equal to `-1 / (2π)` times the derivative in `t`. -/
private lemma axis_deriv {F : ℍ → ℂ} (hF : MDiff F) {h : ℝ → ℝ}
    (hh : ∀ t, 0 < t → F (ax t) = h t) {t : ℝ} (ht : 0 < t) :
    ∃ d : ℝ, normalizedDerivOfComplex F (ax t) = d ∧ HasDerivAt h (-(2 * π * d)) t := by
  have h1 : HasDerivAt (F ∘ ofComplex) (deriv (F ∘ ofComplex) (ax t)) (ax t) :=
    (UpperHalfPlane.mdifferentiableAt_iff.mp (hF (ax t))).hasDerivAt
  set D' := deriv (F ∘ ofComplex) (ax t) with hD'
  rw [coe_ax ht] at h1
  have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
  have h3 : HasDerivAt (fun s : ℝ ↦ F (ax s)) (D' * I) t := h1.comp_of_eq t h2 rfl
  have h4 : HasDerivAt (fun s : ℝ ↦ (h s : ℂ)) (D' * I) t :=
    h3.congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds ht] with s hs using (hh s hs).symm)
  have h5 : HasDerivAt h (D' * I).re t := by
    have h7 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h4
    have e : (⇑Complex.reCLM ∘ fun s : ℝ ↦ (h s : ℂ)) = h := by funext s; simp
    rwa [e] at h7
  have h6 : (D' * I).im = 0 := by
    have h7 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (D' * I).im t := by
      have h8 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h4
      have e : (⇑Complex.imCLM ∘ fun s : ℝ ↦ (h s : ℂ)) = fun _ ↦ 0 := by funext s; simp
      rwa [e] at h8
    exact h7.unique (hasDerivAt_const t 0)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨-(D' * I).re / (2 * π), ?_, h5.congr_deriv (by field_simp)⟩
  have h8 : D' * I = ((D' * I).re : ℂ) := by
    apply Complex.ext <;> simp only [ofReal_re, ofReal_im, h6]
  have h9 : D' = -I * ((D' * I).re : ℂ) := by
    rw [← h8]; linear_combination D' * I_sq
  rw [normalizedDerivOfComplex, ← hD']
  generalize (D' * I).re = r at h9
  rw [h9]
  push_cast
  field_simp

private lemma theta_real {z τ : ℂ} (h1 : jacobiTheta₂ (conj z) τ = jacobiTheta₂ z τ)
    (h2 : -conj τ = τ) : ∃ r : ℝ, jacobiTheta₂ z τ = r := by
  have h := jacobiTheta₂_conj z τ
  rw [h2, h1, Complex.conj_eq_iff_real] at h
  exact h

private lemma axis_nonneg {t : ℝ} (ht : 0 < t) :
    (∃ r : ℝ, 0 ≤ r ∧ thV (ax t) = r) ∧ ∃ r : ℝ, 0 ≤ r ∧ thW (ax t) = r := by
  have hc : -conj ((t : ℂ) * I) = t * I := by simp
  constructor
  · obtain ⟨r, hr⟩ := theta_real (z := t * I / 2) (τ := t * I) (by
      rw [show (t : ℂ) * I / 2 = ((t / 2 : ℝ) : ℂ) * I by push_cast; ring, map_mul, conj_ofReal,
        conj_I, mul_neg, jacobiTheta₂_neg_left]) hc
    refine ⟨rexp (-π * t) * r ^ 4, by positivity, ?_⟩
    rw [thV, coe_ax ht, hr]
    push_cast
    congr 2
    linear_combination (π * t : ℂ) * I_sq
  · obtain ⟨r, hr⟩ := theta_real (z := 1 / 2) (τ := t * I) (by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, conj_ofReal]) hc
    refine ⟨r ^ 4, by positivity, ?_⟩
    rw [thW, coe_ax ht, jacobiTheta_one_add, hr]
    push_cast; rfl

private noncomputable def vv (t : ℝ) : ℝ := (thV (ax t)).re
private noncomputable def ww (t : ℝ) : ℝ := (thW (ax t)).re
private noncomputable def ee (t : ℝ) : ℝ := (E2 (ax t)).re

private lemma vv_eq {t : ℝ} (ht : 0 < t) : thV (ax t) = vv t := by
  obtain ⟨⟨r, -, hr⟩, -⟩ := axis_nonneg ht
  rw [vv, hr, ofReal_re]

private lemma ww_eq {t : ℝ} (ht : 0 < t) : thW (ax t) = ww t := by
  obtain ⟨-, ⟨r, -, hr⟩⟩ := axis_nonneg ht
  rw [ww, hr, ofReal_re]

private lemma theta_ne (τ : ℍ) : thU τ ≠ 0 ∧ thV τ ≠ 0 ∧ thW τ ≠ 0 := by
  have h := discriminant_ne_zero τ
  rw [disc_eq] at h
  refine ⟨fun h0 ↦ h ?_, fun h0 ↦ h ?_, fun h0 ↦ h ?_⟩ <;> simp [h0]

private lemma vv_pos {t : ℝ} (ht : 0 < t) : 0 < vv t := by
  obtain ⟨⟨r, h0, hr⟩, -⟩ := axis_nonneg ht
  have h1 := (theta_ne (ax t)).2.1
  rw [hr] at h1
  rw [vv, hr, ofReal_re]
  exact lt_of_le_of_ne h0 fun h ↦ h1 (by rw [← h]; simp)

private lemma ww_pos {t : ℝ} (ht : 0 < t) : 0 < ww t := by
  obtain ⟨-, ⟨r, h0, hr⟩⟩ := axis_nonneg ht
  have h1 := (theta_ne (ax t)).2.2
  rw [hr] at h1
  rw [ww, hr, ofReal_re]
  exact lt_of_le_of_ne h0 fun h ↦ h1 (by rw [← h]; simp)

private lemma q_ax {t : ℝ} (ht : 0 < t) :
    Function.Periodic.qParam 1 (ax t : ℂ) = ((rexp (-(2 * π * t)) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, coe_ax ht, ofReal_exp]
  congr 1
  push_cast
  linear_combination (2 * π * t : ℂ) * I_sq

private lemma ee_eq {t : ℝ} (ht : 0 < t) : E2 (ax t) = ee t ∧ ee t ≤ 1 := by
  have h := hasSum_qExpansion_E2 (z := ax t)
  have hq : cexp (2 * π * I * (ax t : ℂ)) = ((rexp (-(2 * π * t)) : ℝ) : ℂ) := by
    rw [← q_ax ht, Function.Periodic.qParam]; simp
  rw [hq] at h
  set c : ℕ → ℝ := fun m ↦ (if m = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 m : ℝ)) *
    rexp (-(2 * π * t)) ^ m with hc
  have h1 : HasSum (fun m ↦ (c m : ℂ)) (E2 (ax t)) := by
    refine h.congr_fun fun m ↦ ?_
    simp only [hc, smul_eq_mul]
    split_ifs <;> push_cast <;> rfl
  have h2 : HasSum c (ee t) := by
    have h3 := Complex.hasSum_re h1
    simp only [ofReal_re] at h3
    exact h3
  have h3 : E2 (ax t) = ee t := h1.unique (by exact_mod_cast Complex.hasSum_ofReal.mpr h2)
  refine ⟨h3, hasSum_le (fun m ↦ ?_) h2 (hasSum_ite_eq (0 : ℕ) (1 : ℝ))⟩
  simp only [hc]
  split_ifs with hm
  · simp [hm]
  · have : 0 ≤ (ArithmeticFunction.sigma 1 m : ℝ) * rexp (-(2 * π * t)) ^ m := by positivity
    linarith

private noncomputable def e4 (t : ℝ) : ℝ := vv t ^ 2 + vv t * ww t + ww t ^ 2

private lemma e4_eq {t : ℝ} (ht : 0 < t) : E₄ (ax t) = e4 t := by
  rw [E4_eq, vv_eq ht, ww_eq ht, e4]; push_cast; rfl

private lemma e4_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ (if m = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 m : ℝ)) *
      rexp (-(2 * π * t)) ^ m) (e4 t) := by
  have h := ModularForm.hasSum_qExpansion (h := 1) E₄ one_pos one_mem_strictPeriods_SL (ax t)
  rw [q_ax ht, e4_eq ht] at h
  have h1 := Complex.hasSum_re h
  rw [ofReal_re] at h1
  refine h1.congr_fun fun m ↦ ?_
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩, show bernoulli 4 = -1 / 30 by decide +kernel,
    ← ofReal_pow, re_mul_ofReal]
  congr 1
  split_ifs
  · simp
  · norm_num

private lemma one_le_e4 {t : ℝ} (ht : 0 < t) : 1 ≤ e4 t := by
  have h := le_hasSum (e4_hasSum ht) 0 fun m _ ↦ by split_ifs <;> positivity
  simpa using h

private lemma e4_antitone : AntitoneOn e4 (Ioi 0) := by
  intro s hs t ht hst
  refine hasSum_le (fun m ↦ ?_) (e4_hasSum ht) (e4_hasSum hs)
  refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> positivity)
  gcongr

private noncomputable def e6 (t : ℝ) : ℝ :=
  (2 * vv t + ww t) * (vv t + 2 * ww t) * (ww t - vv t) / 2

private lemma e6_eq {t : ℝ} (ht : 0 < t) : E₆ (ax t) = e6 t := by
  rw [E6_eq, vv_eq ht, ww_eq ht, e6]; push_cast; rfl

/-- The normalised derivative of `E₄` on the imaginary axis. -/
private noncomputable def xx (t : ℝ) : ℝ := (ee t * e4 t - e6 t) / 3

private lemma xx_eq {t : ℝ} (ht : 0 < t) : normalizedDerivOfComplex E₄ (ax t) = xx t := by
  rw [normalizedDerivOfComplex_E₄]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  rw [(ee_eq ht).1, e4_eq ht, e6_eq ht, xx]
  push_cast; ring

private lemma xx_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ xx t := by
  obtain ⟨d, h1, h2⟩ := axis_deriv mdiff_E4 (fun t ht ↦ e4_eq ht) ht
  rw [xx_eq ht] at h1
  have h3 : xx t = d := by exact_mod_cast h1
  have h4 := e4_antitone.derivWithin_nonpos (x := t)
  rw [derivWithin_of_isOpen isOpen_Ioi ht, h2.deriv] at h4
  rw [h3]
  nlinarith [Real.pi_pos]

/-- The differential equations of the theta constants on the imaginary axis. -/
private lemma theta_ode {t : ℝ} (ht : 0 < t) :
    HasDerivAt vv (-(2 * π * (vv t * (ee t + vv t + 2 * ww t) / 6))) t ∧
    HasDerivAt ww (-(2 * π * (ww t * (ee t - 2 * vv t - ww t) / 6))) t := by
  have hu : ∀ t, 0 < t → thU (ax t) = ((vv t + ww t : ℝ) : ℂ) := fun t ht ↦ by
    rw [jacobi_identity, vv_eq ht, ww_eq ht]; push_cast; rfl
  obtain ⟨a, a1, a2⟩ := axis_deriv mdiff_thU hu ht
  obtain ⟨b, b1, b2⟩ := axis_deriv mdiff_thV (fun t ht ↦ vv_eq ht) ht
  obtain ⟨c, c1, c2⟩ := axis_deriv mdiff_thW (fun t ht ↦ ww_eq ht) ht
  have h := sum_sq_zero (ax t)
  simp only [dA, dB, dC, serreDerivative, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
    smul_eq_mul] at h
  rw [a1, b1, c1, hu t ht, vv_eq ht, ww_eq ht, (ee_eq ht).1] at h
  have h1 : (a - ee t * (vv t + ww t) / 6 - (vv t + ww t) * (vv t - ww t) / 6) ^ 2 +
      (b - vv t * (ee t + vv t + 2 * ww t) / 6) ^ 2 +
      (c - ww t * (ee t - 2 * vv t - ww t) / 6) ^ 2 = 0 := by
    rw [← Complex.ofReal_eq_zero, ← h]
    push_cast
    ring
  have hb : b - vv t * (ee t + vv t + 2 * ww t) / 6 = 0 := by
    rw [← sq_eq_zero_iff]; nlinarith [sq_nonneg (a - ee t * (vv t + ww t) / 6 -
      (vv t + ww t) * (vv t - ww t) / 6), sq_nonneg (b - vv t * (ee t + vv t + 2 * ww t) / 6),
      sq_nonneg (c - ww t * (ee t - 2 * vv t - ww t) / 6)]
  have hc : c - ww t * (ee t - 2 * vv t - ww t) / 6 = 0 := by
    rw [← sq_eq_zero_iff]; nlinarith [sq_nonneg (a - ee t * (vv t + ww t) / 6 -
      (vv t + ww t) * (vv t - ww t) / 6), sq_nonneg (b - vv t * (ee t + vv t + 2 * ww t) / 6),
      sq_nonneg (c - ww t * (ee t - 2 * vv t - ww t) / 6)]
  rw [sub_eq_zero] at hb hc
  rw [← hb, ← hc]
  exact ⟨b2, c2⟩

private lemma ee_ode {t : ℝ} (ht : 0 < t) :
    HasDerivAt ee (-(2 * π * ((ee t ^ 2 - e4 t) / 12))) t := by
  obtain ⟨d, h1, h2⟩ := axis_deriv E2_mdifferentiable (fun t ht ↦ (ee_eq ht).1) ht
  rw [normalizedDerivOfComplex_E₂] at h1
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul] at h1
  rw [(ee_eq ht).1, e4_eq ht] at h1
  have h3 : d = (ee t ^ 2 - e4 t) / 12 := by
    have : ((d : ℝ) : ℂ) = (((ee t ^ 2 - e4 t) / 12 : ℝ) : ℂ) := by
      rw [← h1]; push_cast; ring
    exact_mod_cast this
  rwa [h3] at h2

private noncomputable def gg (t : ℝ) : ℝ :=
  vv t ^ 3 * (2 * vv t ^ 2 + 5 * vv t * ww t + 5 * ww t ^ 2)

private lemma gg_pos {t : ℝ} (ht : 0 < t) : 0 < gg t := by
  have := vv_pos ht; have := ww_pos ht
  rw [gg]; positivity

/-- The derivative of the ratio `x² / g`, in factored form. -/
private lemma ratio_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t ↦ xx t ^ 2 / gg t)
      (-(2 * π * (xx t * (5 / 4 * vv t ^ 3 * ww t ^ 2 * (vv t + ww t) ^ 2 *
        (2 * e4 t - ee t * (vv t + 2 * ww t))) / gg t ^ 2))) t := by
  obtain ⟨hv, hw⟩ := theta_ode ht
  have he := ee_ode ht
  have hg0 := (gg_pos ht).ne'
  have h4 : HasDerivAt e4 _ t := ((hv.pow 2).add (hv.mul hw)).add (hw.pow 2)
  have h6 : HasDerivAt e6 _ t :=
    ((((hv.const_mul 2).add hw).mul (hv.add (hw.const_mul 2))).mul (hw.sub hv)).div_const 2
  have hx : HasDerivAt xx _ t := ((he.mul h4).sub h6).div_const 3
  have hg : HasDerivAt gg _ t := (hv.pow 3).mul ((((hv.pow 2).const_mul 2).add
    ((hv.const_mul 5).mul hw)).add ((hw.pow 2).const_mul 5))
  have aux : ∀ A B C : ℝ, A = -(2 * π * B) → A / C = -(2 * π * (B / C)) := by
    rintro A B C rfl; ring
  refine ((hx.pow 2).div hg hg0).congr_deriv (aux _ _ _ ?_)
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, xx, gg, e4, e6]
  push_cast
  ring

private lemma ratio_antitone : AntitoneOn (fun t ↦ xx t ^ 2 / gg t) (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun t ht ↦ (ratio_deriv ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (ratio_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  have ht : 0 < t := interior_subset ht
  rw [(ratio_deriv ht).deriv, neg_nonpos]
  have hv := vv_pos ht
  have hw := ww_pos ht
  have hx := xx_nonneg ht
  have h1 := one_le_e4 ht
  have h2 := (ee_eq ht).2
  have h3 : vv t + 2 * ww t ≤ 2 * e4 t := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    have h5 : (vv t + 2 * ww t) ^ 2 ≤ 4 * e4 t := by rw [e4]; nlinarith [sq_nonneg (vv t)]
    nlinarith
  have h4 : 0 ≤ 2 * e4 t - ee t * (vv t + 2 * ww t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ vv t + 2 * ww t by positivity)]
  positivity

end Axis

section Limits

open UpperHalfPlane hiding I
open Complex Filter Asymptotics ModularForm EisensteinSeries Derivative Set
open scoped Manifold MatrixGroups Topology Real

/-- The parameter `e^{2πiτ}`. -/
private noncomputable def qq (τ : ℍ) : ℂ := Function.Periodic.qParam 1 (τ : ℂ)

private lemma norm_qq (τ : ℍ) : ‖qq τ‖ = rexp (-(2 * π) * τ.im) := by
  rw [qq, Function.Periodic.qParam, Complex.norm_exp]
  congr 1
  simp

private lemma qq_ne (τ : ℍ) : qq τ ≠ 0 := Complex.exp_ne_zero _

private lemma norm_qq_lt (τ : ℍ) : ‖qq τ‖ < 1 := by
  rw [norm_qq, Real.exp_lt_one_iff]
  have := mul_pos Real.pi_pos τ.im_pos
  linarith

private lemma tendsto_qq : Tendsto qq atImInfty (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_qq]
  exact tendsto_exp_im (by simp [Real.pi_pos])

private lemma tendsto_slope_E {k : ℤ} (F : ModularForm 𝒮ℒ k) {c : ℂ}
    (h0 : (qExpansion 1 F).coeff 0 = 1) (h1 : (qExpansion 1 F).coeff 1 = c) :
    Tendsto (fun τ ↦ (F τ - 1) / qq τ) atImInfty (𝓝 c) := by
  have ha := ModularFormClass.analyticAt_cuspFunction_zero (h := 1) F one_pos
    one_mem_strictPeriods_SL
  rw [qExpansion_coeff] at h0 h1
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
    iteratedDeriv_zero, iteratedDeriv_one] at h0 h1
  have hd := ha.differentiableAt.hasDerivAt
  rw [h1, hasDerivAt_iff_tendsto_slope] at hd
  have hq : Tendsto qq atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_qq, Eventually.of_forall qq_ne⟩
  refine (hd.comp hq).congr fun τ ↦ ?_
  have he : cuspFunction 1 F (qq τ) = F τ :=
    SlashInvariantFormClass.eq_cuspFunction F τ one_mem_strictPeriods_SL one_ne_zero
  rw [Function.comp_apply, slope_def_field, he, h0, sub_zero]

private lemma tendsto_slope_E4 : Tendsto (fun τ ↦ (E₄ τ - 1) / qq τ) atImInfty (𝓝 240) :=
  tendsto_slope_E E₄ (E_qExpansion_coeff_zero (by norm_num) (by decide)) E₄_qExpansion_coeff_one

private lemma tendsto_slope_E6 : Tendsto (fun τ ↦ (E₆ τ - 1) / qq τ) atImInfty (𝓝 (-504)) :=
  tendsto_slope_E E₆ (E_qExpansion_coeff_zero (by norm_num) (by decide)) E₆_qExpansion_coeff_one

private lemma tendsto_E4 : Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) := by
  have h := (tendsto_slope_E4.mul tendsto_qq).add_const 1
  rw [mul_zero, zero_add] at h
  exact h.congr fun τ ↦ by rw [div_mul_cancel₀ _ (qq_ne τ)]; ring

private lemma tendsto_E6 : Tendsto (E₆ : ℍ → ℂ) atImInfty (𝓝 1) := by
  have h := (tendsto_slope_E6.mul tendsto_qq).add_const 1
  rw [mul_zero, zero_add] at h
  exact h.congr fun τ ↦ by rw [div_mul_cancel₀ _ (qq_ne τ)]; ring

private lemma tendsto_disc : Tendsto (fun τ ↦ discriminant τ / qq τ) atImInfty (𝓝 1) := by
  have h := ((tendsto_slope_E4.mul (((tendsto_E4.pow 2).add tendsto_E4).add_const 1)).sub
    (tendsto_slope_E6.mul (tendsto_E6.add_const 1))).div_const 1728
  norm_num at h
  refine h.congr fun τ ↦ ?_
  rw [discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

private lemma tendsto_DE4 :
    Tendsto (fun τ ↦ normalizedDerivOfComplex E₄ τ / qq τ) atImInfty (𝓝 240) := by
  have ha := ModularFormClass.analyticAt_cuspFunction_zero (h := 1) E₄ one_pos
    one_mem_strictPeriods_SL
  have h1 := E₄_qExpansion_coeff_one
  rw [qExpansion_coeff] at h1
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one] at h1
  have h2 := ha.deriv.continuousAt.tendsto.comp tendsto_qq
  rw [h1] at h2
  refine h2.congr fun τ ↦ ?_
  have h3 := (ModularFormClass.differentiableAt_cuspFunction (h := 1) E₄ one_pos
    one_mem_strictPeriods_SL (norm_qq_lt τ)).hasDerivAt
  have h4 : HasDerivAt (fun z : ℂ ↦ Function.Periodic.qParam 1 z) (2 * π * I * qq τ) (τ : ℂ) := by
    have := (((hasDerivAt_id (τ : ℂ)).const_mul (2 * π * I)).div_const ((1 : ℝ) : ℂ)).cexp
    refine this.congr_deriv ?_
    simp only [id, qq, Function.Periodic.qParam, ofReal_one, mul_one, div_one]
    ring
  have h5 := h3.comp (τ : ℂ) h4
  have h6 : HasDerivAt ((E₄ : ℍ → ℂ) ∘ ofComplex) _ (τ : ℂ) := h5.congr_of_eventuallyEq (by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    have := SlashInvariantFormClass.eq_cuspFunction (h := 1) E₄ (⟨z, hz⟩ : ℍ)
      one_mem_strictPeriods_SL one_ne_zero
    rw [Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_pos hz]
    exact this.symm)
  rw [Function.comp_apply, normalizedDerivOfComplex, h6.deriv]
  have := qq_ne τ
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- Growth of order `e^{a Im τ}` along the filter `l`. -/
private def BO (l : Filter ℍ) (f : ℍ → ℂ) (a : ℝ) : Prop := f =O[l] fun τ : ℍ ↦ rexp (a * τ.im)

variable {l : Filter ℍ} {f g : ℍ → ℂ} {a b c : ℝ}

private lemma BO.mul (hf : BO l f a) (hg : BO l g b) : BO l (fun τ ↦ f τ * g τ) (a + b) :=
  (IsBigO.mul hf hg).congr_right fun τ ↦ by rw [← Real.exp_add]; ring_nf

private lemma BO.weak (hf : BO l f a) (hab : a ≤ b) : BO l f b :=
  hf.trans (IsBigO.of_bound 1 (Eventually.of_forall fun τ ↦ by
    rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right hab τ.im_pos.le))

private lemma BO.add (hf : BO l f a) (hg : BO l g a) :
    BO l (fun τ ↦ f τ + g τ) a := IsBigO.add hf hg

private lemma BO.const_mul (hf : BO l f a) (k : ℂ) : BO l (fun τ ↦ k * f τ) a :=
  IsBigO.const_mul_left hf k

private lemma BO.of_tendsto {k : ℂ} (hf : Tendsto f l (𝓝 k)) : BO l f 0 :=
  (hf.isBigO_one ℝ).congr_right fun τ ↦ by simp

private lemma BO.mono {l' : Filter ℍ} (hf : BO l f a) (h : l' ≤ l) : BO l' f a := IsBigO.mono hf h

private lemma BO.tendsto (hf : BO l f a) (ha : a < 0) (hl : l ≤ atImInfty) : Tendsto f l (𝓝 0) :=
  IsBigO.trans_tendsto hf ((tendsto_exp_im ha).mono_left hl)

private lemma BO.of_div_qq {k : ℂ} (hf : Tendsto (fun τ ↦ f τ / qq τ) l (𝓝 k)) :
    BO l f (-(2 * π)) := by
  have h1 : BO l qq (-(2 * π)) := IsBigO.of_bound 1 (Eventually.of_forall fun τ ↦ by
    rw [norm_qq, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le])
  have h2 := (BO.of_tendsto hf).mul h1
  rw [zero_add] at h2
  refine IsBigO.congr_left h2 fun τ ↦ ?_
  rw [div_mul_cancel₀ _ (qq_ne τ)]

private lemma BO_disc_inv : BO atImInfty (fun τ ↦ (discriminant τ)⁻¹) (2 * π) := by
  have h1 : BO atImInfty (fun τ ↦ (qq τ)⁻¹) (2 * π) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun τ ↦ by
      rw [norm_inv, norm_qq, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_neg,
        neg_mul, neg_neg])
  have h2 := (BO.of_tendsto (tendsto_disc.inv₀ one_ne_zero)).mul h1
  rw [zero_add] at h2
  refine IsBigO.congr_left h2 fun τ ↦ ?_
  have := qq_ne τ
  have := discriminant_ne_zero τ
  field_simp

private lemma BO_DE4 : BO atImInfty (normalizedDerivOfComplex E₄) (-(2 * π)) :=
  BO.of_div_qq tendsto_DE4

private lemma BO_V : BO atImInfty thV (-π) := thV_isBigO

/-- The strip `|Re τ| ≤ 1` near `i∞`. -/
private def strip : Filter ℍ := atImInfty ⊓ 𝓟 {τ : ℍ | |τ.re| ≤ 1}

private lemma BO_coe {δ : ℝ} (hδ : 0 < δ) : BO strip (fun τ ↦ (τ : ℂ)) δ := by
  refine IsBigO.of_bound (1 + 1 / δ) ?_
  filter_upwards [mem_inf_of_right (mem_principal_self {τ : ℍ | |τ.re| ≤ 1})] with τ hτ
  have h1 : ‖(τ : ℂ)‖ ≤ |τ.re| + |τ.im| := Complex.norm_le_abs_re_add_abs_im _
  rw [abs_of_pos τ.im_pos] at h1
  have h2 := Real.add_one_le_exp (δ * τ.im)
  have h3 : τ.im ≤ 1 / δ * rexp (δ * τ.im) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hδ]
    linarith
  have h4 : 1 ≤ rexp (δ * τ.im) := Real.one_le_exp (mul_pos hδ τ.im_pos).le
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have : |τ.re| ≤ 1 := hτ
  linarith

/-- The numerator that cancels the exponential growth. -/
private lemma BO_num : BO atImInfty (fun τ ↦ thW τ ^ 3 * (2 * thW τ ^ 2 + 5 * thV τ * thW τ +
    5 * thV τ ^ 2) - 2 * E₄ τ ^ 2) (-(2 * π)) := by
  have he : BO atImInfty (fun τ ↦ E₄ τ - 1) (-(2 * π)) := BO.of_div_qq tendsto_slope_E4
  have hw : BO atImInfty (fun τ ↦ thW τ - 1) (-π) := thW_sub_one
  have hv := BO_V
  have tw := tendsto_thW
  have tw' := tw.sub_const 1
  have hww := (hw.mul hw).weak (show -π + -π ≤ -(2 * π) by linarith)
  have hvw := (hv.mul hw).weak (show -π + -π ≤ -(2 * π) by linarith)
  have hvv := (hv.mul hv).weak (show -π + -π ≤ -(2 * π) by linarith)
  have a1 := he.mul (BO.of_tendsto ((tendsto_E4.sub_const 1).const_mul (-2) |>.add_const 1))
  have a2 := hww.mul (BO.of_tendsto ((((tw'.pow 3).mul_const 2).add ((tw'.pow 2).mul_const 10)).add
    (tw'.mul_const 20) |>.add_const 15))
  have a3 := hvw.mul (BO.of_tendsto ((((tw'.pow 3).mul_const 5).add ((tw'.pow 2).mul_const 20)).add
    (tw'.mul_const 30) |>.add_const 15))
  have a4 := hvv.mul (BO.of_tendsto (((tw.pow 3).mul_const 5).sub_const 5))
  have := ((a1.add a2).add a3).add a4
  rw [add_zero] at this
  refine IsBigO.congr_left this fun τ ↦ ?_
  rw [E4_eq]
  ring

end Limits

section Kernels

open UpperHalfPlane hiding I
open Complex Filter Asymptotics ModularForm EisensteinSeries Derivative Set
open scoped Manifold MatrixGroups Topology Real

private noncomputable def psiN (τ : ℍ) : ℂ :=
  thW τ ^ 3 * (2 * thW τ ^ 2 + 5 * thV τ * thW τ + 5 * thV τ ^ 2) / (2 * discriminant τ)

private noncomputable def psiS (τ : ℍ) : ℂ :=
  -(thV τ ^ 3 * (2 * thV τ ^ 2 + 5 * thV τ * thW τ + 5 * thW τ ^ 2)) / (2 * discriminant τ)

private noncomputable def phiK (τ : ℍ) : ℂ :=
  9 * ((τ : ℂ) * normalizedDerivOfComplex E₄ τ + 2 / (π * I) * E₄ τ) ^ 2 / discriminant τ

private noncomputable def phiL (τ : ℍ) : ℂ :=
  9 * normalizedDerivOfComplex E₄ τ ^ 2 / discriminant τ

private noncomputable def KH (c : ℂ) (τ : ℍ) : ℂ := I * (phiK τ + c * psiN τ)

private noncomputable def LH (c : ℂ) (τ : ℍ) : ℂ := I * (phiL τ + c * psiS τ)

private lemma KH_S (c : ℂ) (τ : ℍ) : KH c (ModularGroup.S • τ) = ((τ : ℂ) ^ 2)⁻¹ * LH c τ := by
  have h0 : (τ : ℂ) ≠ 0 := ne_zero τ
  have hd := discriminant_ne_zero τ
  have h1 : discriminant (ModularGroup.S • τ) = (τ : ℂ) ^ 12 * discriminant τ := by
    rw [disc_eq, disc_eq, thU_S, thV_S, thW_S]; ring
  have h2 : E₄ (ModularGroup.S • τ) = (τ : ℂ) ^ 4 * E₄ τ := modularForm_S (k := 4) E₄ τ
  have h3 : -1 / (τ : ℂ) * ((τ : ℂ) ^ 6 * normalizedDerivOfComplex E₄ τ +
      2 / (π * I) * (τ : ℂ) ^ 5 * E₄ τ) + 2 / (π * I) * ((τ : ℂ) ^ 4 * E₄ τ) =
      -((τ : ℂ) ^ 5 * normalizedDerivOfComplex E₄ τ) := by
    generalize 2 / (π * I) = e
    field_simp
    ring
  rw [KH, LH, phiK, psiN, phiL, psiS, coe_S, DE4_S, h1, h2, h3, thV_S, thW_S]
  field_simp

/-- The values of the modular functions at `σ = τ ± 1` in terms of those at `τ`. -/
private structure Nb (τ σ : ℍ) : Prop where
  v : thV σ = -thV τ
  w : thW σ = thV τ + thW τ
  d : normalizedDerivOfComplex E₄ σ = normalizedDerivOfComplex E₄ τ
  e : E₄ σ = E₄ τ
  s : discriminant σ = discriminant τ

private lemma nb_T (τ : ℍ) : Nb τ (ModularGroup.T • τ) where
  v := thV_T τ
  w := by rw [thW_T, jacobi_identity]
  d := DE4_T τ
  e := modularForm_T (k := 4) E₄ τ
  s := by rw [disc_eq, disc_eq, thU_T, thV_T, thW_T]; ring

private lemma Nb.symm {τ σ : ℍ} (h : Nb τ σ) : Nb σ τ where
  v := by rw [h.v, neg_neg]
  w := by rw [h.v, h.w]; ring
  d := h.d.symm
  e := h.e.symm
  s := h.s.symm

private lemma Nb.LH_eq {τ σ : ℍ} (h : Nb τ σ) (c : ℂ) : LH (-c) σ = LH c τ := by
  rw [LH, LH, phiL, psiS, phiL, psiS, h.v, h.w, h.d, h.s]
  ring

private lemma KH_diff {τ σ ρ : ℍ} (h : Nb τ σ) (h' : Nb τ ρ) (hσ : (σ : ℂ) = τ + 1)
    (hρ : (ρ : ℂ) = τ - 1) (c : ℂ) : KH c σ + KH c ρ - 2 * KH c τ = 2 * LH (-c) τ := by
  simp only [KH, LH, phiL, psiS, phiK, psiN, h.v, h.w, h.d, h.s, h.e, h'.v, h'.w, h'.d, h'.s, h'.e,
    hσ, hρ]
  ring

private lemma KH_sub {τ ρ : ℍ} (h' : Nb τ ρ) (hρ : (ρ : ℂ) = τ - 1) (c : ℂ) :
    KH c τ - KH c ρ = I * (18 * ((τ : ℂ) * (normalizedDerivOfComplex E₄ τ *
      normalizedDerivOfComplex E₄ τ * (discriminant τ)⁻¹)) + (-9) * (normalizedDerivOfComplex E₄ τ *
      normalizedDerivOfComplex E₄ τ * (discriminant τ)⁻¹) + 18 * (2 / (π * I)) * (E₄ τ *
      (normalizedDerivOfComplex E₄ τ / discriminant τ)) + c * psiS τ) := by
  simp only [KH, psiS, phiK, psiN, h'.v, h'.w, h'.d, h'.s, h'.e, hρ]
  ring

private lemma BO_psiS : BO atImInfty psiS (-π) := by
  have h1 := (((BO_V.mul BO_V).mul BO_V).mul (BO.of_tendsto ((((tendsto_thV.pow 2).const_mul 2).add
    ((tendsto_thV.const_mul 5).mul tendsto_thW)).add ((tendsto_thW.pow 2).const_mul 5)))).mul
    BO_disc_inv
  refine IsBigO.congr_left ((h1.weak (b := -π) (by linarith)).const_mul (-(1 / 2))) fun τ ↦ ?_
  rw [psiS]
  ring

private lemma BO_DD : BO atImInfty (fun τ ↦ normalizedDerivOfComplex E₄ τ *
    normalizedDerivOfComplex E₄ τ * (discriminant τ)⁻¹) (-(2 * π)) :=
  ((BO_DE4.mul BO_DE4).mul BO_disc_inv).weak (by linarith)

private lemma BO_LH (c : ℂ) : BO atImInfty (LH c) (-π) := by
  have h1 := (((BO_DD.weak (b := -π) (by linarith [Real.pi_pos])).const_mul 9).add
    (BO_psiS.const_mul c)).const_mul I
  refine IsBigO.congr_left h1 fun τ ↦ ?_
  rw [LH, phiL]
  ring

private lemma KH_decomp (c : ℂ) (τ : ℍ) : KH c τ = I * (9 * ((τ : ℂ) * (τ : ℂ) *
      (normalizedDerivOfComplex E₄ τ * normalizedDerivOfComplex E₄ τ * (discriminant τ)⁻¹)) +
      18 * (2 / (π * I)) * ((τ : ℂ) * (E₄ τ * (normalizedDerivOfComplex E₄ τ *
        (discriminant τ)⁻¹))) +
      c / 2 * ((thW τ ^ 3 * (2 * thW τ ^ 2 + 5 * thV τ * thW τ + 5 * thV τ ^ 2) - 2 * E₄ τ ^ 2) *
        (discriminant τ)⁻¹) + (c - 36 / π ^ 2) * (E₄ τ * E₄ τ * (discriminant τ)⁻¹)) := by
  have h : 9 * (2 / (π * I)) ^ 2 = (-36 / π ^ 2 : ℂ) := by
    rw [div_pow, mul_pow, I_sq]; ring
  rw [KH, phiK, psiN]
  linear_combination (I * E₄ τ ^ 2 * (discriminant τ)⁻¹) * h

private lemma BO_KH_pre {δ : ℝ} (hδ : 0 < δ) (c : ℂ) : BO strip (fun τ ↦ 9 * ((τ : ℂ) * (τ : ℂ) *
      (normalizedDerivOfComplex E₄ τ * normalizedDerivOfComplex E₄ τ * (discriminant τ)⁻¹)) +
      18 * (2 / (π * I)) * ((τ : ℂ) * (E₄ τ * (normalizedDerivOfComplex E₄ τ *
        (discriminant τ)⁻¹))) +
      c / 2 * ((thW τ ^ 3 * (2 * thW τ ^ 2 + 5 * thV τ * thW τ + 5 * thV τ ^ 2) - 2 * E₄ τ ^ 2) *
        (discriminant τ)⁻¹)) δ := by
  have hz := BO_coe (half_pos hδ)
  have h1 := ((hz.mul hz).mul (BO_DD.mono inf_le_left)).weak (b := δ) (by linarith [Real.pi_pos])
  have h2 := (hz.mul (((BO.of_tendsto tendsto_E4).mul (BO_DE4.mul BO_disc_inv)).mono
    inf_le_left)).weak (b := δ) (by linarith)
  have h3 := ((BO_num.mul BO_disc_inv).mono (inf_le_left : strip ≤ _)).weak (b := δ) (by linarith)
  exact ((h1.const_mul 9).add (h2.const_mul _)).add (h3.const_mul _)

private lemma BO_KH {δ : ℝ} (hδ : 0 < δ) (c : ℂ) : BO strip (KH c) (2 * π + δ) := by
  have h1 := (BO_KH_pre hδ c).weak (b := 2 * π + δ) (by linarith [Real.pi_pos])
  have h2 := ((((BO.of_tendsto tendsto_E4).mul (BO.of_tendsto tendsto_E4)).mul BO_disc_inv).mono
    (inf_le_left : strip ≤ _)).weak (b := 2 * π + δ) (by linarith)
  exact IsBigO.congr_left ((h1.add (h2.const_mul (c - 36 / π ^ 2))).const_mul I)
    fun τ ↦ (KH_decomp c τ).symm

private lemma BO_KH' {δ : ℝ} (hδ : 0 < δ) : BO strip (KH (36 / π ^ 2)) δ :=
  IsBigO.congr_left ((BO_KH_pre hδ (36 / π ^ 2)).const_mul I) fun τ ↦ by
    rw [KH_decomp, sub_self, zero_mul, add_zero]

private lemma strip_eventually {P : ℍ → Prop} (h : ∀ᶠ τ in strip, P τ) :
    ∀ᶠ T : ℝ in atTop, ∀ w : ℂ, w.im = T → |w.re| ≤ 1 → P (ofComplex w) := by
  rw [strip, eventually_inf_principal] at h
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp h
  filter_upwards [eventually_ge_atTop (max A 1)] with T hT w hw hr
  have hw0 : 0 < w.im := by rw [hw]; exact one_pos.trans_le ((le_max_right _ _).trans hT)
  have := hA (ofComplex w) (by
    rw [ofComplex_apply_of_im_pos hw0]
    change A ≤ w.im
    rw [hw]; exact (le_max_left _ _).trans hT)
  refine this ?_
  rw [ofComplex_apply_of_im_pos hw0]
  exact hr

private lemma KH_exp_small {c : ℂ} {a s : ℝ} (h : BO strip (KH c) a) (ha : a < π * s) (ε : ℝ)
    (hε : 0 < ε) : ∀ᶠ T : ℝ in atTop, ∀ w : ℂ, w.im = T → |w.re| ≤ 1 →
      ‖KH c (ofComplex w) * cexp (π * I * s * w)‖ ≤ ε := by
  have h1 : BO strip (fun τ : ℍ ↦ cexp (π * I * s * τ)) (-(π * s)) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun τ ↦ by
      rw [norm_cexp_path, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, coe_im, neg_mul])
  have h2 := ((h.mul h1).tendsto (by linarith) inf_le_left).norm
  rw [norm_zero] at h2
  filter_upwards [strip_eventually (h2.eventually_le_const hε), eventually_gt_atTop 0]
    with T hT hT0 w hw hr
  have := hT w hw hr
  rw [ofComplex_apply_of_im_pos (by rwa [hw])] at this ⊢
  exact this

private lemma ofComplex_add_one {w : ℂ} (hw : 0 < w.im) :
    ofComplex (w + 1) = ModularGroup.T • ofComplex w := by
  ext1
  rw [coe_T, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos (by simpa using hw)]
  exact add_comm _ _

private lemma ofComplex_neg_inv {w : ℂ} (hw : 0 < w.im) :
    ofComplex (-1 / w) = ModularGroup.S • ofComplex w := by
  ext1
  rw [coe_S, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos (im_neg_inv hw)]

private lemma coe_ofC {w : ℂ} (hw : 0 < w.im) : ((ofComplex w : ℍ) : ℂ) = w := by
  rw [ofComplex_apply_of_im_pos hw]

private lemma nb_add {w : ℂ} (hw : 0 < w.im) : Nb (ofComplex w) (ofComplex (w + 1)) := by
  rw [ofComplex_add_one hw]; exact nb_T _

private lemma nb_sub {w : ℂ} (hw : 0 < w.im) : Nb (ofComplex w) (ofComplex (w - 1)) := by
  have h := nb_add (w := w - 1) (by simpa using hw)
  rw [sub_add_cancel] at h
  exact h.symm

private lemma KH_sub_small (c : ℂ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ T : ℝ in atTop, ∀ w : ℂ, w.im = T →
    |w.re| ≤ 1 → ‖KH c (ofComplex w) - KH c (ofComplex (w - 1)) - 8640 / π‖ ≤ ε := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have t1 := (((BO_coe Real.pi_pos).mul (BO_DD.mono inf_le_left)).tendsto
    (by linarith [Real.pi_pos]) inf_le_left).const_mul (18 : ℂ)
  have t2 := (((BO_DD.mono inf_le_left).tendsto (l := strip) (by linarith [Real.pi_pos])
    inf_le_left)).const_mul (-9 : ℂ)
  have t3 : Tendsto (fun τ : ℍ ↦ normalizedDerivOfComplex E₄ τ / discriminant τ) strip (𝓝 240) := by
    have := (tendsto_DE4.div tendsto_disc one_ne_zero).mono_left (inf_le_left : strip ≤ _)
    rw [div_one] at this
    refine this.congr fun τ ↦ ?_
    rw [Pi.div_apply, div_div_div_cancel_right₀ (qq_ne τ)]
  have t4 := ((tendsto_E4.mono_left (inf_le_left : strip ≤ _)).mul t3).const_mul
    (18 * (2 / (π * I)))
  have t5 := ((BO_psiS.mono (inf_le_left : strip ≤ _)).tendsto (by linarith [Real.pi_pos])
    inf_le_left).const_mul c
  have t := ((((t1.add t2).add t4).add t5).const_mul I).sub_const (8640 / π : ℂ)
  have e : I * (18 * 0 + -9 * 0 + 18 * (2 / (π * I)) * (1 * 240) + c * 0) - 8640 / π = 0 := by
    have := I_ne_zero
    field_simp
    ring
  rw [e] at t
  have t' := t.norm
  rw [norm_zero] at t'
  filter_upwards [strip_eventually (t'.eventually_le_const hε), eventually_gt_atTop 0]
    with T hT hT0 w hw hr
  have hw0 : 0 < w.im := by rwa [hw]
  rw [KH_sub (nb_sub hw0) (by rw [coe_ofC hw0, coe_ofC (by simpa using hw0)])]
  exact hT w hw hr

private lemma mdiff_D : MDiff (normalizedDerivOfComplex E₄) := by
  have h : serreDerivative 0 E₄ = normalizedDerivOfComplex E₄ := by
    funext τ; simp [serreDerivative]
  rw [← h]
  exact serreDerivative_mdifferentiable 0 mdiff_E4

private lemma diff_disc :
    DifferentiableOn ℂ (fun w ↦ discriminant (ofComplex w)) {w | 0 < w.im} := by
  have hU := UpperHalfPlane.mdifferentiable_iff.mp mdiff_thU
  have hV := UpperHalfPlane.mdifferentiable_iff.mp mdiff_thV
  have hW := UpperHalfPlane.mdifferentiable_iff.mp mdiff_thW
  exact ((((hU.mul hV).mul hW).pow 2).div_const 256).congr fun w _ ↦ disc_eq _

private lemma diff_KH (c : ℂ) : DifferentiableOn ℂ (fun w ↦ KH c (ofComplex w)) {w | 0 < w.im} := by
  have hV := UpperHalfPlane.mdifferentiable_iff.mp mdiff_thV
  have hW := UpperHalfPlane.mdifferentiable_iff.mp mdiff_thW
  have hE := UpperHalfPlane.mdifferentiable_iff.mp mdiff_E4
  have hD := UpperHalfPlane.mdifferentiable_iff.mp mdiff_D
  have h0 : ∀ w ∈ {w : ℂ | 0 < w.im}, discriminant (ofComplex w) ≠ 0 :=
    fun w _ ↦ discriminant_ne_zero _
  have h1 := ((((((differentiableOn_id.mul hD).add (hE.const_mul (2 / (π * I)))).pow 2).const_mul
    9).div diff_disc h0).add ((((hW.pow 3).mul ((((hW.pow 2).const_mul 2).add
      ((hV.const_mul 5).mul hW)).add ((hV.pow 2).const_mul 5))).div (diff_disc.const_mul 2)
      (fun w hw ↦ mul_ne_zero two_ne_zero (h0 w hw))).const_mul c)).const_mul I
  refine h1.congr fun w hw ↦ ?_
  simp [KH, phiK, psiN, coe_ofC hw]

private lemma diff_LH (c : ℂ) : DifferentiableOn ℂ (fun w ↦ LH c (ofComplex w)) {w | 0 < w.im} := by
  have hV := UpperHalfPlane.mdifferentiable_iff.mp mdiff_thV
  have hW := UpperHalfPlane.mdifferentiable_iff.mp mdiff_thW
  have hD := UpperHalfPlane.mdifferentiable_iff.mp mdiff_D
  have h0 : ∀ w ∈ {w : ℂ | 0 < w.im}, discriminant (ofComplex w) ≠ 0 :=
    fun w _ ↦ discriminant_ne_zero _
  have h1 := ((((hD.pow 2).const_mul 9).div diff_disc h0).add ((((hV.pow 3).mul
    ((((hV.pow 2).const_mul 2).add ((hV.const_mul 5).mul hW)).add
      ((hW.pow 2).const_mul 5))).neg.div (diff_disc.const_mul 2)
      (fun w hw ↦ mul_ne_zero two_ne_zero (h0 w hw))).const_mul c)).const_mul I
  refine h1.congr fun w hw ↦ ?_
  simp [LH, phiL, psiS]

private lemma dec_LH (c : ℂ) : Dec (fun w ↦ LH c (ofComplex w)) := by
  have hc := (diff_LH c).continuousOn
  refine ⟨hc, ?_⟩
  obtain ⟨C, hC⟩ := (BO_LH c).bound
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hC
  set R : Set ℂ := Icc (-1) 1 ×ℂ Icc (1 / 2) (max A 1) with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn (fun w : ℂ ↦ LH c (ofComplex w) * ((rexp (π * w.im) : ℝ) : ℂ)) R := by
    refine (hc.mono fun w hw ↦ ?_).mul (by fun_prop)
    have : 1 / 2 ≤ w.im := hw.2.1
    change 0 < w.im
    linarith
  obtain ⟨M, hM⟩ := hRc.exists_bound_of_continuousOn hcont
  refine ⟨max (max C M) 0, le_max_right _ _, fun w hr hi ↦ ?_⟩
  have hw0 : 0 < w.im := by linarith
  by_cases h : A ≤ w.im
  · have h1 := hA (ofComplex w) (by rw [ofComplex_apply_of_im_pos hw0]; exact h)
    have h2 : (ofComplex w).im = w.im := by rw [ofComplex_apply_of_im_pos hw0]; rfl
    rw [mem_ofPred_eq, Real.norm_of_nonneg (Real.exp_pos _).le, h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact (le_max_left _ _).trans (le_max_left _ _)
  · have h1 := hM w ⟨abs_le.mp hr, hi, (not_le.mp h).le.trans (le_max_left _ _)⟩
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have h2 : rexp (π * w.im) * rexp (-π * w.im) = 1 := by
      rw [← Real.exp_add]; simp
    calc ‖LH c (ofComplex w)‖ = ‖LH c (ofComplex w)‖ * rexp (π * w.im) * rexp (-π * w.im) := by
          rw [mul_assoc, h2, mul_one]
      _ ≤ max (max C M) 0 * rexp (-π * w.im) := by
          refine mul_le_mul_of_nonneg_right (h1.trans ?_) (Real.exp_pos _).le
          exact (le_max_right _ _).trans (le_max_left _ _)

private lemma trip (c : ℂ) : Trip (fun w ↦ KH c (ofComplex w)) (fun w ↦ LH c (ofComplex w))
    (fun w ↦ LH (-c) (ofComplex w)) where
  holo := diff_KH c
  decL := dec_LH c
  decL' := dec_LH (-c)
  inv := fun w hw ↦ by rw [ofComplex_neg_inv hw, KH_S, coe_ofC hw]
  diff := fun w hw ↦ KH_diff (nb_add hw) (nb_sub hw)
    (by rw [coe_ofC hw, coe_ofC (by simpa using hw)])
    (by rw [coe_ofC hw, coe_ofC (by simpa using hw)]) c

end Kernels

section AxisInequality

open UpperHalfPlane hiding I
open Complex Filter Asymptotics ModularForm EisensteinSeries Derivative Set
open scoped Manifold MatrixGroups Topology Real

private noncomputable def dd (t : ℝ) : ℝ := ((vv t + ww t) * vv t * ww t) ^ 2 / 256

private noncomputable def hh (t : ℝ) : ℝ :=
  ww t ^ 3 * (2 * ww t ^ 2 + 5 * vv t * ww t + 5 * vv t ^ 2)

private noncomputable def yy (t : ℝ) : ℝ := t * xx t - 2 / π * e4 t

private lemma dd_eq {t : ℝ} (ht : 0 < t) : discriminant (ax t) = dd t := by
  rw [disc_eq, jacobi_identity, vv_eq ht, ww_eq ht, dd]; push_cast; rfl

private lemma vv_inv {t : ℝ} (ht : 0 < t) : vv t⁻¹ = t ^ 2 * ww t := by
  have h := thV_S (ax t)
  rw [← ax_inv ht, vv_eq (inv_pos.mpr ht), ww_eq ht, coe_ax ht, mul_pow, I_sq] at h
  have h1 : ((vv t⁻¹ : ℝ) : ℂ) = ((t ^ 2 * ww t : ℝ) : ℂ) := by rw [h]; push_cast; ring
  exact_mod_cast h1

private lemma ww_inv {t : ℝ} (ht : 0 < t) : ww t⁻¹ = t ^ 2 * vv t := by
  have h := thW_S (ax t)
  rw [← ax_inv ht, ww_eq (inv_pos.mpr ht), vv_eq ht, coe_ax ht, mul_pow, I_sq] at h
  have h1 : ((ww t⁻¹ : ℝ) : ℂ) = ((t ^ 2 * vv t : ℝ) : ℂ) := by rw [h]; push_cast; ring
  exact_mod_cast h1

private lemma xx_inv {t : ℝ} (ht : 0 < t) : xx t⁻¹ = -(t ^ 5 * yy t) := by
  have h := DE4_S (ax t)
  rw [← ax_inv ht, xx_eq (inv_pos.mpr ht), xx_eq ht, e4_eq ht, coe_ax ht] at h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : ((xx t⁻¹ : ℝ) : ℂ) = ((-(t ^ 5 * yy t) : ℝ) : ℂ) := by
    have e6' : (t * I : ℂ) ^ 6 = -t ^ 6 := by
      rw [mul_pow, show I ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]; ring
    have e5 : 2 / (π * I) * (t * I : ℂ) ^ 5 = 2 / π * t ^ 5 := by
      have hI := I_ne_zero
      rw [mul_pow, show I ^ 5 = (I ^ 2) ^ 2 * I by ring, I_sq]
      field_simp
    rw [h, e6', e5, yy]
    push_cast
    ring
  exact_mod_cast h1

private lemma gg_inv {t : ℝ} (ht : 0 < t) : gg t⁻¹ = t ^ 10 * hh t := by
  rw [gg, hh, vv_inv ht, ww_inv ht]; ring

private lemma ratio_inv {t : ℝ} (ht : 0 < t) :
    xx t⁻¹ ^ 2 / gg t⁻¹ = yy t ^ 2 / hh t := by
  rw [xx_inv ht, gg_inv ht, show (-(t ^ 5 * yy t)) ^ 2 = t ^ 10 * yy t ^ 2 by ring,
    mul_div_mul_left _ _ (by positivity)]

private lemma tendsto_re_ax {F : ℍ → ℂ} {c : ℝ} {h : ℝ → ℝ} (hF : Tendsto F atImInfty (𝓝 c))
    (hh : ∀ t, 0 < t → F (ax t) = h t) : Tendsto h atTop (𝓝 c) := by
  have h1 := (Complex.continuous_re.tendsto _).comp (hF.comp tendsto_ax)
  rw [ofReal_re] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, hh t ht, ofReal_re]

private lemma tendsto_xx : Tendsto (fun t ↦ t * xx t) atTop (𝓝 0) := by
  have h1 : BO atImInfty (fun τ ↦ normalizedDerivOfComplex E₄ τ) (-(2 * π)) := BO_DE4
  have h2 := (h1.comp_tendsto tendsto_ax)
  have h3 : (fun t ↦ xx t) =O[atTop] fun t : ℝ ↦ rexp (-(2 * π) * t) := by
    refine (h2.norm_left).congr' ?_ ?_ |>.of_norm_left
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Function.comp_apply, xx_eq ht, norm_real]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Function.comp_apply, im_ax ht]
  have h4 : Tendsto (fun t : ℝ ↦ t * rexp (-(2 * π) * t)) atTop (𝓝 0) := by
    have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine squeeze_zero' ?_ ?_ this
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [pow_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ht.le
      nlinarith [Real.two_le_pi]
  exact ((isBigO_refl (fun t : ℝ ↦ t) atTop).mul h3).trans_tendsto h4

private lemma tendsto_ratio : Tendsto (fun t ↦ yy t ^ 2 / hh t) atTop (𝓝 (2 / π ^ 2)) := by
  have hv : Tendsto vv atTop (𝓝 0) :=
    tendsto_re_ax (c := 0) (by simpa using tendsto_thV) fun t ht ↦ vv_eq ht
  have hw : Tendsto ww atTop (𝓝 1) :=
    tendsto_re_ax (c := 1) (by simpa using tendsto_thW) fun t ht ↦ ww_eq ht
  have he : Tendsto e4 atTop (𝓝 1) :=
    tendsto_re_ax (c := 1) (by simpa using tendsto_E4) fun t ht ↦ e4_eq ht
  have h1 := (tendsto_xx.sub (he.const_mul (2 / π))).pow 2
  have h2 := (hw.pow 3).mul ((((hw.pow 2).const_mul 2).add ((hv.const_mul 5).mul hw)).add
    ((hv.pow 2).const_mul 5))
  have h3 := h1.div h2 (by norm_num)
  have e : (0 - 2 / π * 1) ^ 2 / (1 ^ 3 * (2 * 1 ^ 2 + 5 * 0 * 1 + 5 * 0 ^ 2)) = 2 / π ^ 2 := by
    have := Real.pi_ne_zero
    field_simp
    ring
  rw [e] at h3
  exact h3

private lemma hh_pos {t : ℝ} (ht : 0 < t) : 0 < hh t := by
  have := vv_pos ht; have := ww_pos ht
  rw [hh]; positivity

private lemma dd_pos {t : ℝ} (ht : 0 < t) : 0 < dd t := by
  have := vv_pos ht; have := ww_pos ht
  rw [dd]; positivity

/-- The modular inequality on the imaginary axis. -/
private lemma yy_sq_le {t : ℝ} (ht : 0 < t) : yy t ^ 2 ≤ 2 / π ^ 2 * hh t := by
  rw [← div_le_iff₀ (hh_pos ht)]
  refine ge_of_tendsto tendsto_ratio ?_
  filter_upwards [eventually_ge_atTop t] with r hr
  have hr0 : 0 < r := ht.trans_le hr
  rw [← ratio_inv ht, ← ratio_inv hr0]
  exact ratio_antitone (inv_pos.mpr hr0) (inv_pos.mpr ht) (inv_anti₀ ht hr)

private noncomputable def kk (c t : ℝ) : ℝ := -9 * yy t ^ 2 / dd t + c * (hh t / (2 * dd t))

private lemma KH_ax (c : ℝ) {t : ℝ} (ht : 0 < t) :
    KH c (ofComplex (((0 : ℝ) : ℂ) + t * I)) = I * kk c t := by
  have h0 : ofComplex (((0 : ℝ) : ℂ) + t * I) = ax t := by rw [ofReal_zero, zero_add]; rfl
  have h1 : (t * I : ℂ) * xx t + 2 / (π * I) * e4 t = I * yy t := by
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI := I_ne_zero
    have : (2 / (π * I) : ℂ) = -(2 / π) * I := by
      field_simp
      rw [I_sq]
      ring
    rw [this, yy]
    push_cast
    ring
  rw [h0, KH, phiK, psiN, coe_ax ht, xx_eq ht, e4_eq ht, h1, dd_eq ht, vv_eq ht, ww_eq ht, kk, hh,
    mul_pow, I_sq]
  push_cast
  ring

private lemma kk_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ 1 * kk (36 / π ^ 2) t := by
  have h1 := yy_sq_le ht
  have h2 := dd_pos ht
  have h3 : kk (36 / π ^ 2) t = 9 * (2 / π ^ 2 * hh t - yy t ^ 2) / dd t := by
    rw [kk]
    have := Real.pi_ne_zero
    field_simp
    ring
  rw [one_mul, h3]
  exact div_nonneg (by linarith) h2.le

private lemma kk_nonpos {t : ℝ} (ht : 0 < t) : 0 ≤ -1 * kk (-(36 / π ^ 2)) t := by
  have h2 := dd_pos ht
  have h3 := hh_pos ht
  have h4 : -1 * kk (-(36 / π ^ 2)) t =
      9 * yy t ^ 2 / dd t + 36 / π ^ 2 * (hh t / (2 * dd t)) := by
    rw [kk]; ring
  rw [h4]
  positivity

end AxisInequality

section Final

open Complex MeasureTheory Set Filter
open scoped Topology Real SchwartzMap ComplexConjugate RealInnerProductSpace

private lemma ctr_minus_nonpos {s : ℝ} (hs : 2 < s) :
    (ctr (fun w ↦ LH (-(36 / π ^ 2)) (UpperHalfPlane.ofComplex w))
      (fun w ↦ LH (36 / π ^ 2) (UpperHalfPlane.ofComplex w)) s).re ≤ 0 := by
  have hT := trip (-(36 / π ^ 2))
  rw [neg_neg] at hT
  have hδ : 0 < π * (s - 2) / 2 := by
    have := Real.pi_pos
    have : 0 < s - 2 := by linarith
    positivity
  have h := ctr_sign hT (s := s) (by linarith)
    (KH_exp_small (BO_KH hδ _) (by nlinarith [Real.pi_pos])) (k := kk (-(36 / π ^ 2))) (-1)
    (fun t ht ↦ by rw [← KH_ax _ ht]; push_cast; rfl) (fun t ht ↦ kk_nonpos ht)
  linarith

private lemma ctr_plus_nonneg {s : ℝ} (hs : 0 < s) :
    0 ≤ (ctr (fun w ↦ LH (36 / π ^ 2) (UpperHalfPlane.ofComplex w))
      (fun w ↦ LH (-(36 / π ^ 2)) (UpperHalfPlane.ofComplex w)) s).re := by
  have hT := trip (36 / π ^ 2)
  have hδ : 0 < π * s / 2 := by have := Real.pi_pos; positivity
  have h := ctr_sign hT (s := s) hs.le
    (KH_exp_small (BO_KH' hδ) (by nlinarith [mul_pos Real.pi_pos hs])) (k := kk (36 / π ^ 2)) 1
    (fun t ht ↦ by rw [← KH_ax _ ht]; push_cast; rfl) (fun t ht ↦ kk_nonneg ht)
  linarith

private lemma ctr_minus_zero : ctr (fun w ↦ LH (-(36 / π ^ 2)) (UpperHalfPlane.ofComplex w))
    (fun w ↦ LH (36 / π ^ 2) (UpperHalfPlane.ofComplex w)) 0 = 8640 / π := by
  have hT := trip (-(36 / π ^ 2))
  rw [neg_neg] at hT
  exact ctr_zero hT (KH_sub_small _)

private lemma ctr_plus_zero : ctr (fun w ↦ LH (36 / π ^ 2) (UpperHalfPlane.ofComplex w))
    (fun w ↦ LH (-(36 / π ^ 2)) (UpperHalfPlane.ofComplex w)) 0 = 8640 / π :=
  ctr_zero (trip (36 / π ^ 2)) (KH_sub_small _)

/-- The Fourier transform of the real part of a function with radial Fourier transform. -/
private lemma fourier_re {f : EuclideanSpace ℝ (Fin 8) → ℂ} (hf : Integrable f) {c : ℝ → ℂ}
    (hc : ∀ ξ, 𝓕 f ξ = c (‖ξ‖ ^ 2)) (r : ℝ) (ξ : EuclideanSpace ℝ (Fin 8)) :
    𝓕 (fun x ↦ ((r * (f x).re : ℝ) : ℂ)) ξ = ((r * (c (‖ξ‖ ^ 2)).re : ℝ) : ℂ) := by
  have i1 : ∀ η, Integrable fun v ↦ Real.fourierChar (-⟪v, η⟫) • f v := fun η ↦
    (Real.fourierIntegral_convergent_iff η).2 hf
  have h1 : ∀ v, Real.fourierChar (-⟪v, ξ⟫) • ((r * (f v).re : ℝ) : ℂ) =
      (r / 2 : ℂ) * (Real.fourierChar (-⟪v, ξ⟫) • f v +
        conj (Real.fourierChar (-⟪v, -ξ⟫) • f v)) := by
    intro v
    have h2 : conj ((Real.fourierChar (-⟪v, -ξ⟫) : Circle) : ℂ) =
        (Real.fourierChar (-⟪v, ξ⟫) : ℂ) := by
      rw [inner_neg_right, neg_neg, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
    rw [Circle.smul_def, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_mul, h2, ← mul_add, Complex.add_conj]
    push_cast
    ring
  have i2 : Integrable fun v ↦ conj (Real.fourierChar (-⟪v, -ξ⟫) • f v) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (i1 (-ξ))
  have hη := hc (-ξ)
  have hξ := hc ξ
  rw [Real.fourier_eq] at hη hξ ⊢
  simp only [h1]
  rw [integral_const_mul, integral_add (i1 ξ) i2, integral_conj, hξ, hη, norm_neg,
    Complex.add_conj]
  push_cast
  ring

/--
Resolved true: Viazovska constructed (Theorem 3) a radial Schwartz function `g` on `ℝ⁸` with `g(x) ≤
0` for `|x| ≥ √2`, `ĝ ≥ 0` and `g(0) = ĝ(0) = 1`, proving that `E₈` gives the densest sphere packing
in dimension 8. Source: A. Kumar (with H. Cohn), in Gitter und Anwendungen, Oberwolfach Reports 2
(2005), no. 1, p. 36, DOI 10.4171/OWR/2005/01; resolution: M. S. Viazovska, The sphere packing
problem in dimension 8, Ann. of Math. (2) 185 (2017), arXiv:1603.04246, Theorem 3: there is a radial
Schwartz function g : ℝ⁸ → ℝ with g(x) ≤ 0 for |x| ≥ √2, ĝ(x) ≥ 0 for all x and g(0) = ĝ(0) = 1,
https://arxiv.org/abs/1603.04246.
-/
public theorem cohnElkiesFunctionDimEight_holds : cohnElkiesFunctionDimEight
    := by
  have hT := trip (-(36 / π ^ 2))
  rw [neg_neg] at hT
  obtain ⟨f, hf, hF⟩ := ctr_schwartz hT.decL hT.decL'
    (fun w hw ↦ by simpa using (nb_add hw).LH_eq (-(36 / π ^ 2)))
    (fun w hw ↦ by simpa using (nb_sub hw).LH_eq (-(36 / π ^ 2)))
  have hπ := Real.pi_pos
  have h0 : (π / 8640) * (8640 / π : ℂ).re = 1 := by
    rw [show (8640 / π : ℂ) = ((8640 / π : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    field_simp
  set g : 𝓢(EuclideanSpace ℝ (Fin 8), ℝ) :=
    (π / 8640) • SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM f with hg
  have hgx : ∀ x, g x = π / 8640 * (f x).re := fun x ↦ by
    rw [hg, smul_apply, SchwartzMap.postcompCLM_apply, smul_eq_mul]; rfl
  have hG := fourier_re (f.integrable (μ := volume)) hF (π / 8640)
  simp only [← hgx] at hG
  refine ⟨g, fun x y hxy ↦ by rw [hgx, hgx, hf, hf, hxy], ?_, ?_, fun x hx ↦ ?_, fun ξ ↦ ?_⟩
  · rw [hgx, hf, norm_zero, zero_pow two_ne_zero, ctr_minus_zero, h0]
  · rw [hG, norm_zero, zero_pow two_ne_zero, ctr_plus_zero, h0, ofReal_one]
  · have key : ∀ y : EuclideanSpace ℝ (Fin 8), √2 < ‖y‖ → g y ≤ 0 := fun y hy ↦ by
      rw [hgx, hf]
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (ctr_minus_nonpos ?_)
      exact (Real.sqrt_lt' ((Real.sqrt_nonneg 2).trans_lt hy)).mp hy
    have hx0 : 0 < ‖x‖ := (Real.sqrt_pos.mpr two_pos).trans_le hx
    have h1 : Tendsto (fun a : ℝ ↦ g (a • x)) (𝓝[>] 1) (𝓝 (g x)) := by
      have h2 : Continuous fun a : ℝ ↦ g (a • x) := g.continuous.comp (by fun_prop)
      simpa using (h2.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha : 1 < a := ha
    refine key _ ?_
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith
  · rw [hG, ofReal_im, ofReal_re]
    refine ⟨rfl, mul_nonneg (by positivity) ?_⟩
    rcases (sq_nonneg ‖ξ‖).eq_or_lt with h | h
    · rw [← h, ctr_plus_zero, show (8640 / π : ℂ) = ((8640 / π : ℝ) : ℂ) by push_cast; rfl,
        ofReal_re]
      positivity
    · exact ctr_plus_nonneg h

end Final

end MathlibExt.Analysis.CohnElkiesMagicFunctionsOWR782Problem004Wanted
