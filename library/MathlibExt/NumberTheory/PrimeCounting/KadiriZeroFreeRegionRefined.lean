/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import MathlibExt.NumberTheory.PrimeCounting.KadiriCost

/-!
# Kadiri's refined zero-free region

`MetaMathlibExt.kadiri_zero_free_region_refined`: `ζ(s) ≠ 0` for `|Im s| ≥ 2` and
`Re s ≥ 1 - 1 / (5.69693 log |Im s|)`.
-/

@[expose] public section

namespace MetaMathlibExt

namespace KadiriZeroFreeRegionRefined

open Complex

/-- For `t ≥ 2`, the boundary `1 - 1 / (5.69693 log t)` lies strictly to the right of `1 / 2`. -/
private theorem half_lt_boundary {t : ℝ} (ht : 2 ≤ t) :
    1 / 2 < 1 - 1 / (5.69693 * Real.log t) := by
  have h2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  have hl : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hpos : (2 : ℝ) < 5.69693 * Real.log t := by nlinarith
  have : 1 / (5.69693 * Real.log t) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- If every zero `ρ` of `ζ` with `Im ρ ≥ 2` has `Re ρ < 1 - 1 / (5.69693 log (Im ρ))`, then `ζ`
has no zero `s` with `|Im s| ≥ 2` and `Re s ≥ 1 - 1 / (5.69693 log |Im s|)`. -/
private theorem of_forall_zero
    (h : ∀ ρ : ℂ, riemannZeta ρ = 0 → 2 ≤ ρ.im → ρ.re < 1 - 1 / (5.69693 * Real.log ρ.im))
    (s : ℂ) (ht : 2 ≤ |s.im|) (hσ : 1 - 1 / (5.69693 * Real.log |s.im|) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  intro hs
  rcases le_or_gt 0 s.im with h0 | h0
  · rw [abs_of_nonneg h0] at ht hσ
    exact (h s hs ht).not_ge hσ
  · rw [abs_of_neg h0] at ht hσ
    have hc : riemannZeta ((starRingEnd ℂ) s) = 0 := by rw [riemannZeta_conj, hs, map_zero]
    have := h _ hc (by simpa using ht)
    simp only [Complex.conj_re, Complex.conj_im] at this
    exact this.not_ge hσ

/-- The real part of the `m`-th term of the Dirichlet series of the von Mangoldt function at
`σ + i x`, for `m ≠ 0`, is `Λ(m) e^{-σ log m} cos (x log m)`. -/
private theorem re_term_vonMangoldt {m : ℕ} (hm : m ≠ 0) (σ x : ℝ) :
    (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ + x * I) m).re =
      ArithmeticFunction.vonMangoldt m * Real.exp (-(σ * Real.log m)) *
        Real.cos (x * Real.log m) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [LSeries.term_of_ne_zero hm, div_eq_mul_inv, ← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero hm0, ← Complex.natCast_log, Complex.re_ofReal_mul,
    Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.neg_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  rw [show Real.log m * -(σ + (x * 0 - 0 * 1)) - 0 * -(0 + (x * 1 + 0 * 0)) = -(σ * Real.log m)
    by ring, show Real.log m * -(0 + (x * 1 + 0 * 0)) + 0 * -(σ + (x * 0 - 0 * 1)) =
    -(x * Real.log m) by ring, Real.cos_neg]
  ring

private noncomputable def D (s : ℂ) : ℝ := (-(deriv riemannZeta s / riemannZeta s)).re

private noncomputable def E (σ t : ℝ) : ℝ :=
  D (σ + t * I) - 0.446 * D ((1.62 : ℝ) + t * I)

private theorem signed_sum_nonneg {ι : Type} (S : Finset ι) (a : ι → ℝ) (w : ι → ℂ)
    (hw : ∀ i ∈ S, 1 < (w i).re)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 ≤ ∑ i ∈ S, a i *
      Real.exp (-((w i).re * x)) * Real.cos ((w i).im * x)) :
    0 ≤ ∑ i ∈ S, a i * D (w i) := by
  let f : ℕ → ℂ := fun m => (ArithmeticFunction.vonMangoldt m : ℂ)
  let F (i : ι) (m : ℕ) := a i * (LSeries.term f (w i) m).re
  have hF (i : ι) (hi : i ∈ S) : HasSum (F i) (a i * D (w i)) := by
    rw [D, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (hw i hi)]
    exact (Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt (hw i hi)).hasSum
      ).mul_left _
  rw [Finset.sum_congr rfl (fun i hi => (hF i hi).tsum_eq.symm),
    ← Summable.tsum_finsetSum (fun i hi => (hF i hi).summable)]
  refine tsum_nonneg fun m => ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp [F]
  · have hl : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
    have h := mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := m)) (hp _ hl)
    rw [Finset.mul_sum] at h
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    have hterm := re_term_vonMangoldt hm (w i).re (w i).im
    rw [re_add_im] at hterm
    dsimp [F, f]
    rw [hterm]
    ring

private theorem E_nonneg {σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 1.2) (t : ℝ) (n : ℕ)
    (a : ℕ → ℝ) (ha : ∀ θ : ℝ, 0 ≤ ∑ k ∈ Finset.range (n + 1), a k * Real.cos (k * θ)) :
    0 ≤ ∑ k ∈ Finset.range (n + 1), a k * E σ (k * t) := by
  let S := Finset.range (n + 1) ×ˢ (Finset.univ : Finset Bool)
  let c := fun j : ℕ × Bool => if j.2 then a j.1 else -0.446 * a j.1
  let w := fun j : ℕ × Bool => ((if j.2 then σ else 1.62 : ℝ) : ℂ) + (j.1 * t : ℝ) * I
  have hw : ∀ i ∈ S, 1 < (w i).re := by
    rintro ⟨i, b⟩ _
    cases b <;> norm_num [w, hσ]
  have hp (x : ℝ) (hx : 0 ≤ x) : 0 ≤ ∑ j ∈ S, c j * Real.exp (-((w j).re * x)) *
      Real.cos ((w j).im * x) := by
    have he : Real.exp (-(1.62 * x)) ≤ Real.exp (-(σ * x)) := by
      rw [Real.exp_le_exp]; nlinarith
    have hc : 0 ≤ Real.exp (-(σ * x)) - 0.446 * Real.exp (-(1.62 * x)) := by
      linarith [Real.exp_pos (-(1.62 * x))]
    have h := mul_nonneg hc (ha (t * x))
    rw [Finset.mul_sum] at h
    rw [Finset.sum_product]
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    simp [c, w, mul_assoc]
    ring
  have h := signed_sum_nonneg S c w hw hp
  rw [Finset.sum_product] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Fintype.sum_bool, c, w, ite_true, Bool.false_eq_true, ite_false, E]
  ring

open HurwitzZeta MeasureTheory Set

private theorem theta_nonneg {x : ℝ} (hx : 0 < x) :
    ∃ y : ℝ, 0 ≤ y ∧ (hurwitzEvenFEPair 0).f_modif x = y := by
  have hK (t : ℝ) (ht : 0 < t) : 0 ≤ cosKernel 0 t - 1 := by
    have hh := hasSum_nat_cosKernel₀ 0 ht
    simpa using hh.nonneg (by
      intro n
      simp only [mul_zero, zero_mul, Real.cos_zero, mul_one]
      positivity)
  rw [WeakFEPair.f_modif, Pi.add_apply]
  rcases lt_trichotomy x 1 with hx' | rfl | hx'
  · rw [indicator_of_notMem (notMem_Ioi.mpr hx'.le), zero_add,
      indicator_of_mem (mem_Ioo.mpr ⟨hx, hx'⟩)]
    refine ⟨x ^ (-(1 / 2 : ℝ)) * (cosKernel 0 (1 / x) - 1),
      mul_nonneg (Real.rpow_pos_of_pos hx _).le (hK _ (by positivity)), ?_⟩
    simp [hurwitzEvenFEPair, evenKernel_functional_equation, Real.rpow_neg hx.le,
      mul_sub, one_div]
  · exact ⟨0, le_rfl, by simp⟩
  · rw [indicator_of_mem (mem_Ioi.mpr hx'), indicator_of_notMem (notMem_Ioo_of_ge hx'.le),
      add_zero]
    exact ⟨_, hK x hx, by simp [hurwitzEvenFEPair, evenKernel_eq_cosKernel_of_zero]⟩

private theorem pair_powers_le {x a b : ℝ} (hx : 0 < x) (ha : a ≤ 0) (hb : b ≤ 0) :
    x ^ a + x ^ b ≤ 1 + x ^ (a + b) := by
  rw [Real.rpow_add hx]
  rcases le_total 1 x with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos h ha))
      (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos h hb))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h ha))
      (sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h hb))]

private theorem norm_completedRiemannZeta₀_le {s : ℂ} (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 1) :
    ‖completedRiemannZeta₀ s‖ ≤ (completedRiemannZeta₀ 2).re := by
  let F (z : ℂ) (x : ℝ) := (x : ℂ) ^ (z / 2 - 1) • (hurwitzEvenFEPair 0).f_modif x
  have hF (z : ℂ) : IntegrableOn (F z) (Ioi 0) :=
    ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin (z / 2)).1
  have hI (z : ℂ) : (∫ x in Ioi (0 : ℝ), F z x) = 2 * completedRiemannZeta₀ z := by
    change _ = 2 * ((hurwitzEvenFEPair 0).Λ₀ (z / 2) / 2)
    rw [mul_div_cancel₀ _ two_ne_zero]
    rfl
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ‖F s x‖ + ‖F (1 - s) x‖ ≤
      (F 2 x).re + (F (-1) x).re := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := theta_nonneg hx
    have hpow := pair_powers_le (a := s.re / 2 - 1) (b := (1 - s.re) / 2 - 1)
      hx (by linarith) (by linarith)
    rw [show s.re / 2 - 1 + ((1 - s.re) / 2 - 1) = -1 / 2 - 1 by ring] at hpow
    simp only [F, smul_eq_mul, hxy, norm_mul, norm_cpow_eq_rpow_re_of_pos hx,
      Complex.norm_of_nonneg hy, sub_re, one_re, div_ofNat_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero]
    rw [show (2 : ℂ) / 2 - 1 = 0 by norm_num, cpow_zero, one_re,
      show (-1 : ℂ) / 2 - 1 = ((-1 / 2 - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow (le_of_lt hx), ofReal_re]
    simpa only [add_mul] using mul_le_mul_of_nonneg_right hpow hy
  have hR (z : ℂ) : (∫ x in Ioi (0 : ℝ), (F z x).re) = (2 * completedRiemannZeta₀ z).re := by
    rw [← hI]
    exact integral_re (hF z)
  have he := setIntegral_mono_on ((hF s).norm.add (hF (1 - s)).norm)
    ((hF 2).re.add (hF (-1)).re) measurableSet_Ioi hpt
  simp only [Pi.add_apply] at he
  rw [integral_add (hF s).norm (hF (1 - s)).norm,
    integral_add (hF 2).re (hF (-1)).re] at he
  change _ ≤ (∫ x in Ioi (0 : ℝ), (F 2 x).re) + (∫ x in Ioi (0 : ℝ), (F (-1) x).re) at he
  rw [hR, hR, show (-1 : ℂ) = 1 - 2 by norm_num,
    completedRiemannZeta₀_one_sub] at he
  have hnorm (z : ℂ) : 2 * ‖completedRiemannZeta₀ z‖ ≤ ∫ x in Ioi (0 : ℝ), ‖F z x‖ := by
    simpa only [hI, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] using
      norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0)) (F z)
  have hsum := (add_le_add (hnorm s) (hnorm (1 - s))).trans he
  rw [completedRiemannZeta₀_one_sub] at hsum
  simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at hsum
  linarith

private theorem completedRiemannZeta₀_two :
    completedRiemannZeta₀ 2 = (Real.pi : ℂ) / 6 - 1 / 2 := by
  have hz := riemannZeta_eq_completedRiemannZeta₀ (s := 2) two_ne_zero
  rw [riemannZeta_two, show (-2 : ℂ) / 2 = -1 by norm_num, cpow_neg_one,
    div_self two_ne_zero, Gamma_one, mul_one, div_inv_eq_mul] at hz
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (1 : ℂ) - 2 = -1 by norm_num, div_neg, div_one] at hz
  apply mul_right_cancel₀ hp
  linear_combination -hz

private theorem riemannZeta_ne_zero_of_small_im {s : ℂ} (hs : 0 < s.re)
    (ht : |s.im| ≤ 6.4) : riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with hs' | hs'
  · exact riemannZeta_ne_zero_of_one_le_re hs'
  intro h
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  have h1 : s ≠ 1 := by rintro rfl; simp at hs'
  rw [riemannZeta_def_of_ne_zero h0, div_eq_zero_iff] at h
  have hZ := h.resolve_right (Gammaℝ_ne_zero_of_re_pos hs)
  rw [completedRiemannZeta_eq] at hZ
  have heq : completedRiemannZeta₀ s * s * (1 - s) = 1 := by
    have h1s := sub_ne_zero.mpr h1.symm
    rw [show completedRiemannZeta₀ s = 1 / s + 1 / (1 - s) by linear_combination hZ]
    field_simp
    ring
  have hL := norm_completedRiemannZeta₀_le hs.le hs'.le
  rw [completedRiemannZeta₀_two] at hL
  simp only [sub_re, div_ofNat_re, ofReal_re, one_re] at hL
  have ht2 : s.im ^ 2 ≤ 6.4 ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hprod : ‖s‖ * ‖1 - s‖ ≤ 42 := by
    have hsq : ‖s‖ ^ 2 + ‖1 - s‖ ^ 2 ≤ 84 := by
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im]
      nlinarith
    nlinarith [sq_nonneg (‖s‖ - ‖1 - s‖)]
  have hnorm := congrArg norm heq
  rw [norm_mul, norm_mul, norm_one, mul_assoc] at hnorm
  nlinarith [Real.pi_lt_d4, mul_le_mul_of_nonneg_left hprod (norm_nonneg (completedRiemannZeta₀ s))]

private theorem P_nonneg (θ : ℝ) : 0 ≤ ∑ k ∈ Finset.range 5, P k * Real.cos (k * θ) := by
  norm_num [Finset.sum_range_succ, P]
  rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul (2 * θ), Real.cos_three_mul,
    Real.cos_two_mul]
  exact (sq_nonneg ((0.9 + Real.cos θ) * (0.18 + Real.cos θ))).trans_eq (by ring)

private theorem E_weighted {σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 1.2) (t : ℝ) :
    0 ≤ 1.146444 * E σ 0 + 1.96992 * E σ t + 1.2452 * E σ (2 * t) +
      0.54 * E σ (3 * t) + 0.125 * E σ (4 * t) := by
  have h := E_nonneg hσ hσ' t 4 P P_nonneg
  norm_num [Finset.sum_range_succ, P] at h ⊢
  exact h

private theorem log_gamma_bound {z : ℂ} {T c d : ℝ} (hz : 1 < z.re) (hT : 0 < T)
    (hc : ‖z‖ ≤ c * (Real.pi * T)) (hd : 1 ≤ d * (z.re + |z.im| - 1 / 2)) :
    (deriv Gamma z / Gamma z).re / 2 - Real.log Real.pi / 2 ≤
      Real.log T / 2 + (c - 1 + d) / 2 := by
  have he := (abs_le.mp (abs_re_digamma_sub_log_norm_le hz)).2
  rw [digamma_def, logDeriv_apply] at he
  have hpos : 0 < ‖z‖ := by linarith [re_le_norm z]
  have hp := mul_pos Real.pi_pos hT
  have h := Real.log_le_sub_one_of_pos (div_pos hpos hp)
  rw [Real.log_div hpos.ne' hp.ne', Real.log_mul Real.pi_ne_zero hT.ne'] at h
  have h' : 1 / (z.re + |z.im| - 1 / 2) ≤ d := by
    rwa [div_le_iff₀ (by linarith [abs_nonneg z.im])]
  linarith [(div_le_iff₀ hp).mpr hc]

open RiemannXi

private theorem D_eq {s : ℂ} (hs : 1 < s.re) :
    D s = Q s - (deriv riemannXi s / riemannXi s).re := by
  rw [D, Q, xi_logDeriv_eq hs, add_re, add_re, sub_re, div_ofNat_re, div_ofNat_re,
    log_ofReal_re, neg_re]
  ring

private theorem E_real {σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 1.2) :
    E σ 0 ≤ 1 / (σ - 1) - 0.2 := by
  have h : D σ ≤ Q σ := by
    rw [D_eq hσ]
    exact sub_le_self _ (xi_nonneg (s := σ) hσ)
  rw [Q, add_sub_assoc, ← ofReal_one, ← ofReal_sub,
    ← ofReal_div, ofReal_re, ofReal_one] at h
  have hg := re_digamma_real_le_log (x := σ / 2 + 1) (by linarith)
  rw [digamma_def, logDeriv_apply, ofReal_add, ofReal_div, ofReal_one, ofReal_ofNat] at hg
  have hl := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < σ / 2 + 1) Real.pi_pos)
  rw [Real.log_div (by linarith) Real.pi_ne_zero] at hl
  have hπ : (σ / 2 + 1) / Real.pi ≤ 0.6 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  have hd : 0 ≤ D ((1.62 : ℝ) : ℂ) := by
    have hn : 1 < (((1.62 : ℝ) : ℂ)).re := by rw [ofReal_re]; norm_num
    rw [D, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hn,
      LSeries, Complex.re_tsum (ArithmeticFunction.LSeriesSummable_vonMangoldt hn)]
    refine tsum_nonneg fun m => ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have he := re_term_vonMangoldt hm 1.62 0
      rw [ofReal_zero, zero_mul, add_zero, zero_mul, Real.cos_zero, mul_one] at he
      rw [he]
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le
  rw [E, ofReal_zero, zero_mul, add_zero, add_zero]
  unfold D at hd h ⊢
  linarith

private theorem Q_upper {s : ℂ} (hs : 1 < s.re) (hs' : s.re ≤ 1.2) (ht : 6.4 ≤ s.im) :
    Q s ≤ Real.log s.im / 2 - 0.69 := by
  have hγ : 1 < (s / 2 + 1).re := by rw [add_re, div_ofNat_re, one_re]; linarith
  have hnorm : ‖s / 2 + 1‖ ≤ 0.56 * s.im := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [Complex.sq_norm, normSq_apply, add_re, add_im, div_ofNat_re, div_ofNat_im,
      one_re, one_im]
    nlinarith
  have hc : 0.56 * s.im ≤ 0.72 * (Real.pi * (s.im / 4)) := by nlinarith [Real.pi_gt_d2]
  have hg := log_gamma_bound (d := 0.25) hγ (by linarith) (hnorm.trans hc) (by
    rw [add_re, add_im, div_ofNat_re, div_ofNat_im, one_re, one_im]
    linarith [le_abs_self (s.im / 2 + 0)])
  rw [Real.log_div (by linarith) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.log_pow, Nat.cast_two] at hg
  have hp : (1 / (s - 1)).re ≤ 0.01 := by
    rw [one_div, inv_re, div_le_iff₀ (normSq_pos.mpr (sub_ne_zero.mpr
      (by rintro rfl; simp at hs))), normSq_apply, sub_re, sub_im, one_re, one_im]
    nlinarith [sq_nonneg (s.re - 1)]
  unfold Q
  linarith [Real.log_two_gt_d9]

private theorem Q_lower {u : ℂ} (hu : u.re = 1.62) (ht : 6.4 ≤ u.im) :
    Real.log u.im / 2 - 1.075 ≤ Q u := by
  have hp : 0 ≤ (1 / (u - 1)).re := by
    rw [one_div, inv_re, sub_re, one_re]
    exact div_nonneg (by linarith) (normSq_nonneg _)
  have hγ : 1 < (u / 2 + 1).re := by rw [add_re, div_ofNat_re, one_re]; linarith
  have he := (abs_le.mp (abs_re_digamma_sub_log_norm_le hγ)).1
  rw [digamma_def, logDeriv_apply] at he
  have hd : 1 / ((u / 2 + 1).re + |(u / 2 + 1).im| - 1 / 2) ≤ 0.25 := by
    rw [add_re, add_im, div_ofNat_re, div_ofNat_im, one_re, one_im, add_zero,
      abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
    linarith
  have hl := Real.log_le_log (by linarith : 0 < u.im / 2)
    (show u.im / 2 ≤ ‖u / 2 + 1‖ by simpa using im_le_norm (u / 2 + 1))
  rw [Real.log_div (by linarith) (by norm_num)] at hl
  have hπ := Real.log_le_sub_one_of_pos (div_pos Real.pi_pos (show (0 : ℝ) < 2 ^ 2 by norm_num))
  rw [Real.log_div Real.pi_ne_zero (by norm_num), Real.log_pow, Nat.cast_two] at hπ
  unfold Q
  linarith [Real.log_two_lt_d9, Real.pi_lt_d2]

private theorem E_ordinate {σ t b : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 1.2) (ht : 6.4 ≤ t)
    (hξ : ∀ s u : ℂ, s.re = σ → s.im = t → u.re = 1.62 → u.im = t →
      b ≤ (deriv riemannXi s / riemannXi s).re - 0.446 * (deriv riemannXi u / riemannXi u).re) :
    E σ t ≤ 0.277 * Real.log t - 0.21 - b := by
  let s : ℂ := σ + t * I
  let u : ℂ := ((1.62 : ℝ) : ℂ) + t * I
  have hs : s.re = σ := by simp [s]
  have hu : u.re = 1.62 := by simp [u]
  have hst : s.im = t := by simp [s]
  have hut : u.im = t := by simp [u]
  have h₁ := Q_upper (s := s) (by linarith) (by linarith) (by linarith)
  have h₂ := Q_lower hu (by linarith)
  rw [hst] at h₁
  rw [hut] at h₂
  change D s - 0.446 * D u ≤ _
  rw [D_eq (s := s) (by linarith), D_eq (s := u) (by linarith)]
  linarith [hξ s u hs hst hu hut]

private theorem E_multiple {σ t k : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 1.2) (ht : 6.4 ≤ t)
    (hk : 1 ≤ k) : E σ (k * t) ≤ 0.277 * (Real.log k + Real.log t) - 0.21 := by
  have ht' : 6.4 ≤ k * t := ht.trans (le_mul_of_one_le_left (by linarith) hk)
  have h := E_ordinate (b := 0) hσ hσ' ht' (by
    intro s u hs hst hu hut
    exact stechkin_nonneg (by linarith) (by linarith) hu (by linarith))
  rwa [sub_zero, Real.log_mul (by linarith) (by linarith)] at h

/-- Every zero of the Riemann zeta function with ordinate at least `6.4` satisfies
`Re ρ < 1 - 1 / (9.71 log (Im ρ))`. -/
private theorem re_lt_coarse_boundary {ρ : ℂ} (hρ : riemannZeta ρ = 0) (ht : 6.4 ≤ ρ.im) :
    ρ.re < 1 - 1 / (9.71 * Real.log ρ.im) := by
  have hL : 1.8 < Real.log ρ.im := by
    have hp : (2 : ℝ) ^ 8 ≤ ρ.im ^ 3 := by
      exact le_trans (by norm_num : (2 : ℝ) ^ 8 ≤ 6.4 ^ 3) (pow_le_pow_left₀ (by norm_num) ht _)
    have h := Real.log_le_log (by norm_num) hp
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have hL0 : 0 < Real.log ρ.im := by linarith
  by_contra! hb
  have hpos : 1 / 2 < ρ.re := by
    have : 1 / (9.71 * Real.log ρ.im) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  let σ := 1 + 0.332 / Real.log ρ.im
  have hσ : 1 < σ := by dsimp [σ]; exact lt_add_of_pos_right _ (by positivity)
  have hσ' : σ ≤ 1.2 := by
    have h : 0.332 / Real.log ρ.im ≤ 0.2 := by rw [div_le_iff₀ hL0]; linarith
    dsimp [σ]; linarith
  have hr : ρ.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hρ
  have hb' : Real.log ρ.im / (0.332 + 1 / 9.71) ≤ 1 / (σ - ρ.re) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    have h := mul_le_mul_of_nonneg_left hb hL0.le
    dsimp [σ]
    rw [mul_sub, mul_add, mul_div_cancel₀ _ hL0.ne']
    rw [mul_sub, show Real.log ρ.im * (1 / (9.71 * Real.log ρ.im)) = 1 / 9.71 by
      field_simp] at h
    linarith
  have h0 := E_real hσ hσ'
  rw [show 1 / (σ - 1) = Real.log ρ.im / 0.332 by dsimp [σ]; field_simp; ring] at h0
  have h1 := E_ordinate (b := 1 / (σ - ρ.re) - 0.17) hσ hσ' ht (by
    intro s u hs hst hu hut
    rw [← hs]
    exact stechkin_at_zero (by linarith) (by linarith) hu (by linarith) hρ hpos hst)
  have h2 := E_multiple hσ hσ' ht (k := 2) (by norm_num)
  have h3 := E_multiple hσ hσ' ht (k := 3) (by norm_num)
  have h4 := E_multiple hσ hσ' ht (k := 4) (by norm_num)
  have hw := E_weighted hσ hσ' ρ.im
  have hl3 := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 4)
  have hl4 : Real.log 4 ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_two]
    linarith [Real.log_two_lt_d9]
  norm_num [div_eq_mul_inv] at hw h0 h1 h2 h3 h4 hb'
  linarith only [hw, h0, h1, h2, h3, h4, hb', hL0, Real.log_two_lt_d9, hl3, hl4]

private theorem zero_to_top {z : ℂ} (hz : riemannXi z = 0) :
    ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ ρ.re = z.re ∧ ρ.im = |z.im| ∧ 6.4 < ρ.im := by
  obtain ⟨h₀, h₁⟩ := riemannXi_mem_strip hz
  have hne : z ≠ 1 := by rintro rfl; simp at h₁
  have hg : 0 < (z / 2 + 1).re := by rw [add_re, div_ofNat_re, one_re]; linarith
  have hp : (Real.pi : ℂ) ^ (-z / 2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [xi_eq_product h₀ hne] at hz
  have hζ := (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) hp) (Gamma_ne_zero_of_re_pos hg))
  have ht : 6.4 < |z.im| := lt_of_not_ge fun h => riemannZeta_ne_zero_of_small_im h₀ h hζ
  rcases le_or_gt 0 z.im with he | he
  · exact ⟨z, hζ, rfl, (abs_of_nonneg he).symm, by rwa [abs_of_nonneg he] at ht⟩
  · rw [abs_of_neg he] at ht ⊢
    exact ⟨(starRingEnd ℂ) z, by rw [riemannZeta_conj, hζ, map_zero], rfl, conj_im z, ht⟩

private noncomputable def gap (β t : ℝ) := (1 - β) * Real.log t

private theorem coarse_gap {ρ : ℂ} (hρ : riemannZeta ρ = 0) (ht : 6.4 < ρ.im) :
    1 / 9.71 < gap ρ.re ρ.im := by
  have h := re_lt_coarse_boundary hρ ht.le
  rw [← div_div] at h
  exact (div_lt_iff₀ (Real.log_pos (by linarith : 1 < ρ.im))).mp (by linarith)

private theorem prime_weight₁ {q r : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hr' : r ≤ 1) (h : r ≤ q ^ 6) :
    0 ≤ 41.002391 * q ^ 6 - 134.019572 * q ^ 9 + 190.681127 * q ^ 12 -
      131.231049 * q ^ 15 + 35.5574 * q ^ 18 - 1.959647 * r + 1.707417 * r ^ 2 -
        1.017335 * r ^ 3 + 0.279268 * r ^ 4 := by
  let v := 1 - q ^ 3
  have hv : 0 ≤ v := sub_nonneg.mpr (pow_le_one₀ hq hq')
  have hw : 0 ≤ 10.33238 - 10.998551 * v + 35.5574 * v ^ 2 := by
    nlinarith [sq_nonneg (v - 0.2)]
  have hs : 0 ≤ 1.707417 - 1.017335 * r := by linarith
  calc
    0 ≤ q ^ 6 * (0.03065 + 4.120865 * v + v ^ 2 * (10.33238 - 10.998551 * v +
        35.5574 * v ^ 2)) + 1.959647 * (q ^ 6 - r) +
        r ^ 2 * (1.707417 - 1.017335 * r) + 0.279268 * r ^ 4 := by
      have := sub_nonneg.mpr h
      positivity
    _ = _ := by dsimp [v]; ring

private theorem prime_weight₂ {q r : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hr' : r ≤ 1) (h : r ≤ q ^ 5) :
    0 ≤ 8.851131 * q ^ 5 - 11.729207 * q ^ 9 + 4.880879 * q ^ 13 -
      1.854639 * r + 1.220812 * r ^ 2 - 0.368977 * r ^ 3 := by
  have hv : 0 ≤ 1 - q ^ 4 := sub_nonneg.mpr (pow_le_one₀ hq hq')
  have hs : 0 ≤ 1.220812 - 0.368977 * r := by linarith
  calc
    0 ≤ q ^ 5 * (0.148164 + 1.967449 * (1 - q ^ 4) + 4.880879 * (1 - q ^ 4) ^ 2) +
        1.854639 * (q ^ 5 - r) + r ^ 2 * (1.220812 - 0.368977 * r) := by
      have := sub_nonneg.mpr h
      positivity
    _ = _ := by ring

private theorem prime_weight {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 0.095) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ ∑ i, weights δ i * Real.exp (-(offsets δ i * x)) := by
  let q := Real.exp (-(δ * x))
  let r := Real.exp (-x)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr' : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hqpow (n : ℕ) : Real.exp (-(n * δ * x)) = q ^ n := by
    dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hrpow (n : ℕ) : Real.exp (-(n * x)) = r ^ n := by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hqr (n : ℕ) (hn : (n : ℝ) ≤ 6) : r ≤ q ^ n := by
    rw [← hqpow, show r = Real.exp (-x) by rfl, Real.exp_le_exp]
    have h : (n : ℝ) * δ ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have h₆ := hqpow 6
  have h₉ := hqpow 9
  have h₁₂ := hqpow 12
  have h₁₅ := hqpow 15
  have h₁₈ := hqpow 18
  have h₅ := hqpow 5
  have h₁₃ := hqpow 13
  have h₄ := hqpow 4
  have h₈ := hqpow 8
  have h₂ := hqpow 2
  have g₂ := hrpow 2
  have g₃ := hrpow 3
  have g₄ := hrpow 4
  norm_num at h₆ h₉ h₁₂ h₁₅ h₁₈ h₅ h₁₃ h₄ h₈ h₂ g₂ g₃ g₄
  unfold offsets weights
  split_ifs <;> norm_num [Fin.sum_univ_succ, h₆, h₉, h₁₂, h₁₅, h₁₈, h₅, h₁₃, h₄, h₈, h₂,
    g₂, g₃, g₄]
  · linarith only [prime_weight₁ hq hq' hr' (hqr 6 (by norm_num)), show r = Real.exp (-x) by rfl]
  · linarith only [prime_weight₂ hq hq' hr' (hqr 5 (by norm_num)), show r = Real.exp (-x) by rfl]
  · have h48 : q ^ 8 ≤ q ^ 4 := pow_le_pow_of_le_one hq hq' (by norm_num)
    linarith [hqr 4 (by norm_num), sq_nonneg r, show r = Real.exp (-x) by rfl]
  · have h : Real.exp (-(31 / 50 * x)) ≤ q ^ 2 := by
      rw [← h₂, Real.exp_le_exp]; nlinarith
    linarith [sq_nonneg q]

private theorem log_height {t : ℝ} (ht : 6.4 < t) : 1.848 < Real.log t := by
  have hp : (2 : ℝ) ^ 8 ≤ t ^ 3 :=
    le_trans (by norm_num : (2 : ℝ) ^ 8 ≤ 6.4 ^ 3) (pow_le_pow_left₀ (by norm_num) ht.le _)
  have h := Real.log_le_log (by norm_num) hp
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

private theorem local_width {δ t u b : ℝ} (ht : 6.4 < t) (hu : 6.4 < |u|)
    (hδ : 0 < δ) (hδ' : δ ≤ 0.095) (hl : 1 / 9.71 < δ * Real.log t)
    (hg : δ * Real.log t - 0.00001 ≤ b * Real.log |u|)
    (k : ℕ) (hk : k ∈ Finset.range 5) (hy : |k * t - u| ≤ 10) : ratio δ * δ ≤ b := by
  have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by rw [Finset.mem_range] at hk; omega)
  have hx : |u| ≤ 5.5625 * t := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hy
    rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog : Real.log |u| ≤ Real.log t + 1.74 := by
    have h₁ := Real.log_le_log (by linarith) hx
    rw [Real.log_mul (by norm_num) (by linarith)] at h₁
    have h₂ := Real.log_le_log (by norm_num : (0 : ℝ) < 5.5625 ^ 2)
      (by norm_num : (5.5625 : ℝ) ^ 2 ≤ 2 ^ 5)
    rw [Real.log_pow, Real.log_pow] at h₂
    norm_num at h₂
    linarith [Real.log_two_lt_d9]
  apply le_of_mul_le_mul_right _ (Real.log_pos (by linarith : 1 < |u|))
  refine le_trans ?_ hg
  have he := mul_le_mul_of_nonneg_left hlog hδ.le
  have ht' := mul_lt_mul_of_pos_left (log_height ht) hδ
  unfold ratio
  split_ifs <;> linarith

private theorem no_test_at_zero {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hb : 1 / 2 < ρ.re)
    (ht : 6.4 < ρ.im) (hl : 1 / 9.71 < gap ρ.re ρ.im) (hu : gap ρ.re ρ.im ≤ 1 / 5.69693)
    (hmin : ∀ z, riemannXi z = 0 → gap ρ.re ρ.im - 0.00001 ≤ gap z.re |z.im|) : False := by
  let δ := 1 - ρ.re
  let t := ρ.im
  have hδ : 0 < δ := sub_pos.mpr (lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hρ)
  change 1 / 9.71 < δ * Real.log t at hl
  change δ * Real.log t ≤ 1 / 5.69693 at hu
  have hδ' : δ ≤ 0.095 := by linarith [mul_lt_mul_of_pos_left (log_height ht) hδ]
  let S := Finset.range 5 ×ˢ (Finset.univ : Finset (Fin 9))
  let a := fun j : ℕ × Fin 9 => P j.1 * weights δ j.2
  let w := fun j : ℕ × Fin 9 => ((1 + offsets δ j.2 : ℝ) : ℂ) + (j.1 * t : ℝ) * I
  have hw (j : ℕ × Fin 9) : (w j).re = 1 + offsets δ j.2 := by simp [w]
  have hw' (j : ℕ × Fin 9) : (w j).im = (j.1 : ℝ) * t := by simp [w]
  have hr : ∀ i ∈ S, 1 < (w i).re := fun j _ => by rw [hw]; linarith [offsets_pos hδ j.2]
  have hp (x : ℝ) (hx : 0 ≤ x) : 0 ≤ ∑ i ∈ S, a i *
      Real.exp (-((w i).re * x)) * Real.cos ((w i).im * x) := by
    have h := mul_nonneg (P_nonneg (t * x))
      (mul_nonneg (Real.exp_pos (-x)).le (prime_weight hδ hδ' x hx))
    rw [Finset.sum_mul] at h
    rw [Finset.sum_product]
    refine h.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw, hw']
    dsimp [a]
    rw [add_mul, one_mul, neg_add, Real.exp_add, mul_assoc (k : ℝ) t x]
    ring
  have hsum := signed_sum_nonneg S a w hr hp
  have hk (z : ℂ) (hz : riemannXi z = 0) (k : ℕ) (h : k ∈ Finset.range 5) :
      0 ≤ ∑ i, weights δ i * K (1 + offsets δ i) z.re (k * t - z.im) := by
    obtain ⟨hs, hs'⟩ := riemannXi_mem_strip hz
    obtain ⟨u, _, _, h₁, h₂⟩ := zero_to_top hz
    have htz : 6.4 < |z.im| := by linarith
    apply paired_weight hδ hδ' _ _ hs hs'
    intro hy
    have hf := hmin (1 - z) (by rwa [riemannXi_one_sub])
    rw [sub_re, one_re, sub_im, one_im, zero_sub, abs_neg, gap, gap, sub_sub_cancel] at hf
    exact ⟨local_width ht htz hδ hδ' hl hf k h hy,
      local_width ht htz hδ hδ' hl (hmin z hz) k h hy⟩
  have hP (k : ℕ) : 0 ≤ P k := by unfold P; split_ifs <;> norm_num
  have hcontrib (z : ℂ) : (∑ i ∈ S, a i * K (w i).re z.re ((w i).im - z.im)) =
      ∑ k ∈ Finset.range 5, P k * ∑ i, weights δ i * K (1 + offsets δ i) z.re (k * t - z.im) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hw, hw']; dsimp [a]; ring
  have he := weighted_pair_at_zero S a w hr (by
    intro z hz
    rw [hcontrib]
    exact Finset.sum_nonneg fun k h => mul_nonneg (hP k) (hk z hz k h)) hρ hb
  have hz : riemannXi ρ = 0 := by
    rw [xi_eq_product (by linarith) (by rintro rfl; norm_num at ht), hρ, mul_zero]
  rw [hcontrib] at he
  have hsingle := Finset.single_le_sum (s := Finset.range 5)
    (fun k h => mul_nonneg (hP k) (hk ρ hz k h)) (by decide : 1 ∈ Finset.range 5)
  rw [Nat.cast_one, one_mul, show t = ρ.im from rfl, sub_self] at hsingle
  have hd : (∑ i ∈ S, a i * D (w i)) = (∑ i ∈ S, a i * Q (w i)) -
      ∑ i ∈ S, a i * (deriv riemannXi (w i) / riemannXi (w i)).re := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [D_eq (hr i hi), mul_sub]
  have hc := weighted_cost hδ hδ' ht hl hu
  rw [show 1 - δ = ρ.re by dsimp [δ]; ring] at hc
  have hcost : (∑ i ∈ S, a i * Q (w i)) < P 1 * ∑ i, weights δ i * K (1 + offsets δ i) ρ.re 0 := by
    rw [Finset.sum_product]
    exact hc
  exact hcost.not_ge ((hsingle.trans he).trans (by linarith))

private theorem re_lt_boundary_of_large_im (ρ : ℂ) (hρ : riemannZeta ρ = 0)
    (hH : 6.4 < ρ.im) : ρ.re < 1 - 1 / (5.69693 * Real.log ρ.im) := by
  by_contra! h
  have hL : 0 < Real.log ρ.im := Real.log_pos (by linarith)
  have hgap : gap ρ.re ρ.im ≤ 1 / 5.69693 := by
    rw [gap, ← le_div_iff₀ hL, div_div]
    linarith
  let S := {d : ℝ | ∃ z : ℂ, riemannZeta z = 0 ∧ 6.4 < z.im ∧
    gap z.re z.im ≤ 1 / 5.69693 ∧ d = gap z.re z.im}
  have hS : S.Nonempty := ⟨_, ρ, hρ, hH, hgap, rfl⟩
  have hB : BddBelow S := by
    refine ⟨1 / 9.71, ?_⟩
    rintro _ ⟨z, hz, ht, _, rfl⟩
    exact (coarse_gap hz ht).le
  obtain ⟨d, ⟨z, hz, ht, hu, rfl⟩, hd⟩ := exists_lt_of_csInf_lt hS
    (by linarith : sInf S < sInf S + 0.00001)
  have hb' : z.re < 1 := lt_of_not_ge fun h' => riemannZeta_ne_zero_of_one_le_re h' hz
  have hb : 1 / 2 < z.re := by
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ z.im)
    unfold gap at hu
    by_contra! h'
    nlinarith [Real.log_two_gt_d9]
  apply no_test_at_zero hz hb ht (coarse_gap hz ht) hu
  intro v hv
  obtain ⟨u, hu', hre, him, hut⟩ := zero_to_top hv
  rw [← hre, ← him]
  rcases le_or_gt (gap u.re u.im) (1 / 5.69693) with he | he
  · have hmem : gap u.re u.im ∈ S := ⟨u, hu', hut, he, rfl⟩
    linarith [csInf_le hB hmem]
  · linarith

end KadiriZeroFreeRegionRefined

open KadiriZeroFreeRegionRefined in
/-- **Kadiri's refined zero-free region for the Riemann zeta function.** Let $\zeta$ be the Riemann
zeta function and $\log$ the natural logarithm. For every complex number $s = \sigma + it$ with
$|t| \ge 2$ and $\sigma \ge 1 - \frac{1}{5.69693 \log |t|}$, we have $\zeta(s) \ne 0$.

Source: Kadiri's refined constant as cited in Dusart 2016 (Pierre Dusart, *Estimates of ψ, θ for
large values of x without the Riemann hypothesis*, Math. Comp. 85 (2016), 875–888); this is the
region required by `dusart2016_tail_theorem`. -/
public theorem kadiri_zero_free_region_refined (s : ℂ)
    (ht : 2 ≤ |s.im|)
    (hσ : 1 - 1 / (5.69693 * Real.log |s.im|) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  refine of_forall_zero (fun ρ hρ h2 => ?_) s ht hσ
  rcases le_or_gt ρ.im 6.4 with hH | hH
  · by_contra! h
    have hpos : 0 < ρ.re := by linarith [half_lt_boundary h2]
    exact riemannZeta_ne_zero_of_small_im hpos (abs_le.mpr ⟨by linarith, hH⟩) hρ
  · exact re_lt_boundary_of_large_im ρ hρ hH

end MetaMathlibExt
