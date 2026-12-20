/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import MathlibExt.Analysis.Ramanujan.Part1Ch5Entry10bEuleriansymmetry
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import MathlibExt.NumberTheory.JacobiSum.CubicCharacter
public import Mathlib.RingTheory.Trace.Defs
public import MathlibExt.NumberTheory.ArcSlSubstSl
public import MathlibExt.NumberTheory.SlHurwitzNumbers
public import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinRealPeriodEqBetaGamma

import MathlibExt.Analysis.WeierstrassAdditionTheorem
import MathlibExt.Analysis.SpecialFunctions.Elliptic.HomothetyClasses
import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassPValues
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The Weierstrass function of the Eisenstein lattice

`MetaMathlibExt.weierstrassP_eisenstein_lattice` gives the symmetries, differential equation,
and values of the Weierstrass function and its derivative at two third-period points. The
differential equation is normalized by a change of variables along the real half-period.

## Reference

Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 2 (`integers-2026-A112-lem-2`).
-/

namespace MetaMathlibExt

open Complex Set Filter
open scoped Topology Pointwise ComplexConjugate

private noncomputable abbrev ρ₃ : ℂ := exp (2 * Real.pi * I / 3)

private lemma ρ₃_eq : ρ₃ = -(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * I := by
  change exp (2 * (Real.pi : ℂ) * I / 3) = _
  rw [show (2 * (Real.pi : ℂ) * I / 3) = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * I by
    push_cast; ring]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num [add_re, mul_re, div_ofNat_re]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_pi_div_three]
    norm_num [add_im, mul_im, div_ofNat_re, div_ofNat_im]

private lemma ρ₃_quadratic : ρ₃ ^ 2 = -1 - ρ₃ := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [ρ₃_eq]
  linear_combination (I ^ 2 / 4) * hs + (3 / 4) * I_sq

private lemma ρ₃_cube : ρ₃ ^ 3 = 1 := by
  linear_combination (ρ₃ - 1) * ρ₃_quadratic

private lemma ρ₃_ne_zero : ρ₃ ≠ 0 := exp_ne_zero _

private lemma ρ₃_ne_one : ρ₃ ≠ 1 := by
  intro h
  have := ρ₃_quadratic
  rw [h] at this
  norm_num at this

private lemma conj_ρ₃ : conj ρ₃ = -1 - ρ₃ := by
  rw [ρ₃_eq]
  simp only [map_add, map_neg, map_div₀, map_one, map_ofNat, conj_ofReal, map_mul, conj_I]
  ring

private lemma eisenstein_rotation (L : PeriodPair) {p : ℝ}
    (h₁ : L.ω₁ = p) (h₂ : L.ω₂ = p * ρ₃) :
    (L.lattice : Set ℂ) = ρ₃ • (L.lattice : Set ℂ) := by
  have hmul (z : ℂ) (hz : z ∈ L.lattice) : ρ₃ * z ∈ L.lattice := by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    refine PeriodPair.mem_lattice.mpr ⟨-n, m - n, ?_⟩
    rw [h₁, h₂, Int.cast_neg, Int.cast_sub]
    linear_combination -(n : ℂ) * (p : ℂ) * ρ₃_quadratic
  ext z
  change z ∈ L.lattice ↔ z ∈ ρ₃ • (L.lattice : Set ℂ)
  rw [Set.mem_smul_set]
  constructor
  · intro hz
    refine ⟨ρ₃ * (ρ₃ * z), hmul _ (hmul _ hz), ?_⟩
    change ρ₃ * (ρ₃ * (ρ₃ * z)) = z
    linear_combination z * ρ₃_cube
  · rintro ⟨w, hw, rfl⟩
    exact hmul w hw

private lemma eisenstein_conj_mem (L : PeriodPair) {p : ℝ}
    (h₁ : L.ω₁ = p) (h₂ : L.ω₂ = p * ρ₃) {z : ℂ} (hz : z ∈ L.lattice) :
    conj z ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
  refine PeriodPair.mem_lattice.mpr ⟨m - n, -n, ?_⟩
  rw [h₁, h₂]
  simp only [map_add, map_mul, map_intCast, conj_ofReal, conj_ρ₃, Int.cast_sub, Int.cast_neg]
  ring

private lemma rotation_values (L : PeriodPair)
    (h : (L.lattice : Set ℂ) = ρ₃ • (L.lattice : Set ℂ)) (z : ℂ) :
    L.weierstrassP (ρ₃ * z) = ρ₃ * L.weierstrassP z ∧
      L.derivWeierstrassP (ρ₃ * z) = L.derivWeierstrassP z := by
  let e := PeriodPair.latticeSmulEquiv ρ₃_ne_zero h
  have he (w : L.lattice) : (e w : ℂ) = ρ₃ * w := rfl
  constructor
  · rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← e.tsum_eq, ← tsum_mul_left]
    congr 1 with w
    rw [he, ← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv,
      ← mul_sub, inv_eq_of_mul_eq_one_right (by linear_combination ρ₃_cube : ρ₃ ^ 2 * ρ₃ = 1)]
  · rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP, ← e.tsum_eq]
    congr 2 with w
    rw [he, ← mul_sub, mul_pow, ρ₃_cube, one_mul]

private lemma conjugate_values (L : PeriodPair)
    (h : ∀ z ∈ L.lattice, conj z ∈ L.lattice) (z : ℂ) :
    L.weierstrassP (conj z) = conj (L.weierstrassP z) ∧
      L.derivWeierstrassP (conj z) = conj (L.derivWeierstrassP z) := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun w => ⟨conj w, h _ w.2⟩
      invFun := fun w => ⟨conj w, h _ w.2⟩
      left_inv := fun w => Subtype.ext (conj_conj _)
      right_inv := fun w => Subtype.ext (conj_conj _) }
  have he (w : L.lattice) : (e w : ℂ) = conj (w : ℂ) := rfl
  constructor
  · rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, conj_tsum, ← e.tsum_eq]
    congr 1 with w
    simp only [he, map_sub, map_div₀, map_pow, map_one]
  · rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP, map_neg, conj_tsum, ← e.tsum_eq]
    congr 2 with w
    simp only [he, map_sub, map_div₀, map_pow, map_ofNat]

private lemma eisenstein_g₂ (L : PeriodPair)
    (h : (L.lattice : Set ℂ) = ρ₃ • (L.lattice : Set ℂ)) : L.g₂ = 0 := by
  have he := PeriodPair.g₂_eq_of_lattice_eq_smul ρ₃_ne_zero h
  have hi : ρ₃⁻¹ ^ 4 * ρ₃ = 1 := by
    rw [inv_pow, show ρ₃ ^ 4 = ρ₃ ^ 3 * ρ₃ by ring, ρ₃_cube, one_mul]
    exact inv_mul_cancel₀ ρ₃_ne_zero
  apply (mul_eq_zero.mp (_ : (ρ₃ - 1) * L.g₂ = 0)).resolve_left (sub_ne_zero.mpr ρ₃_ne_one)
  linear_combination ρ₃ * he + L.g₂ * hi

private lemma not_mem_of_first_coord (L : PeriodPair) {s t : ℝ} (hs : s ∈ Ioo 0 1) :
    (s : ℂ) * L.ω₁ + (t : ℂ) * L.ω₂ ∉ L.lattice := by
  intro h
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.mp h
  have hc := LinearIndependent.pair_iff.mp L.indep ((m : ℝ) - s) ((n : ℝ) - t) (by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_intCast]
    linear_combination e)
  have hm : (m : ℝ) = s := sub_eq_zero.mp hc.1
  have h₀ : (0 : ℤ) < m := by exact_mod_cast (hm ▸ hs.1 : 0 < (m : ℝ))
  have h₁ : m < (1 : ℤ) := by exact_mod_cast (hm ▸ hs.2 : (m : ℝ) < 1)
  omega

private lemma ray_not_mem (L : PeriodPair) {p t : ℝ} (h₁ : L.ω₁ = p)
    (h₂ : L.ω₂ = p * ρ₃) (ht : 0 < t) (htp : t < p) (k : ℝ) :
    (t : ℂ) * (1 + (k : ℂ) * ρ₃) ∉ L.lattice := by
  have hp : 0 < p := ht.trans htp
  have h := not_mem_of_first_coord L (t := t / p * k)
    ⟨div_pos ht hp, (div_lt_one hp).2 htp⟩
  rw [h₁, h₂] at h
  convert h using 1
  push_cast
  have hp' : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  field_simp

private lemma scaled_derivative_limit (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ 3 * L.derivWeierstrassP ((t : ℂ) * c))
      (𝓝[>] 0) (𝓝 (-2 / c ^ 3)) := by
  let l : L.lattice := 0
  have hz : Tendsto (fun t : ℝ => (t : ℂ) * c) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => (t : ℂ) * c) := by fun_prop
    simpa only [ofReal_zero, zero_mul] using
      (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hr := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt.tendsto.comp hz
  have ht : Tendsto (fun t : ℝ => (t : ℂ) ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => (t : ℂ) ^ 3) := by fun_prop
    simpa only [ofReal_zero, zero_pow (by decide : 3 ≠ 0)] using
      (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have H := (ht.mul hr).add_const (-2 / c ^ 3)
  simp only [zero_mul, zero_add] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mem_Ioi.mp ht').ne'
  change _ = (t : ℂ) ^ 3 * L.derivWeierstrassP ((t : ℂ) * c)
  rw [← L.derivWeierstrassPExcept_sub l]
  simp only [l, ZeroMemClass.coe_zero, sub_zero, Function.comp_apply]
  field_simp
  ring

private lemma neg_of_eventually_neg {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hc : ContinuousOn f (Ioc 0 b)) (hne : ∀ x ∈ Ioc 0 b, f x ≠ 0)
    (hneg : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < 0) : f b < 0 := by
  by_contra! h
  have hlt : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < b :=
    (Iio_mem_nhds hb : Iio b ∈ 𝓝 (0 : ℝ)) |> mem_nhdsWithin_of_mem_nhds
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨x, hxp, hxb, hx⟩ := (hpos.and (hlt.and hneg)).exists
  have hs : Icc x b ⊆ Ioc 0 b := fun y hy => ⟨(mem_Ioi.mp hxp).trans_le hy.1, hy.2⟩
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hxb.le (hc.mono hs) ⟨hx.le, h⟩
  exact hne y (hs hy) he

private lemma weierstrassP_re_inv_continuousAt_zero (L : PeriodPair) :
    ContinuousAt (fun x : ℝ => ((L.weierstrassP (x : ℂ)).re)⁻¹) 0 := by
  let F (x : ℝ) := (L.weierstrassPExcept 0 (x : ℂ)).re
  have hF : ContinuousAt F 0 := by
    have hc : ContinuousAt (L.weierstrassPExcept 0) ((0 : ℝ) : ℂ) := by
      rw [ofReal_zero]
      exact (L.analyticAt_weierstrassPExcept 0).continuousAt
    exact continuous_re.continuousAt.comp
      (hc.comp (continuous_ofReal.continuousAt (x := (0 : ℝ))))
  have h (x : ℝ) : (L.weierstrassP (x : ℂ)).re = F x + 1 / x ^ 2 := by
    let l : L.lattice := 0
    have he := congrArg Complex.re (L.weierstrassPExcept_add l (x : ℂ))
    simpa [F, l, ← Complex.ofReal_pow, ← Complex.ofReal_div] using he.symm
  have he : (fun x : ℝ => ((L.weierstrassP (x : ℂ)).re)⁻¹) =
      fun x => x ^ 2 / (x ^ 2 * F x + 1) := by
    funext x
    by_cases hx : x = 0
    · simp [hx, L.weierstrassP_zero]
    rw [h, show F x + 1 / x ^ 2 = (x ^ 2 * F x + 1) / x ^ 2 by field_simp, inv_div]
  rw [he]
  exact (continuousAt_id.pow 2).div (((continuousAt_id.pow 2).mul hF).add continuousAt_const)
    (by simp)

private lemma sqrt_ratio_derivative {f : ℝ → ℝ} {x e y : ℝ} (he : 0 < e)
    (hef : e < f x) (hy : y < 0) (h : HasDerivAt f y x)
    (hsq : y ^ 2 = 4 * (f x ^ 3 - e ^ 3)) :
    HasDerivAt (fun u => Real.sqrt (e / f u))
      (Real.sqrt e * Real.sqrt (1 - Real.sqrt (e / f x) ^ 6)) x := by
  let t := Real.sqrt (e / f x)
  have hf : 0 < f x := he.trans hef
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos he hf)
  have ht₂ : t ^ 2 * f x = e :=
    (eq_div_iff hf.ne').mp (Real.sq_sqrt (div_nonneg he.le hf.le))
  have ht₁ : t < 1 := by
    have H : t ^ 2 < 1 := (eq_div_iff hf.ne').mpr ht₂ ▸ (div_lt_one hf).2 hef
    nlinarith
  have hpos : 0 ≤ 1 - t ^ 6 := sub_nonneg.mpr (pow_le_one₀ ht.le ht₁.le)
  have hd : HasDerivAt (fun u => Real.sqrt (e / f u))
      ((-e * y / f x ^ 2) / (2 * t)) x := by
    simpa only [t, Pi.div_apply, zero_mul, zero_sub, neg_mul] using
      (((hasDerivAt_const x e).div h hf.ne').sqrt (div_pos he hf).ne')
  have hD : (-e * y / f x ^ 2) / (2 * t) =
      Real.sqrt e * Real.sqrt (1 - t ^ 6) := by
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp ?_).resolve_right
    · have hp : 0 < (-e * y / f x ^ 2) / (2 * t) :=
        div_pos (div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos he) hy) (by positivity))
          (by positivity)
      have hq : 0 ≤ Real.sqrt e * Real.sqrt (1 - t ^ 6) := by positivity
      linarith
    rw [mul_pow, Real.sq_sqrt he.le, Real.sq_sqrt hpos, div_div, div_pow]
    apply (div_eq_iff (by positivity : (f x ^ 2 * (2 * t)) ^ 2 ≠ 0)).2
    calc
      (-e * y) ^ 2 = 4 * e ^ 2 * (f x ^ 3 - e ^ 3) := by
        rw [mul_pow, neg_pow_two, hsq]
        ring
      _ = e * (1 - t ^ 6) * (f x ^ 2 * (2 * t)) ^ 2 := by
        rw [← ht₂]
        ring
  rwa [hD] at hd

private lemma real_half_period_integral {a : ℝ} {f d : ℝ → ℝ} (ha : 0 < a)
    (he : 0 < f a) (hcont : ContinuousOn f (Ioc 0 a))
    (hzero : f 0 = 0) (hinv : ContinuousAt (fun x => (f x)⁻¹) 0)
    (hder : ∀ x ∈ Ioo 0 a, HasDerivAt f (d x) x)
    (hneg : ∀ x ∈ Ioo 0 a, d x < 0)
    (hsq : ∀ x ∈ Ioo 0 a, d x ^ 2 = 4 * (f x ^ 3 - f a ^ 3)) :
    (∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 6))⁻¹) = Real.sqrt (f a) * a := by
  -- The square-root ratio sends the pole to 0 and the half-period to 1.
  let T (x : ℝ) := Real.sqrt (f a / f x)
  have hanti : StrictAntiOn f (Ioc 0 a) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 a) hcont
    rw [interior_Ioc]
    intro x hx
    rw [(hder x hx).deriv]
    exact hneg x hx
  have hlt (x : ℝ) (hx : x ∈ Ioo 0 a) : f a < f x :=
    hanti (Ioo_subset_Ioc_self hx) ⟨ha, le_rfl⟩ hx.2
  have hT : ContinuousOn T (uIcc 0 a) := by
    rw [uIcc_of_le ha.le]
    intro x hx
    by_cases hx₀ : x = 0
    · subst x
      have hprod : ContinuousAt (fun x => f a * (f x)⁻¹) 0 := hinv.const_mul _
      simp only [T, div_eq_mul_inv]
      exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
        hprod.continuousWithinAt
    have hxp := lt_of_le_of_ne hx.1 (Ne.symm hx₀)
    have hfx : 0 < f x := by
      rcases hx.2.lt_or_eq with h | rfl
      · exact he.trans (hlt x ⟨hxp, h⟩)
      · exact he
    have hsubset : Icc (x / 2) a ⊆ Ioc 0 a :=
      fun y hy => ⟨(half_pos hxp).trans_le hy.1, hy.2⟩
    have hfc : ContinuousWithinAt f (Icc 0 a) x := by
      apply ((hcont x ⟨hxp, hx.2⟩).mono hsubset).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self hxp))] with y hy hy'
      exact ⟨hy'.le, hy.2⟩
    exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.div hfc hfx.ne')
  have hd (x : ℝ) (hx : x ∈ Ioo 0 a) :
      HasDerivAt T (Real.sqrt (f a) * Real.sqrt (1 - T x ^ 6)) x :=
    sqrt_ratio_derivative he (hlt x hx) (hneg x hx) (hder x hx) (hsq x hx)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := a) (g := fun t => (Real.sqrt (1 - t ^ 6))⁻¹) hT
    (by simpa only [min_eq_left ha.le, max_eq_right ha.le] using hd)
    (fun x _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hT₀ : T 0 = 0 := by simp [T, hzero]
  have hT₁ : T a = 1 := by simp [T, he.ne']
  rw [hT₀, hT₁] at hsub
  rw [← hsub]
  have hconst : (∫ _ in (0 : ℝ)..a, Real.sqrt (f a)) = Real.sqrt (f a) * a := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  rw [← hconst]
  apply intervalIntegral.integral_congr_Ioo_of_le ha.le
  intro x hx
  have hn : 0 < 1 - T x ^ 6 := by
    have hf : 0 < f x := he.trans (hlt x hx)
    have ht : T x < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (div_nonneg he.le hf.le) ((div_lt_one hf).2 (hlt x hx))
    exact sub_pos.mpr (pow_lt_one₀ (Real.sqrt_nonneg _) ht (by decide))
  change (Real.sqrt (1 - T x ^ 6))⁻¹ * (Real.sqrt (f a) * Real.sqrt (1 - T x ^ 6)) =
    Real.sqrt (f a)
  rw [mul_left_comm, inv_mul_cancel₀ (Real.sqrt_pos.2 hn).ne', mul_one]

private lemma beta_sixth_half :
    Complex.betaIntegral (1 / 6) (1 / 2) =
      6 * ((∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 6))⁻¹ : ℝ) : ℂ) := by
  have hb : Complex.betaIntegral (1 / 6) (1 / 2) =
      ((∫ u in (0 : ℝ)..1, u ^ (-(5 / 6) : ℝ) * (1 - u) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro u hu
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr hu.2.le)]
    push_cast
    norm_num
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun t : ℝ => t ^ 6) (f' := fun t => 6 * t ^ 5)
    (g := fun u => u ^ (-(5 / 6) : ℝ) * (1 - u) ^ (-(1 / 2) : ℝ))
    (a := 0) (b := 1) (continuousOn_id.pow 6)
    (fun t _ => by simpa using hasDerivAt_pow 6 t)
    (fun t ht => by
      have h : 0 < t := (min_eq_left zero_le_one : min (0 : ℝ) 1 = 0) ▸ ht.1
      positivity)
  simp only [zero_pow (by decide : 6 ≠ 0), one_pow] at hsub
  rw [hb, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← hsub,
    ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  have ht' : 0 < t := ht.1
  have hnn : 0 ≤ 1 - t ^ 6 := sub_nonneg.mpr (pow_le_one₀ ht'.le ht.2.le)
  have hpow : (t ^ 6) ^ (-(5 / 6) : ℝ) = (t ^ 5)⁻¹ := by
    rw [← Real.rpow_natCast t 6, ← Real.rpow_mul ht'.le]
    rw [show ((6 : ℕ) : ℝ) * (-(5 / 6)) = -(5 : ℝ) by norm_num,
      Real.rpow_neg ht'.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [Function.comp_apply, hpow, Real.rpow_neg hnn, ← Real.sqrt_eq_rpow]
  calc
    _ = ((t ^ 5)⁻¹ * t ^ 5) * (6 * (Real.sqrt (1 - t ^ 6))⁻¹) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (pow_pos ht' 5).ne', one_mul]

private lemma ray_eventually_neg (L : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (π : ℂ →L[ℝ] ℝ) (hπ : π (-2 / c ^ 3) < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), π (L.derivWeierstrassP ((t : ℂ) * c)) < 0 := by
  have hlim : Tendsto (fun t : ℝ => π ((t : ℂ) ^ 3 * L.derivWeierstrassP ((t : ℂ) * c)))
      (𝓝[>] 0) (𝓝 (π (-2 / c ^ 3))) :=
    π.continuous.continuousAt.tendsto.comp (scaled_derivative_limit L hc)
  have h := hlim.eventually (Iio_mem_nhds hπ)
  filter_upwards [self_mem_nhdsWithin, h] with t ht ht'
  change π ((t : ℂ) ^ 3 * L.derivWeierstrassP ((t : ℂ) * c)) < 0 at ht'
  have ht'' : (t : ℂ) ^ 3 = ((t ^ 3 : ℝ) : ℂ) := ofReal_pow t 3 |>.symm
  rw [ht'', ← Complex.real_smul, map_smul, smul_eq_mul] at ht'
  exact neg_of_mul_neg_right ht' (pow_nonneg (mem_Ioi.mp ht).le 3)

private lemma eisenstein_ray_im_neg (L : PeriodPair) {p : ℝ}
    (h₁ : L.ω₁ = p) (h₂ : L.ω₂ = p * ρ₃)
    (hrot : ∀ z, L.derivWeierstrassP (ρ₃ * z) = L.derivWeierstrassP z)
    (hconj : ∀ z, L.derivWeierstrassP (conj z) = conj (L.derivWeierstrassP z))
    {b : ℝ} (hb : 0 < b) (hbp : 2 * b < p) :
    let z := (b : ℂ) * (1 - ρ₃)
    (L.derivWeierstrassP z).re = 0 ∧ (L.derivWeierstrassP z).im < 0 := by
  let z (t : ℝ) := (t : ℂ) * (1 - ρ₃)
  have hzc (t : ℝ) : conj (z t) = -(ρ₃ * (ρ₃ * z t)) := by
    simp only [z, map_mul, conj_ofReal, map_sub, map_one, conj_ρ₃]
    linear_combination (t : ℂ) * (ρ₃_quadratic - ρ₃_cube)
  have hre (t : ℝ) : (L.derivWeierstrassP (z t)).re = 0 := by
    have h := hconj (z t)
    rw [hzc, L.derivWeierstrassP_neg, hrot, hrot] at h
    have he := congrArg Complex.re h
    simp only [neg_re, conj_re] at he
    linarith
  have hn (t : ℝ) (ht : t ∈ Ioc 0 b) : z t ∉ L.lattice := by
    simpa [z, sub_eq_add_neg] using ray_not_mem L h₁ h₂ ht.1
      (by linarith [ht.1, ht.2] : t < p) (-1)
  have hne (t : ℝ) (ht : t ∈ Ioc 0 b) : L.derivWeierstrassP (z t) ≠ 0 := by
    rw [ne_eq, L.derivWeierstrassP_eq_zero_iff (hn t ht)]
    have h := ray_not_mem L h₁ h₂ (by linarith [ht.1] : 0 < 2 * t)
      (by linarith [ht.2] : 2 * t < p) (-1)
    simpa [z, Complex.ofReal_mul, mul_assoc, sub_eq_add_neg] using h
  have hc : 1 - ρ₃ ≠ 0 := sub_ne_zero.mpr ρ₃_ne_one.symm
  have hcub : (1 - ρ₃) ^ 3 = -3 * (Real.sqrt 3 : ℂ) * I := by
    calc
      (1 - ρ₃) ^ 3 = -3 - 6 * ρ₃ := by
        linear_combination 3 * ρ₃_quadratic - ρ₃_cube
      _ = _ := by rw [ρ₃_eq]; ring
  refine ⟨hre b, neg_of_eventually_neg (f := fun t => (L.derivWeierstrassP (z t)).im)
    hb ?_ ?_ ?_⟩
  · intro t ht
    have hz : Continuous z := by dsimp [z]; fun_prop
    exact (continuous_im.continuousAt.comp
      ((L.analyticOnNhd_derivWeierstrassP _ (hn t ht)).continuousAt.comp
        hz.continuousAt)).continuousWithinAt
  · intro t ht he
    exact hne t ht (Complex.ext (by simpa using hre t) (by simpa using he))
  · apply ray_eventually_neg L hc imCLM
    change (-2 / (1 - ρ₃) ^ 3 : ℂ).im < 0
    rw [Complex.div_im, hcub, ← sub_div]
    have hnrm : 0 < normSq (-3 * (Real.sqrt 3 : ℂ) * I) := by
      rw [← hcub]
      exact normSq_pos.mpr (pow_ne_zero 3 hc)
    apply div_neg_of_neg_of_pos _ hnrm
    simp only [neg_im, im_ofNat, neg_zero, zero_mul, neg_re, re_ofNat, mul_im, mul_re,
      I_im, I_re, ofReal_im, ofReal_re, mul_zero, zero_add, mul_one, zero_sub]
    have hs : 0 < Real.sqrt 3 := by positivity
    linarith

private lemma eisenstein_ray_re_neg (L : PeriodPair) {p : ℝ}
    (h₁ : L.ω₁ = p) (h₂ : L.ω₂ = p * ρ₃)
    (hconj : ∀ z, L.derivWeierstrassP (conj z) = conj (L.derivWeierstrassP z))
    {b : ℝ} (hb : 0 < b) (hbp : 2 * b < p) :
    (L.derivWeierstrassP (b : ℂ)).re < 0 := by
  have hn (t : ℝ) (ht : t ∈ Ioc 0 b) : (t : ℂ) ∉ L.lattice := by
    simpa using ray_not_mem L h₁ h₂ ht.1 (by linarith [ht.1, ht.2] : t < p) 0
  apply neg_of_eventually_neg (f := fun t => (L.derivWeierstrassP (t : ℂ)).re) hb
  · intro t ht
    exact (continuous_re.continuousAt.comp
      ((L.analyticOnNhd_derivWeierstrassP _ (hn t ht)).continuousAt.comp
        continuous_ofReal.continuousAt)).continuousWithinAt
  · intro t ht he
    have hi := congrArg Complex.im (hconj (t : ℂ))
    simp only [conj_ofReal, conj_im] at hi
    have hd : L.derivWeierstrassP (t : ℂ) = 0 :=
      Complex.ext (by simpa using he) (by simp only [zero_im]; linarith)
    have hm := (L.derivWeierstrassP_eq_zero_iff (hn t ht)).mp hd
    have h := ray_not_mem L h₁ h₂ (by linarith [ht.1] : 0 < 2 * t)
      (by linarith [ht.2] : 2 * t < p) 0
    exact h (by simpa [Complex.ofReal_mul] using hm)
  · have h := ray_eventually_neg L (c := 1) one_ne_zero reCLM (by norm_num [reCLM_apply])
    simpa only [mul_one, reCLM_apply] using h

private lemma real_third_period_cube (L : PeriodPair) {p : ℝ} (hp : 0 < p)
    (h₁ : L.ω₁ = p) (h₂ : L.ω₂ = p * ρ₃)
    (hWP : ∀ z, L.weierstrassP (ρ₃ * z) = ρ₃ * L.weierstrassP z)
    (hreal : ∀ t : ℝ, ((L.weierstrassP t).re : ℂ) = L.weierstrassP t)
    (hdreal : ∀ t : ℝ, ((L.derivWeierstrassP t).re : ℂ) = L.derivWeierstrassP t)
    (hsq : ∀ z ∉ L.lattice, L.derivWeierstrassP z ^ 2 = 4 * L.weierstrassP z ^ 3 - 27)
    (hz₀ : L.weierstrassP ((1 - ρ₃) * p / 3) = 0)
    (hd₀ : conj (L.derivWeierstrassP ((1 - ρ₃) * p / 3)) =
      -L.derivWeierstrassP ((1 - ρ₃) * p / 3)) :
    L.weierstrassP (p / 3) = 3 := by
  let t : ℝ := p / 3
  let a : ℂ := (t : ℂ)
  let b : ℂ := (1 - ρ₃) * p / 3
  have hb : b = (t : ℂ) * (1 - ρ₃) := by dsimp [b, t]; push_cast; ring
  have haL : a ∉ L.lattice := by
    simpa [a] using ray_not_mem L h₁ h₂ (t := t) (by dsimp [t]; positivity)
      (by dsimp [t]; linarith) 0
  have hbL : b ∉ L.lattice := by
    rw [hb]
    simpa [sub_eq_add_neg] using ray_not_mem L h₁ h₂ (t := t) (by dsimp [t]; positivity)
      (by dsimp [t]; linarith) (-1)
  have hab₁ : a + b = ρ₃ * (ρ₃ * a) + L.ω₁ := by
    rw [hb, h₁]
    dsimp [a, t]
    push_cast
    linear_combination -(p : ℂ) / 3 * ρ₃_quadratic
  have hab₂ : a - b = ρ₃ * a := by rw [hb]; dsimp [a]; ring
  have hrotL {z : ℂ} (hz : z ∉ L.lattice) : ρ₃ * z ∉ L.lattice := by
    intro h
    have hR := eisenstein_rotation L h₁ h₂
    change ρ₃ * z ∈ (L.lattice : Set ℂ) at h
    rw [hR, Set.mem_smul_set] at h
    obtain ⟨w, hw, he⟩ := h
    exact hz ((mul_left_cancel₀ ρ₃_ne_zero he) ▸ hw)
  have habL : a + b ∉ L.lattice := by
    rw [hab₁]
    intro h
    exact hrotL (hrotL haL) (by simpa using sub_mem h L.ω₁_mem_lattice)
  let x := L.weierstrassP a
  let y := L.derivWeierstrassP a
  let v := L.derivWeierstrassP b
  have hx : (x.re : ℂ) = x := hreal t
  have hy : (y.re : ℂ) = y := hdreal t
  have hy₂ : y ^ 2 = 4 * x ^ 3 - 27 := hsq a haL
  have hv₂ : v ^ 2 = -27 := by simpa [b, hz₀] using hsq b hbL
  have hxpos : 0 < x.re := by
    have h : y.re ^ 2 = 4 * x.re ^ 3 - 27 := by exact_mod_cast (hx ▸ hy ▸ hy₂)
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg x.re)
    nlinarith [sq_nonneg y.re]
  have hxne : x ≠ 0 := hx ▸ ofReal_ne_zero.mpr hxpos.ne'
  have habL' : a - b ∉ L.lattice := hab₂ ▸ hrotL haL
  have hh := MathlibExt.Analysis.WeierstrassAdditionTheoremWanted.weierstrass_addition_theorem
    L a b hbL haL habL habL'
  have hper := L.weierstrassP_add_coe (ρ₃ * (ρ₃ * a)) ⟨_, L.ω₁_mem_lattice⟩
  change L.weierstrassP (ρ₃ * (ρ₃ * a) + L.ω₁) = _ at hper
  rw [hab₁, hper, hWP, hWP] at hh
  change ρ₃ * (ρ₃ * x) = 1 / 4 * ((y - v) / (x - L.weierstrassP b)) ^ 2 -
    x - L.weierstrassP b at hh
  rw [show L.weierstrassP b = 0 from hz₀, sub_zero, sub_zero] at hh
  have hq : ((y - v) / x) ^ 2 = -4 * ρ₃ * x := by
    linear_combination -4 * hh + 4 * x * ρ₃_quadratic
  have hq₁ : (y - v) ^ 2 = -4 * ρ₃ * x ^ 3 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hxne)] at hq
    linear_combination hq
  have hq₂ : (y + v) ^ 2 = -4 * (-1 - ρ₃) * x ^ 3 := by
    have hx' : conj x = x := by rw [← hx, conj_ofReal]
    have hy' : conj y = y := by rw [← hy, conj_ofReal]
    have hv : conj v = -v := hd₀
    simpa only [map_pow, map_sub, map_mul, map_neg, map_ofNat, hx', hy', hv, conj_ρ₃,
      sub_neg_eq_add] using congrArg (conj : ℂ → ℂ) hq₁
  -- Combining the addition formula with its conjugate eliminates the mixed term.
  have hcube : x ^ 3 = 27 := by
    linear_combination (hq₁ + hq₂) / 4 - (hy₂ + hv₂) / 2
  have hc : (x.re : ℂ) ^ 3 = 3 ^ 3 := by rw [hx, hcube]; norm_num
  have hr : x.re ^ 3 = 3 ^ 3 := by exact_mod_cast hc
  have hx₃ : x.re = 3 := by
    have hn : 0 < x.re ^ 2 + 3 * x.re + 9 := by positivity
    apply (mul_eq_zero.mp (_ : (x.re - 3) * (x.re ^ 2 + 3 * x.re + 9) = 0)).resolve_right
      hn.ne' |> sub_eq_zero.mp
    linear_combination hr
  rw [← show a = (p : ℂ) / 3 by simp [a, t]]
  change x = 3
  rw [← hx, hx₃]
  norm_num

@[expose] public section

open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry10bEuleriansymmetry NumberField

/-- **The Weierstrass function of the Eisenstein lattice.** Let $\rho = e^{2\pi i/3}$, let
$\varpi_1 = \int_0^1 (1 - t^3)^{-2/3}\,dt$, and let $\wp$ be the Weierstrass function of the
lattice $\Lambda = \varpi_1 \mathbb{Z} + \varpi_1 \rho \mathbb{Z}$, with derivative $\wp'$. Then for
every $u \in \mathbb{C} \setminus \Lambda$:
(a) $\wp(\rho u) = \rho\,\wp(u)$, $\wp(-u) = \wp(u)$, $\wp'(\rho u) = \wp'(u)$ and
$\wp'(-u) = -\wp'(u)$;
(b) $\wp(\bar u) = \overline{\wp(u)}$ and $\wp'(\bar u) = \overline{\wp'(u)}$;
(c) $\wp'(u)^2 = 4\wp(u)^3 - 27$.
Moreover, (d) $\wp(\varpi_1/3) = 3$ and $\wp((1 - \rho)\varpi_1/3) = 0$, and
(e) $\wp'(\varpi_1/3) = -9$ and $\wp'((1 - \rho)\varpi_1/3) = -3\sqrt{3}\,i$.

By (b), $\wp$ and $\wp'$ take real values at real points off $\Lambda$.

Source: Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 2
(`integers-2026-A112-lem-2`). -/
public theorem weierstrassP_eisenstein_lattice (L : PeriodPair) (ϖ : ℝ)
    (hϖ : ϖ = ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(2 / 3) : ℝ))
    (hω₁ : L.ω₁ = ϖ) (hω₂ : L.ω₂ = ϖ * Complex.exp (2 * Real.pi * Complex.I / 3)) :
    let ρ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    (∀ u ∉ L.lattice,
      L.weierstrassP (ρ * u) = ρ * L.weierstrassP u ∧ L.weierstrassP (-u) = L.weierstrassP u ∧
      L.derivWeierstrassP (ρ * u) = L.derivWeierstrassP u ∧
      L.derivWeierstrassP (-u) = -L.derivWeierstrassP u ∧
      L.weierstrassP (starRingEnd ℂ u) = starRingEnd ℂ (L.weierstrassP u) ∧
      L.derivWeierstrassP (starRingEnd ℂ u) = starRingEnd ℂ (L.derivWeierstrassP u) ∧
      L.derivWeierstrassP u ^ 2 = 4 * L.weierstrassP u ^ 3 - 27) ∧
    L.weierstrassP (ϖ / 3) = 3 ∧ L.weierstrassP ((1 - ρ) * ϖ / 3) = 0 ∧
    L.derivWeierstrassP (ϖ / 3) = -9 ∧
    L.derivWeierstrassP ((1 - ρ) * ϖ / 3) = -3 * Real.sqrt 3 * Complex.I
    := by
  dsimp only
  have hp : 0 < ϖ := by
    rw [hϖ, eisensteinRealPeriod_eq_beta_gamma.2.1]
    have hG := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
    positivity
  have hR := eisenstein_rotation L hω₁ hω₂
  have hWP (z : ℂ) := (rotation_values L hR z).1
  have hWD (z : ℂ) := (rotation_values L hR z).2
  have hC (z : ℂ) := conjugate_values L (fun _ => eisenstein_conj_mem L hω₁ hω₂) z
  have hDC (z : ℂ) := (hC z).2
  have hg₂ := eisenstein_g₂ L hR
  have hsq (z : ℂ) (hz : z ∉ L.lattice) :
      L.derivWeierstrassP z ^ 2 = 4 * L.weierstrassP z ^ 3 - L.g₃ := by
    simpa only [hg₂, zero_mul, sub_zero] using L.derivWeierstrassP_sq z hz
  let b : ℝ := ϖ / 3
  let w : ℂ := (1 - ρ₃) * ϖ / 3
  have hw : w = (b : ℂ) * (1 - ρ₃) := by dsimp [b, w]; push_cast; ring
  have hb : 0 < b := by dsimp [b]; positivity
  have hbp : 2 * b < ϖ := by dsimp [b]; linarith
  have hwL : w ∉ L.lattice := by
    rw [hw]
    simpa [sub_eq_add_neg] using ray_not_mem L hω₁ hω₂ hb (by linarith) (-1)
  have hwρ : ρ₃ * w = w + L.ω₂ := by
    rw [hω₂]
    dsimp [w]
    linear_combination -(ϖ : ℂ) / 3 * ρ₃_quadratic
  have hw₀ : L.weierstrassP w = 0 := by
    have h := L.weierstrassP_add_coe w ⟨_, L.ω₂_mem_lattice⟩
    change L.weierstrassP (w + L.ω₂) = L.weierstrassP w at h
    rw [← hwρ, hWP] at h
    have hmul : (ρ₃ - 1) * L.weierstrassP w = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ρ₃_ne_one)
  have hwD := eisenstein_ray_im_neg L hω₁ hω₂ hWD hDC hb hbp
  dsimp only at hwD
  rw [← hw] at hwD
  let v := (L.derivWeierstrassP w).im
  have hv : L.derivWeierstrassP w = (v : ℂ) * I := by
    apply Complex.ext <;> simp [v, hwD.1, mul_re, mul_im]
  have hg₃v : L.g₃ = (v ^ 2 : ℝ) := by
    have h := hsq w hwL
    rw [hw₀, hv, mul_pow, I_sq] at h
    push_cast
    linear_combination h
  let a : ℝ := ϖ / 2
  let f (x : ℝ) := (L.weierstrassP (x : ℂ)).re
  let d (x : ℝ) := (L.derivWeierstrassP (x : ℂ)).re
  have hf (x : ℝ) : (f x : ℂ) = L.weierstrassP (x : ℂ) :=
    Complex.conj_eq_iff_re.mp (by simpa using (hC (x : ℂ)).1.symm)
  have hd (x : ℝ) : (d x : ℂ) = L.derivWeierstrassP (x : ℂ) :=
    Complex.conj_eq_iff_re.mp (by simpa using (hC (x : ℂ)).2.symm)
  have ha : 0 < a := by dsimp [a]; positivity
  have hL (x : ℝ) (hx : x ∈ Ioc 0 a) : (x : ℂ) ∉ L.lattice := by
    simpa using ray_not_mem L hω₁ hω₂ hx.1 (by dsimp [a] at hx; linarith [hx.2]) 0
  have hhalf : (2 : ℂ) * (a : ℂ) = L.ω₁ := by rw [hω₁]; dsimp [a]; push_cast; ring
  have hda : L.derivWeierstrassP (a : ℂ) = 0 :=
    (L.derivWeierstrassP_eq_zero_iff (hL a ⟨ha, le_rfl⟩)).2 (hhalf ▸ L.ω₁_mem_lattice)
  have hg₃a : L.g₃ = 4 * (f a : ℂ) ^ 3 := by
    have h := hsq _ (hL a ⟨ha, le_rfl⟩)
    rw [hda, ← hf] at h
    linear_combination h
  have he : 0 < f a := by
    have h : v ^ 2 = 4 * f a ^ 3 := by exact_mod_cast hg₃v.symm.trans hg₃a
    have hpos : 0 < v ^ 2 := pow_pos (abs_pos.mpr (ne_of_lt hwD.2)) 2 |>.trans_eq (by
      rw [sq_abs])
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (f a))
    nlinarith
  have hderiv (x : ℝ) (hx : x ∈ Ioo 0 a) : HasDerivAt f (d x) x := by
    have h := (L.analyticOnNhd_weierstrassP _ (hL x (Ioo_subset_Ioc_self hx))).differentiableAt
    have h' := h.hasDerivAt
    rw [congrFun L.deriv_weierstrassP x] at h'
    exact h'.real_of_complex
  have hJ := real_half_period_integral ha he
    (fun x hx => (continuous_re.continuousAt.comp
      ((L.analyticOnNhd_weierstrassP _ (hL x hx)).continuousAt.comp
        continuous_ofReal.continuousAt)).continuousWithinAt)
    (by simp [f, L.weierstrassP_zero]) (weierstrassP_re_inv_continuousAt_zero L) hderiv
    (fun x hx => eisenstein_ray_re_neg L hω₁ hω₂ hDC hx.1 (by dsimp [a] at hx; linarith [hx.2]))
    (fun x hx => by
      have h := hsq _ (hL x (Ioo_subset_Ioc_self hx))
      rw [hg₃a, ← hf, ← hd] at h
      exact_mod_cast (by linear_combination h :
        (d x : ℂ) ^ 2 = 4 * ((f x : ℂ) ^ 3 - (f a : ℂ) ^ 3)))
  have hβ := eisensteinRealPeriod_eq_beta_gamma.2.2
  rw [← hϖ, beta_sixth_half, hJ] at hβ
  let r := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hscale : Real.sqrt (f a) * r = Real.sqrt 3 := by
    have h : ϖ = (r / (3 * Real.sqrt 3)) * (6 * (Real.sqrt (f a) * a)) := by
      exact_mod_cast hβ
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    dsimp [a] at h
    field_simp at h
    linear_combination -h / 6
  have hr : r ^ 3 = 2 := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hg₃ : L.g₃ = 27 := by
    have h := congrArg (fun x : ℝ => x ^ 6) hscale
    have hex (x : ℝ) : x ^ 6 = (x ^ 2) ^ 3 := by ring
    have hex' (x : ℝ) : x ^ 6 = (x ^ 3) ^ 2 := by ring
    rw [mul_pow, hex (Real.sqrt (f a)), Real.sq_sqrt he.le, hex' r, hr,
      hex (Real.sqrt 3), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h
    rw [hg₃a]
    exact_mod_cast (by linarith : 4 * f a ^ 3 = 27)
  have hs (z : ℂ) (hz : z ∉ L.lattice) :
      L.derivWeierstrassP z ^ 2 = 4 * L.weierstrassP z ^ 3 - 27 := hg₃ ▸ hsq z hz
  have hwC : conj (L.derivWeierstrassP w) = -L.derivWeierstrassP w := by
    rw [hv]
    simp
  have hb₃ := real_third_period_cube L hp hω₁ hω₂ hWP hf hd hs hw₀ hwC
  have hbC : (b : ℂ) = (ϖ : ℂ) / 3 := by simp [b]
  have hbL : (b : ℂ) ∉ L.lattice := by
    simpa using ray_not_mem L hω₁ hω₂ hb (by linarith) 0
  have hbD : L.derivWeierstrassP ((ϖ : ℂ) / 3) = -9 := by
    have hn := eisenstein_ray_re_neg L hω₁ hω₂ hDC hb hbp
    have h := hs _ hbL
    rw [hbC, hb₃, ← hbC, ← hd] at h
    have hc : (d b : ℂ) ^ 2 = (9 : ℂ) ^ 2 := by norm_num at h ⊢; exact h
    have h' : d b ^ 2 = 9 ^ 2 := by exact_mod_cast hc
    have hd₉ : d b = -9 :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp h').resolve_left (by dsimp [d]; linarith)
    rw [← hbC, ← hd, hd₉]
    norm_num
  have hwD' : L.derivWeierstrassP w = -3 * (Real.sqrt 3 : ℂ) * I := by
    have heq : v ^ 2 = (3 * Real.sqrt 3) ^ 2 := by
      have h : (v ^ 2 : ℝ) = 27 := by exact_mod_cast hg₃v.symm.trans hg₃
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), h]
      norm_num
    have hv' : v = -(3 * Real.sqrt 3) :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp heq).resolve_left (fun h => by
        have hvneg : v < 0 := hwD.2
        rw [h] at hvneg
        exact (not_lt_of_ge (by positivity)) hvneg)
    rw [hv, hv']
    push_cast
    ring
  exact ⟨fun u hu => ⟨hWP u, L.weierstrassP_neg u, hWD u, L.derivWeierstrassP_neg u,
    (hC u).1, (hC u).2, hs u hu⟩, hb₃, hw₀, hbD, hwD'⟩

end

end MetaMathlibExt
