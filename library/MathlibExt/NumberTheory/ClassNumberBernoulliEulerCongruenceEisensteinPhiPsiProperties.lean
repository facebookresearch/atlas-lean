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
public import
  MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinRealPeriodEqBetaGamma

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import MathlibExt.Analysis.SpecialFunctions.Elliptic.LatticeUnits
import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassParametrizationHolomorphic

/-!
# Identities for the Eisenstein elliptic functions

`MetaMathlibExt.eisensteinPhiPsi_properties` gives the rotation and conjugation symmetries,
derivatives, cubic identity, limits at the origin, and reflection formulas for the Eisenstein
elliptic functions.

## Reference

Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 3, parts (d)–(g).
-/

namespace MetaMathlibExt

open Complex Filter Set
open scoped Pointwise Topology

private noncomputable def rho : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private theorem rho_cube : rho ^ 3 = 1 := by
  rw [rho, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  ring

private theorem rho_im_pos : 0 < rho.im := by
  have he : (2 * (Real.pi : ℂ) * I / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [rho, he, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private theorem rho_relation : rho ^ 2 + rho + 1 = 0 := by
  have h : (rho - 1) * (rho ^ 2 + rho + 1) = 0 := by linear_combination rho_cube
  exact (mul_eq_zero.mp h).resolve_left fun e =>
    rho_im_pos.ne' (by simpa using congrArg Complex.im (sub_eq_zero.mp e))

private theorem rho_inv : rho⁻¹ = rho ^ 2 := by
  apply inv_eq_of_mul_eq_one_left
  linear_combination rho_cube

private theorem rho_conj : starRingEnd ℂ rho = -1 - rho := by
  have h : starRingEnd ℂ rho = rho⁻¹ := by
    rw [rho, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    have hi : starRingEnd ℂ I = -I := Complex.conj_I
    have hr : starRingEnd ℂ (Real.pi : ℂ) = (Real.pi : ℂ) := Complex.conj_ofReal _
    simp only [map_div₀, map_mul, map_ofNat, hi, hr]
    ring
  rw [h, rho_inv]
  linear_combination rho_relation

private theorem rho_smul_lattice (L : PeriodPair) {a : ℝ}
    (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = a * rho) :
    rho • (L.lattice : Set ℂ) = L.lattice := by
  have hmul : ∀ z ∈ L.lattice, rho * z ∈ L.lattice := by
    intro z hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    refine PeriodPair.mem_lattice.mpr ⟨-n, m - n, ?_⟩
    simp only [h₁, h₂, Int.cast_neg, Int.cast_sub]
    linear_combination -((n : ℂ) * (a : ℂ)) * rho_relation
  apply PeriodPair.smul_lattice_eq_of_mul_mem_of_inv_mul_mem
    (fun h => by simpa [h] using rho_cube) hmul
  intro z hz
  simpa [rho_inv, pow_two, mul_assoc] using hmul _ (hmul z hz)

private theorem rotate_weierstrass (L : PeriodPair)
    (h : rho • (L.lattice : Set ℂ) = L.lattice) (z : ℂ) :
    L.weierstrassP (rho * z) = rho * L.weierstrassP z ∧
      L.derivWeierstrassP (rho * z) = L.derivWeierstrassP z := by
  have hr : rho ≠ 0 := PeriodPair.ne_zero_of_smul_lattice_eq h
  let e := PeriodPair.latticeSmulEquiv hr h.symm
  have he (l : L.lattice) : (e l : ℂ) = rho * l := rfl
  constructor
  · rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← e.tsum_eq, ← tsum_mul_left]
    congr 1 with l
    rw [he, ← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div,
      mul_inv, mul_inv, ← mul_sub, ← inv_pow, rho_inv, ← pow_mul]
    norm_num
    have h4 : rho ^ 4 = rho := by rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, rho_cube, one_mul]
    rw [h4]
    exact Or.inl rfl
  · rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP, ← e.tsum_eq]
    congr 2 with l
    rw [he, ← mul_sub, mul_pow, rho_cube, one_mul]

private theorem conjugate_mem_lattice (L : PeriodPair) {a : ℝ}
    (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = a * rho) {z : ℂ} (hz : z ∈ L.lattice) :
    starRingEnd ℂ z ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
  refine PeriodPair.mem_lattice.mpr ⟨m - n, -n, ?_⟩
  have ha : starRingEnd ℂ (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
  simp only [h₁, h₂, map_add, map_mul, map_intCast, ha, rho_conj, Int.cast_neg, Int.cast_sub]
  ring

private theorem conjugate_weierstrass (L : PeriodPair) {a : ℝ}
    (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = a * rho) (z : ℂ) :
    L.weierstrassP (starRingEnd ℂ z) = starRingEnd ℂ (L.weierstrassP z) ∧
      L.derivWeierstrassP (starRingEnd ℂ z) = starRingEnd ℂ (L.derivWeierstrassP z) := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨starRingEnd ℂ (l : ℂ), conjugate_mem_lattice L h₁ h₂ l.2⟩
      invFun := fun l => ⟨starRingEnd ℂ (l : ℂ), conjugate_mem_lattice L h₁ h₂ l.2⟩
      left_inv := fun l => Subtype.ext (Complex.conj_conj (l : ℂ))
      right_inv := fun l => Subtype.ext (Complex.conj_conj (l : ℂ)) }
  have he (l : L.lattice) : (e l : ℂ) = starRingEnd ℂ (l : ℂ) := rfl
  have hsum (f : L.lattice → ℂ) :
      starRingEnd ℂ (∑' l, f l) = ∑' l, starRingEnd ℂ (f l) := Complex.conj_tsum f
  constructor
  · rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, hsum, ← e.tsum_eq]
    apply tsum_congr
    intro l
    simp only [he, map_sub, map_div₀, map_pow, map_one]
  · rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP, map_neg, hsum, ← e.tsum_eq]
    congr 1
    apply tsum_congr
    intro l
    simp only [he, map_sub, map_div₀, map_pow, map_ofNat]

private theorem eisenstein_g₂ (L : PeriodPair)
    (h : rho • (L.lattice : Set ℂ) = L.lattice) : L.g₂ = 0 := by
  have he := PeriodPair.g₂_eq_of_lattice_eq_smul (PeriodPair.ne_zero_of_smul_lattice_eq h) h.symm
  rw [rho_inv, ← pow_mul, show (2 * 4 : ℕ) = 3 * 2 + 2 by decide,
    pow_add, pow_mul, rho_cube, one_pow, one_mul] at he
  have hz : (1 - rho ^ 2) * L.g₂ = 0 := by linear_combination he
  refine (mul_eq_zero.mp hz).resolve_left fun hv => ?_
  have hs : rho ^ 2 = 1 := (sub_eq_zero.mp hv).symm
  have hr : rho = 1 := by linear_combination rho_cube - rho * hs
  exact rho_im_pos.ne' (by simpa using congrArg Complex.im hr)

private noncomputable def regularP (L : PeriodPair) (z : ℂ) : ℂ :=
  z ^ 2 * L.weierstrassPExcept 0 z + 1

private noncomputable def regularD (L : PeriodPair) (z : ℂ) : ℂ :=
  z ^ 3 * L.derivWeierstrassPExcept 0 z - 2

private theorem regularP_eq (L : PeriodPair) {z : ℂ} (hz : z ≠ 0) :
    regularP L z = z ^ 2 * L.weierstrassP z := by
  have h := L.weierstrassPExcept_add (0 : L.lattice) z
  simp only [Submodule.coe_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), div_zero] at h
  rw [← h, regularP]
  field_simp

private theorem regularD_eq (L : PeriodPair) {z : ℂ} (hz : z ≠ 0) :
    regularD L z = z ^ 3 * L.derivWeierstrassP z := by
  have h := L.derivWeierstrassPExcept_sub (0 : L.lattice) z
  simp only [Submodule.coe_zero, sub_zero] at h
  rw [← h, regularD]
  field_simp

private theorem regularP_continuous (L : PeriodPair) : ContinuousAt (regularP L) 0 := by
  unfold regularP
  exact ((continuousAt_id.pow 2).mul (L.analyticAt_weierstrassPExcept 0).continuousAt).add_const 1

private theorem regularD_continuous (L : PeriodPair) : ContinuousAt (regularD L) 0 := by
  unfold regularD
  exact ((continuousAt_id.pow 3).mul
    (L.analyticAt_derivWeierstrassPExcept 0).continuousAt).sub_const 2

private theorem real_lattice_multiple (L : PeriodPair) {a x : ℝ} (ha : 0 < a)
    (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = a * rho) (hx : (x : ℂ) ∈ L.lattice) :
    ∃ n : ℤ, (n : ℝ) * a = x := by
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.mp hx
  rw [h₁, h₂] at e
  have hi : (n : ℝ) * (a * rho.im) = 0 := by
    simpa [Complex.add_im, Complex.mul_im, Complex.ofReal_im] using congrArg Complex.im e
  have hn : n = 0 := by
    exact_mod_cast (mul_eq_zero.mp hi).resolve_right (mul_pos ha rho_im_pos).ne'
  refine ⟨m, ?_⟩
  simpa [hn, Complex.mul_re] using congrArg Complex.re e

private theorem no_integer_multiple_between {a x : ℝ} (ha : 0 < a)
    (hx : x ∈ Ioo 0 a) (n : ℤ) (hn : (n : ℝ) * a = x) : False := by
  have hl : (0 : ℝ) < n := (mul_pos_iff_of_pos_right ha).mp (hn ▸ hx.1)
  have hu : (n : ℝ) < 1 := (mul_lt_mul_iff_of_pos_right ha).mp (by simpa [hn] using hx.2)
  have hli : 0 < n := by exact_mod_cast hl
  have hui : n < 1 := by exact_mod_cast hu
  omega

private theorem weierstrassP_real_ne_zero (L : PeriodPair) {a x : ℝ} (ha : 0 < a)
    (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = a * rho) (hx : x ∈ Ioo 0 a) :
    L.weierstrassP (x : ℂ) ≠ 0 := by
  have hxL : (x : ℂ) ∉ L.lattice := fun h => by
    obtain ⟨n, hn⟩ := real_lattice_multiple L ha h₁ h₂ h
    exact no_integer_multiple_between ha hx n hn
  have hrot := rho_smul_lattice L h₁ h₂
  have hi := PeriodPair.inv_smul_lattice_eq hrot
  have hρx : rho * (x : ℂ) ∉ L.lattice := fun h => hxL (by
    have h' := PeriodPair.mul_mem_of_smul_lattice_eq hi h
    simpa [← mul_assoc, PeriodPair.ne_zero_of_smul_lattice_eq hrot] using h')
  intro hz
  have he : L.weierstrassP (x : ℂ) = L.weierstrassP (rho * (x : ℂ)) := by
    rw [(rotate_weierstrass L hrot _).1, hz, mul_zero]
  have hno (y : ℝ) (hy : rho * (x : ℂ) + y ∈ L.lattice) : False := by
    obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.mp hy
    rw [h₁, h₂] at e
    have hi : (n : ℝ) * a * rho.im = x * rho.im := by
      simpa [Complex.add_im, Complex.mul_im, mul_assoc, mul_comm, mul_left_comm] using
        congrArg Complex.im e
    exact no_integer_multiple_between ha hx n (mul_right_cancel₀ rho_im_pos.ne' hi)
  rcases (L.weierstrassP_eq_weierstrassP_iff hxL hρx).mp he with h | h
  · exact hno (-x) (by simpa [sub_eq_add_neg] using h)
  · exact hno x h

private theorem beta_half_period :
    Complex.betaIntegral (1 / 6) (1 / 2) =
      ((6 * ∫ s in (0 : ℝ)..1, (Real.sqrt (1 - s ^ 6))⁻¹ : ℝ) : ℂ) := by
  let g (t : ℝ) := t ^ (-(5 / 6) : ℝ) * (1 - t) ^ (-(1 / 2) : ℝ)
  have hcast : Complex.betaIntegral (1 / 6) (1 / 2) =
      ((∫ t in (0 : ℝ)..1, g t : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    have h₁ : ((-(5 / 6) : ℝ) : ℂ) = (1 / 6 : ℂ) - 1 := by push_cast; ring
    have h₂ : ((-(1 / 2) : ℝ) : ℂ) = (1 / 2 : ℂ) - 1 := by push_cast; ring
    simp only [g, Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le), Complex.ofReal_sub, Complex.ofReal_one,
      h₁, h₂]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun s : ℝ => s ^ 6) (f' := fun s => 6 * s ^ 5) (g := g) (a := 0) (b := 1)
    (continuous_id.pow 6).continuousOn
    (fun s _ => by simpa using hasDerivAt_pow 6 s)
    (fun s hs => mul_nonneg (by norm_num)
      (pow_nonneg (lt_of_le_of_lt (le_min le_rfl (by norm_num)) hs.1).le _))
  norm_num only [zero_pow (by decide : 6 ≠ 0), one_pow, min_self, max_self] at hsub
  rw [hcast, ← hsub, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
  intro t ht
  have hre : (t ^ 6) ^ (-(5 / 6) : ℝ) = (t ^ 5)⁻¹ := by
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul ht.1.le]
    norm_num
  have ht6 : t ^ 6 < 1 := pow_lt_one₀ ht.1.le ht.2 (by decide)
  dsimp [g, Function.comp_def]
  rw [hre, Real.rpow_neg (sub_nonneg.mpr ht6.le), ← Real.sqrt_eq_rpow]
  field_simp [ht.1.ne']

private theorem half_period_substitution {a : ℝ} (ha : 0 < a) {p q : ℝ → ℝ}
    (hp : ∀ x ∈ Ioc 0 (a / 2), HasDerivAt p (q x) x)
    (hp0 : ContinuousAt (fun x => (p x)⁻¹) 0) (hz : p 0 = 0)
    (he : 0 < p (a / 2))
    (hpe : ∀ x ∈ Ioo 0 (a / 2), p (a / 2) < p x)
    (hq : ∀ x ∈ Ioo 0 (a / 2), q x < 0)
    (hsq : ∀ x ∈ Ioo 0 (a / 2), q x ^ 2 = 4 * p x ^ 3 - 4 * p (a / 2) ^ 3) :
    ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 6))⁻¹ =
      Real.sqrt (p (a / 2)) * (a / 2) := by
  let e := p (a / 2)
  let s (x : ℝ) := Real.sqrt e * (Real.sqrt (p x))⁻¹
  let g (t : ℝ) := (Real.sqrt (1 - t ^ 6))⁻¹
  have hb : 0 < a / 2 := by positivity
  have hs0 : s 0 = 0 := by simp [s, hz]
  have hsb : s (a / 2) = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr he).ne'
  have hsc : ContinuousOn s (uIcc 0 (a / 2)) := by
    rw [uIcc_of_le hb.le]
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst x
      apply ContinuousAt.continuousWithinAt
      simpa only [s, Function.comp_apply, Real.sqrt_inv] using
        (Real.continuous_sqrt.continuousAt.comp hp0).const_mul (Real.sqrt e)
    · have hpx : 0 < p x := by
        rcases hx.2.eq_or_lt with h' | h'
        · rwa [h']
        · exact he.trans (hpe x ⟨h, h'⟩)
      exact (((hp x ⟨h, hx.2⟩).continuousAt.sqrt.inv₀
        (Real.sqrt_pos.mpr hpx).ne').const_mul _).continuousWithinAt
  have hslt (x : ℝ) (hx : x ∈ Ioo 0 (a / 2)) : s x < 1 := by
    change Real.sqrt e * (Real.sqrt (p x))⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_one (Real.sqrt_pos.mpr (he.trans (hpe x hx)))]
    exact Real.sqrt_lt_sqrt he.le (hpe x hx)
  have hroot (x : ℝ) (hx : x ∈ Ioo 0 (a / 2)) : 0 < Real.sqrt (1 - s x ^ 6) := by
    apply Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ ?_ (hslt x hx) (by decide)))
    dsimp [s]
    positivity
  have hs' (x : ℝ) (hx : x ∈ Ioo 0 (a / 2)) :
      HasDerivAt s (Real.sqrt e * Real.sqrt (1 - s x ^ 6)) x := by
    have hpx : 0 < p x := he.trans (hpe x hx)
    have hpS : 0 < Real.sqrt (p x) := Real.sqrt_pos.mpr hpx
    have hS := Real.sq_sqrt hpx.le
    have heSq := Real.sq_sqrt he.le
    have hs6 : s x ^ 6 * p x ^ 3 = e ^ 3 := by
      have h : s x ^ 2 * p x = e := by
        dsimp [s]
        rw [mul_pow, inv_pow, hS, heSq, mul_assoc, inv_mul_cancel₀ hpx.ne', mul_one]
      linear_combination (s x ^ 4 * p x ^ 2 + s x ^ 2 * p x * e + e ^ 2) * h
    have hqeq : -q x = 2 * Real.sqrt (p x) * p x * Real.sqrt (1 - s x ^ 6) := by
      apply (sq_eq_sq₀ (neg_nonneg.mpr (hq x hx).le) (by positivity)).mp
      rw [mul_pow, mul_pow, mul_pow, hS, Real.sq_sqrt (sub_nonneg.mpr
        (pow_lt_one₀ (by dsimp [s]; positivity) (hslt x hx) (by decide)).le), neg_sq]
      linear_combination hsq x hx + 4 * hs6
    convert (((hp x ⟨hx.1, hx.2.le⟩).sqrt hpx.ne').inv hpS.ne').const_mul
      (Real.sqrt e) using 1
    change Real.sqrt e * Real.sqrt (1 - s x ^ 6) =
      Real.sqrt e * (-(q x / (2 * Real.sqrt (p x))) / Real.sqrt (p x) ^ 2)
    rw [hS, ← neg_div, hqeq]
    field_simp [hpx.ne', hpS.ne']
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := s) (f' := fun x => Real.sqrt e * Real.sqrt (1 - s x ^ 6))
    (g := g) (a := 0) (b := a / 2) hsc
    (fun x hx => hs' x (by simpa only [min_eq_left hb.le, max_eq_right hb.le] using hx))
    (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [hs0, hsb] at hsub
  calc
    (∫ t in (0 : ℝ)..1, g t) = ∫ x in (0 : ℝ)..a / 2,
        g (s x) * (Real.sqrt e * Real.sqrt (1 - s x ^ 6)) := hsub.symm
    _ = ∫ _ in (0 : ℝ)..a / 2, Real.sqrt e := by
      apply intervalIntegral.integral_congr_Ioo_of_le hb.le
      intro x hx
      change (Real.sqrt (1 - s x ^ 6))⁻¹ * (Real.sqrt e * Real.sqrt (1 - s x ^ 6)) = _
      rw [mul_left_comm, inv_mul_cancel₀ (hroot x hx).ne', mul_one]
    _ = _ := by simp [intervalIntegral.integral_const, mul_comm, e]

private theorem eisenstein_g₃ (L : PeriodPair) {a : ℝ}
    (ha : a = ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(2 / 3) : ℝ))
    (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = a * rho) (hg₂ : L.g₂ = 0) : L.g₃ = 27 := by
  have hperiod := eisensteinRealPeriod_eq_beta_gamma
  change _ ∧ _ ∧ _ at hperiod
  rw [← ha] at hperiod
  have ha0 : 0 < a := by
    rw [hperiod.2.1]
    positivity
  let b := a / 2
  let p (x : ℝ) := (L.weierstrassP (x : ℂ)).re
  let q (x : ℝ) := (L.derivWeierstrassP (x : ℂ)).re
  have hb : 0 < b := by dsimp [b]; positivity
  have hba : b < a := by dsimp [b]; linarith
  have hbI : b ∈ Ioc 0 b := ⟨hb, le_rfl⟩
  have hP (x : ℝ) : ((p x : ℝ) : ℂ) = L.weierstrassP x :=
    Complex.conj_eq_iff_re.mp (by
      simpa using (conjugate_weierstrass L h₁ h₂ (x : ℂ)).1.symm)
  have hQ (x : ℝ) : ((q x : ℝ) : ℂ) = L.derivWeierstrassP x :=
    Complex.conj_eq_iff_re.mp (by
      simpa using (conjugate_weierstrass L h₁ h₂ (x : ℂ)).2.symm)
  have hoff (x : ℝ) (hx : x ∈ Ioc 0 b) : (x : ℂ) ∉ L.lattice := fun h => by
    obtain ⟨n, hn⟩ := real_lattice_multiple L ha0 h₁ h₂ h
    exact no_integer_multiple_between ha0 ⟨hx.1, hx.2.trans_lt hba⟩ n hn
  have hpn (x : ℝ) (hx : x ∈ Ioc 0 b) : p x ≠ 0 := fun h =>
    weierstrassP_real_ne_zero L ha0 h₁ h₂ ⟨hx.1, hx.2.trans_lt hba⟩ (by rw [← hP, h, ofReal_zero])
  have hp (x : ℝ) (hx : x ∈ Ioc 0 b) : HasDerivAt p (q x) x :=
    (L.hasDerivAt_weierstrassP (hoff x hx)).real_of_complex
  have hq (x : ℝ) (hx : x ∈ Ioc 0 b) : HasDerivAt q (6 * p x ^ 2) x := by
    have hd := (L.analyticOnNhd_derivWeierstrassP x (hoff x hx)).differentiableAt.hasDerivAt
    rw [L.deriv_derivWeierstrassP (hoff x hx), hg₂, zero_div, sub_zero, ← hP] at hd
    simpa only [← ofReal_pow, ← ofReal_ofNat, ← ofReal_mul, ofReal_re] using hd.real_of_complex
  have hqb : q b = 0 := by
    have h : L.derivWeierstrassP (b : ℂ) = 0 := by
      apply (L.derivWeierstrassP_eq_zero_iff (hoff b hbI)).mpr
      convert L.ω₁_mem_lattice using 1
      rw [h₁]
      push_cast [b]
      ring
    simp [q, h]
  have hqneg (x : ℝ) (hx : x ∈ Ioo 0 b) : q x < 0 := by
    have hm : StrictMonoOn q (Ioc 0 b) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
        (fun y hy => (hq y hy).continuousAt.continuousWithinAt)
      intro y hy
      have hy' := interior_subset hy
      rw [(hq y hy').deriv]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero (hpn y hy'))
    rw [← hqb]
    exact hm ⟨hx.1, hx.2.le⟩ hbI hx.2
  have hanti : StrictAntiOn p (Ioc 0 b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      (fun x hx => (hp x hx).continuousAt.continuousWithinAt)
    intro x hx
    rw [(hp x (interior_subset hx)).deriv]
    exact hqneg x (by simpa only [interior_Ioc] using hx)
  let A (x : ℝ) := (regularP L (x : ℂ)).re
  have hA : ContinuousAt A 0 :=
    Complex.continuous_re.continuousAt.comp
      ((regularP_continuous L).comp_of_eq Complex.continuous_ofReal.continuousAt ofReal_zero)
  have hA0 : A 0 = 1 := by simp [A, regularP]
  have hAx {x : ℝ} (hx : x ≠ 0) : A x = x ^ 2 * p x := by
    change (regularP L (x : ℂ)).re = _
    rw [regularP_eq L (ofReal_ne_zero.mpr hx), ← hP]
    simp only [← ofReal_pow, ← ofReal_mul, ofReal_re]
  have he : 0 < p b := by
    by_contra! hn
    have hav : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < A x :=
      nhdsWithin_le_nhds ((hA.tendsto).eventually (Ioi_mem_nhds (by rw [hA0]; norm_num)))
    obtain ⟨x, hx, hax⟩ := (hav.and (Ioo_mem_nhdsGT hb)).exists
    have hx0 := hax.1
    have hpx : 0 < p x := by
      rw [hAx hx0.ne'] at hx
      exact pos_of_mul_pos_right hx (sq_nonneg x)
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hax.2.le
      (fun y hy => (hp y ⟨hx0.trans_le hy.1, hy.2⟩).continuousAt.continuousWithinAt)
      (show (0 : ℝ) ∈ Icc (p b) (p x) from ⟨hn, hpx.le⟩)
    exact hpn y ⟨hx0.trans_le hy.1, hy.2⟩ hy0
  have hp0 : ContinuousAt (fun x => (p x)⁻¹) 0 := by
    have hC : ContinuousAt (fun x : ℝ => x ^ 2 / A x) 0 :=
      (continuousAt_id.pow 2).div hA (by rw [hA0]; norm_num)
    apply hC.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    by_cases hx : x = 0
    · simp [hx, p, L.weierstrassP_zero]
    · change (p x)⁻¹ = x ^ 2 / A x
      rw [hAx hx]
      symm
      simpa only [mul_one, one_div] using mul_div_mul_left 1 (p x) (pow_ne_zero 2 hx)
  have hgb : L.g₃ = 4 * ((p b : ℝ) : ℂ) ^ 3 := by
    have hd := L.derivWeierstrassP_sq ↑b (hoff b hbI)
    rw [← hP, ← hQ, hqb, hg₂] at hd
    norm_num at hd
    linear_combination hd
  have hsq (x : ℝ) (hx : x ∈ Ioo 0 b) : q x ^ 2 = 4 * p x ^ 3 - 4 * p b ^ 3 := by
    have hd := L.derivWeierstrassP_sq ↑x (hoff x ⟨hx.1, hx.2.le⟩)
    rw [← hP, ← hQ, hg₂, hgb] at hd
    exact_mod_cast (by simpa only [zero_mul, sub_zero] using hd :
      ((q x : ℝ) : ℂ) ^ 2 = 4 * ((p x : ℝ) : ℂ) ^ 3 - 4 * ((p b : ℝ) : ℂ) ^ 3)
  have hint := half_period_substitution ha0 hp hp0 (by simp [p, L.weierstrassP_zero]) he
    (fun x hx => hanti ⟨hx.1, hx.2.le⟩ hbI hx.2) hqneg hsq
  have hbeta := hperiod.2.2
  rw [beta_half_period, hint] at hbeta
  have heq : a = (2 : ℝ) ^ (1 / 3 : ℝ) / (3 * Real.sqrt 3) *
      (6 * (Real.sqrt (p b) * (a / 2))) := by exact_mod_cast hbeta
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr : (2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt (p b) = Real.sqrt 3 := by
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)] at heq
    apply (mul_right_cancel₀ ha0.ne')
    linear_combination -heq / 3
  have hrpow : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpow : ((2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt (p b)) ^ 6 = (Real.sqrt 3) ^ 6 :=
    congrArg (fun x : ℝ => x ^ 6) hr
  have htwo : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 6 = 4 := by
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, hrpow]
    norm_num
  rw [mul_pow, htwo, show (6 : ℕ) = 2 * 3 by decide, pow_mul, pow_mul,
    Real.sq_sqrt he.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hpow
  rw [hgb]
  exact_mod_cast (by norm_num at hpow; exact hpow : 4 * p b ^ 3 = 27)

private theorem eisenstein_limits (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) :
    Tendsto (fun u => 6 * L.weierstrassP (c * u) / (9 + L.derivWeierstrassP (c * u)))
      (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun u => (-9 + L.derivWeierstrassP (c * u)) / (9 + L.derivWeierstrassP (c * u)))
      (𝓝[≠] 0) (𝓝 1) := by
  let z (u : ℂ) := c * u
  have hz : Tendsto z (𝓝[≠] 0) (𝓝 0) := by
    have h : ContinuousAt z 0 := by dsimp [z]; fun_prop
    simpa [z] using h.continuousWithinAt.tendsto (s := ({0} : Set ℂ)ᶜ)
  have hP : Tendsto (fun u => regularP L (z u)) (𝓝[≠] 0) (𝓝 1) := by
    have h : Tendsto (regularP L) (𝓝 0) (𝓝 1) :=
      by simpa [regularP] using (regularP_continuous L).tendsto
    exact h.comp hz
  have hD : Tendsto (fun u => regularD L (z u)) (𝓝[≠] 0) (𝓝 (-2)) := by
    have h : Tendsto (regularD L) (𝓝 0) (𝓝 (-2)) :=
      by simpa [regularD] using (regularD_continuous L).tendsto
    exact h.comp hz
  have hp : Tendsto (fun u => 6 * z u * regularP L (z u)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (6 : ℂ))).mul hz |>.mul hP
  have hq : Tendsto (fun u => -9 * z u ^ 3 + regularD L (z u)) (𝓝[≠] 0) (𝓝 (-2)) := by
    simpa using ((tendsto_const_nhds (x := (-9 : ℂ))).mul (hz.pow 3)).add hD
  have hd : Tendsto (fun u => 9 * z u ^ 3 + regularD L (z u)) (𝓝[≠] 0) (𝓝 (-2)) := by
    simpa using ((tendsto_const_nhds (x := (9 : ℂ))).mul (hz.pow 3)).add hD
  have he : ∀ᶠ u in 𝓝[≠] (0 : ℂ), z u ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_ne_zero hc hu
  constructor
  · have hlim := hp.div hd (by norm_num)
    rw [zero_div] at hlim
    apply hlim.congr'
    filter_upwards [he] with u hu
    simp only [Pi.div_apply]
    rw [regularP_eq L hu, regularD_eq L hu]
    have hn : 6 * z u * (z u ^ 2 * L.weierstrassP (z u)) =
        z u ^ 3 * (6 * L.weierstrassP (z u)) := by ring
    rw [hn, mul_comm (9 : ℂ), ← mul_add]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hu)
  · have hlim := hq.div hd (by norm_num)
    rw [div_self (by norm_num : (-2 : ℂ) ≠ 0)] at hlim
    apply hlim.congr'
    filter_upwards [he] with u hu
    simp only [Pi.div_apply]
    rw [regularD_eq L hu]
    conv_lhs =>
      congr
      · rw [mul_comm (-9 : ℂ), ← mul_add]
      · rw [mul_comm (9 : ℂ), ← mul_add]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hu)

@[expose] public section

/-- **Identities for the Eisenstein elliptic functions $\varphi$ and $\psi$.** Let
$\rho = e^{2\pi i/3}$, let $\varpi_1 = \int_0^1 (1 - t^3)^{-2/3}\,dt$, and let $\wp$ be the
Weierstrass function of the lattice spanned by $\varpi_1$ and $\varpi_1\rho$. Put
$\varphi(u) = 6\wp(\varpi_1 u)/(9 + \wp'(\varpi_1 u))$ and
$\psi(u) = (\wp'(\varpi_1 u) - 9)/(\wp'(\varpi_1 u) + 9)$. For every $u \in \mathbb{C}$ with
$\varpi_1 u$ off the lattice and $\wp'(\varpi_1 u) \ne -9$: $\varphi(\rho u) = \rho\varphi(u)$,
$\psi(\rho u) = \psi(u)$, $\varphi(\bar u) = \overline{\varphi(u)}$,
$\psi(\bar u) = \overline{\psi(u)}$, the functions $\varphi$ and $\psi$ are complex differentiable
at $u$ with $\varphi'(u) = -3\varpi_1 \psi(u)^2$ and $\psi'(u) = 3\varpi_1 \varphi(u)^2$, and
$\varphi(u)^3 + \psi(u)^3 = 1$. As $u \to 0$ with $u \ne 0$, $\varphi(u) \to 0$ and
$\psi(u) \to 1$. For every $u$ with $\varpi_1 u$ off the lattice and $\wp'(\varpi_1 u)^2 \ne 81$:
$\varphi(-u) = -\varphi(u)/\psi(u)$ and $\psi(-u) = \psi(u)^{-1}$, and if moreover
$\wp(\varpi_1 u) \ne 0$, then $\varphi(u)^{-1} + \varphi(-u)^{-1} = 3/\wp(\varpi_1 u)$.

Source: Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 3 (`integers-2026-A112-lem-3`), parts (d)-(g). -/
public theorem eisensteinPhiPsi_properties (L : PeriodPair) (ϖ : ℝ)
    (hϖ : ϖ = ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(2 / 3) : ℝ))
    (hω₁ : L.ω₁ = ϖ) (hω₂ : L.ω₂ = ϖ * Complex.exp (2 * Real.pi * Complex.I / 3)) :
    let ρ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    let φ : ℂ → ℂ := fun u => 6 * L.weierstrassP (ϖ * u) / (9 + L.derivWeierstrassP (ϖ * u))
    let ψ : ℂ → ℂ := fun u =>
      (-9 + L.derivWeierstrassP (ϖ * u)) / (9 + L.derivWeierstrassP (ϖ * u))
    (∀ u : ℂ, (ϖ : ℂ) * u ∉ L.lattice → 9 + L.derivWeierstrassP (ϖ * u) ≠ 0 →
      φ (ρ * u) = ρ * φ u ∧ ψ (ρ * u) = ψ u ∧
      φ (starRingEnd ℂ u) = starRingEnd ℂ (φ u) ∧ ψ (starRingEnd ℂ u) = starRingEnd ℂ (ψ u) ∧
      HasDerivAt φ (-3 * ϖ * ψ u ^ 2) u ∧ HasDerivAt ψ (3 * ϖ * φ u ^ 2) u ∧
      φ u ^ 3 + ψ u ^ 3 = 1) ∧
    Filter.Tendsto φ (nhdsWithin 0 {0}ᶜ) (nhds 0) ∧
    Filter.Tendsto ψ (nhdsWithin 0 {0}ᶜ) (nhds 1) ∧
    (∀ u : ℂ, (ϖ : ℂ) * u ∉ L.lattice → 81 - L.derivWeierstrassP (ϖ * u) ^ 2 ≠ 0 →
      φ (-u) = -φ u / ψ u ∧ ψ (-u) = (ψ u)⁻¹ ∧
      (L.weierstrassP (ϖ * u) ≠ 0 → (φ u)⁻¹ + (φ (-u))⁻¹ = 3 / L.weierstrassP (ϖ * u)))
    := by
  intro ρ φ ψ
  change L.ω₂ = (ϖ : ℂ) * rho at hω₂
  have hrot := rho_smul_lattice L hω₁ hω₂
  have hg₂ := eisenstein_g₂ L hrot
  have hg₃ := eisenstein_g₃ L hϖ hω₁ hω₂ hg₂
  have hc : (ϖ : ℂ) ≠ 0 := hω₁ ▸ L.ω₁_ne_zero
  obtain ⟨hφ, hψ⟩ := eisenstein_limits L (ϖ : ℂ) hc
  refine ⟨?_, hφ, hψ, ?_⟩
  · intro u hu hd
    let z := (ϖ : ℂ) * u
    let P := L.weierstrassP z
    let Q := L.derivWeierstrassP z
    change 9 + Q ≠ 0 at hd
    have hcurve : Q ^ 2 = 4 * P ^ 3 - 27 := by
      simpa [P, Q, hg₂, hg₃] using L.derivWeierstrassP_sq z hu
    have hcz : (ϖ : ℂ) * starRingEnd ℂ u = starRingEnd ℂ z := by
      simp [z]
    have hlin : HasDerivAt (fun w : ℂ => (ϖ : ℂ) * w) (ϖ : ℂ) u := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id u).const_mul (ϖ : ℂ)
    have hP' : HasDerivAt (fun w : ℂ => L.weierstrassP ((ϖ : ℂ) * w)) (Q * ϖ) u :=
      (L.hasDerivAt_weierstrassP hu).comp u hlin
    have hQ' : HasDerivAt (fun w : ℂ => L.derivWeierstrassP ((ϖ : ℂ) * w))
        (6 * P ^ 2 * ϖ) u := by
      have h : HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP z) z :=
        (L.analyticOnNhd_derivWeierstrassP z hu).differentiableAt.hasDerivAt
      rw [L.deriv_derivWeierstrassP hu, hg₂, zero_div, sub_zero] at h
      exact h.comp u hlin
    have hdPow : (9 + Q) ^ 2 ≠ 0 := pow_ne_zero _ hd
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change 6 * L.weierstrassP ((ϖ : ℂ) * (rho * u)) /
        (9 + L.derivWeierstrassP ((ϖ : ℂ) * (rho * u))) = rho * (6 * P / (9 + Q))
      rw [mul_left_comm (ϖ : ℂ), (rotate_weierstrass L hrot z).1,
        (rotate_weierstrass L hrot z).2, ← mul_div_assoc, mul_left_comm]
    · dsimp only [ψ, ρ]
      change (-9 + L.derivWeierstrassP ((ϖ : ℂ) * (rho * u))) /
        (9 + L.derivWeierstrassP ((ϖ : ℂ) * (rho * u))) = _
      rw [mul_left_comm (ϖ : ℂ), (rotate_weierstrass L hrot z).2]
    · dsimp only [φ]
      rw [hcz, (conjugate_weierstrass L hω₁ hω₂ z).1, (conjugate_weierstrass L hω₁ hω₂ z).2]
      simp only [z, map_div₀, map_add, map_mul, map_ofNat]
    · dsimp only [ψ]
      rw [hcz, (conjugate_weierstrass L hω₁ hω₂ z).2]
      simp only [z, map_div₀, map_add, map_neg, map_ofNat]
    · convert (hP'.const_mul 6).fun_div (hQ'.const_add 9) hd using 1
      change -3 * (ϖ : ℂ) * ((-9 + Q) / (9 + Q)) ^ 2 =
        (6 * (Q * ϖ) * (9 + Q) - 6 * P * (6 * P ^ 2 * ϖ)) / (9 + Q) ^ 2
      rw [div_pow, ← mul_div_assoc, div_left_inj₀ hdPow]
      linear_combination -9 * (ϖ : ℂ) * hcurve
    · convert (hQ'.const_add (-9)).fun_div (hQ'.const_add 9) hd using 1
      change 3 * (ϖ : ℂ) * ((6 * P) / (9 + Q)) ^ 2 =
        (6 * P ^ 2 * ϖ * (9 + Q) - (-9 + Q) * (6 * P ^ 2 * ϖ)) / (9 + Q) ^ 2
      rw [div_pow, ← mul_div_assoc, div_left_inj₀ hdPow]
      ring
    · change (6 * P / (9 + Q)) ^ 3 + ((-9 + Q) / (9 + Q)) ^ 3 = 1
      rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero _ hd), one_mul]
      linear_combination -54 * hcurve
  · intro u _ hd
    dsimp only [φ, ψ]
    rw [mul_neg, L.weierstrassP_neg, L.derivWeierstrassP_neg]
    generalize L.weierstrassP (ϖ * u) = P
    generalize L.derivWeierstrassP (ϖ * u) = Q at hd ⊢
    have hp : 9 + Q ≠ 0 := fun h => hd (by linear_combination (9 - Q) * h)
    have hm : 9 + -Q ≠ 0 := fun h => hd (by linear_combination (9 + Q) * h)
    have hq : -9 + Q ≠ 0 := fun h => hm (by linear_combination -h)
    refine ⟨?_, ?_, fun hP => ?_⟩
    · field_simp [hp, hm, hq]
      ring
    · rw [inv_div]
      field_simp [hp, hm, hq]
      ring
    · rw [inv_div, inv_div]
      field_simp [hP]
      ring

end

end MetaMathlibExt
