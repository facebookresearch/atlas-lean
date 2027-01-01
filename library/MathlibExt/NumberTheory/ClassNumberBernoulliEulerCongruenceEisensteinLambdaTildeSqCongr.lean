/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.RingTheory.Valuation.LocalSubring
import MathlibExt.Analysis.WeierstrassAdditionTheorem
import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassParametrizationHolomorphic
import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassPValues
import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceWeierstrassPEisensteinLattice
import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinPhiPsiProperties
import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinRealPeriodEqBetaGamma

/-!
# Congruence for the square of a product of Eisenstein division values

`MetaMathlibExt.eisensteinLambdaTilde_sq_congr` gives the congruence
$\tilde\lambda^2 \equiv \Lambda^{2(\ell-1)/3}$ modulo $\Lambda^{2(\ell-1)/3 + 1}$.

## Reference

Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 10 (`integers-2026-A112-lem-10`).
-/

namespace MetaMathlibExt

open Complex Filter Topology

section Helpers

/-- The function `φ` of the statement. -/
private noncomputable def eisPhi (L : PeriodPair) (ϖ : ℝ) (u : ℂ) : ℂ :=
  6 * L.weierstrassP (ϖ * u) / (9 + L.derivWeierstrassP (ϖ * u))

/-! ### Addition on the Fermat cubic -/

/-- The chord through two points of the Fermat cubic meets it again where the polar form
vanishes. -/
private lemma fermat_polar {f₁ g₁ f₂ g₂ F G s t : ℂ} (h₁ : f₁ ^ 3 + g₁ ^ 3 = 1)
    (h₂ : f₂ ^ 3 + g₂ ^ 3 = 1) (hQ : F ^ 3 + G ^ 3 = 1) (hs : s ≠ 0) (ht : t ≠ 0)
    (hF : (s + t) * F = s * f₁ + t * f₂) (hG : (s + t) * G = s * g₁ + t * g₂) :
    s * (f₁ ^ 2 * f₂ + g₁ ^ 2 * g₂ - 1) + t * (f₁ * f₂ ^ 2 + g₁ * g₂ ^ 2 - 1) = 0 := by
  have e : (s * f₁ + t * f₂) ^ 3 + (s * g₁ + t * g₂) ^ 3 - (s + t) ^ 3 = 0 := by
    rw [← hF, ← hG]
    linear_combination (s + t) ^ 3 * hQ
  have key : (3 * s * t) * (s * (f₁ ^ 2 * f₂ + g₁ ^ 2 * g₂ - 1) +
      t * (f₁ * f₂ ^ 2 + g₁ * g₂ ^ 2 - 1)) = 0 := by
    linear_combination e - s ^ 3 * h₁ - t ^ 3 * h₂
  exact (mul_eq_zero.mp key).resolve_left (by simp [hs, ht])

/-- The Fermat cubic contains no line: the two polar forms of distinct points cannot both
vanish. -/
private lemma fermat_polar_ne {f₁ g₁ f₂ g₂ : ℂ} (h₁ : f₁ ^ 3 + g₁ ^ 3 = 1)
    (h₂ : f₂ ^ 3 + g₂ ^ 3 = 1) (hA : f₁ ^ 2 * f₂ + g₁ ^ 2 * g₂ - 1 = 0)
    (hB : f₁ * f₂ ^ 2 + g₁ * g₂ ^ 2 - 1 = 0) : f₁ = f₂ ∧ g₁ = g₂ := by
  set u := f₂ - f₁ with hu
  set v := g₂ - g₁ with hv
  have hC : f₁ * u ^ 2 + g₁ * v ^ 2 = 0 := by linear_combination hB - 2 * hA + h₁
  have hD : u ^ 3 + v ^ 3 = 0 := by linear_combination h₂ - 3 * hB + 3 * hA - h₁
  have h6 : u ^ 6 = 0 := by
    linear_combination ((f₁ * u ^ 2 + g₁ * v ^ 2) ^ 2 - 3 * (f₁ * u ^ 2 + g₁ * v ^ 2) * f₁ * u ^ 2
      + 3 * f₁ ^ 2 * u ^ 4) * hC + g₁ ^ 3 * (u ^ 3 - v ^ 3) * hD - u ^ 6 * h₁
  have hu0 : u = 0 := (pow_eq_zero_iff (n := 6) (by norm_num)).mp h6
  have hv0 : v = 0 := by
    have h3 : v ^ 3 = 0 := by rw [hu0] at hD; linear_combination hD
    exact (pow_eq_zero_iff (n := 3) (by norm_num)).mp h3
  constructor
  · linear_combination -hu0
  · linear_combination -hv0

/-- **Addition on the Fermat cubic in the form of Dixon.** If `(F, G)` is the third point of the
chord through `(f₁, g₁)` and `(f₂, g₂)`, then `(-F/G, 1/G)` is given by Dixon's formulas. -/
private lemma fermat_dixon {f₁ g₁ f₂ g₂ F G s t : ℂ} (h₁ : f₁ ^ 3 + g₁ ^ 3 = 1)
    (h₂ : f₂ ^ 3 + g₂ ^ 3 = 1) (hQ : F ^ 3 + G ^ 3 = 1) (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : s + t ≠ 0) (hne : ¬ (f₁ = f₂ ∧ g₁ = g₂))
    (hF : (s + t) * F = s * f₁ + t * f₂) (hG : (s + t) * G = s * g₁ + t * g₂) :
    -F * (1 - f₁ ^ 3 * f₂ ^ 3) = G * (f₁ * g₂ ^ 2 + f₂ * g₁ ^ 2 - f₁ ^ 2 * f₂ ^ 2 * g₁ * g₂) ∧
      1 - f₁ ^ 3 * f₂ ^ 3 = G * (g₁ * g₂ - f₁ * f₂ * (f₁ * g₂ ^ 2 + f₂ * g₁ ^ 2)) := by
  have hpol := fermat_polar h₁ h₂ hQ hs ht hF hG
  set A := f₁ ^ 2 * f₂ + g₁ ^ 2 * g₂ - 1 with hA
  set B := f₁ * f₂ ^ 2 + g₁ * g₂ ^ 2 - 1 with hB
  have hB0 : B ≠ 0 := by
    intro hB0
    have hA0 : A = 0 := by
      rw [hB0, mul_zero, add_zero] at hpol
      exact (mul_eq_zero.mp hpol).resolve_left hs
    exact hne (fermat_polar_ne h₁ h₂ hA0 hB0)
  set den := 1 - f₁ ^ 3 * f₂ ^ 3
  set nf := f₁ * g₂ ^ 2 + f₂ * g₁ ^ 2 - f₁ ^ 2 * f₂ ^ 2 * g₁ * g₂
  set ng := g₁ * g₂ - f₁ * f₂ * (f₁ * g₂ ^ 2 + f₂ * g₁ ^ 2)
  have cα : (-f₁ * den - g₁ * nf) * B - (-f₂ * den - g₂ * nf) * A = 0 := by
    linear_combination (f₂ - f₁ * f₂ ^ 3) * h₁ + (-f₁ + f₁ ^ 3 * f₂) * h₂
  have cβ : (den - g₁ * ng) * B - (den - g₂ * ng) * A = 0 := by
    linear_combination (-f₁ * f₂ ^ 2 + f₁ ^ 2 * f₂ ^ 4) * h₁ + (f₁ ^ 2 * f₂ - f₁ ^ 4 * f₂ ^ 2) * h₂
  have eα : B * ((s + t) * (F * den + G * nf)) = 0 := by
    linear_combination (-(-f₂ * den - g₂ * nf)) * hpol - s * cα + B * den * hF + B * nf * hG
  have eβ : B * ((s + t) * (den - G * ng)) = 0 := by
    linear_combination (den - g₂ * ng) * hpol + s * cβ - B * ng * hG
  have e1 := (mul_eq_zero.mp ((mul_eq_zero.mp eα).resolve_left hB0)).resolve_left hst
  have e2 := (mul_eq_zero.mp ((mul_eq_zero.mp eβ).resolve_left hB0)).resolve_left hst
  exact ⟨by linear_combination -e1, by linear_combination e2⟩

private lemma derivWeierstrassP_add_chord (L : PeriodPair) (hg₂ : L.g₂ = 0) {z w : ℂ}
    (hw : w ∉ L.lattice) (hz : z ∉ L.lattice) (hadd : z + w ∉ L.lattice)
    (hsub : z - w ∉ L.lattice) :
    L.derivWeierstrassP (z + w) =
      -((L.derivWeierstrassP z - L.derivWeierstrassP w) / (L.weierstrassP z - L.weierstrassP w) *
        (L.weierstrassP (z + w) - L.weierstrassP z) + L.derivWeierstrassP z) := by
  have hd : L.weierstrassP z - L.weierstrassP w ≠ 0 := by
    intro he
    rcases (L.weierstrassP_eq_weierstrassP_iff hz hw).mp (sub_eq_zero.mp he) with h | h
    · exact hsub (by simpa using L.lattice.neg_mem h)
    · exact hadd (by simpa [add_comm] using h)
  have hU : ∀ᶠ t in 𝓝 z, t ∉ L.lattice ∧ t + w ∉ L.lattice ∧ t - w ∉ L.lattice := by
    have h1 := L.isClosed_lattice.isOpen_compl.mem_nhds hz
    have h2 : ∀ᶠ t in 𝓝 z, t + w ∉ L.lattice :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds hadd)
    have h3 : ∀ᶠ t in 𝓝 z, t - w ∉ L.lattice :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds hsub)
    filter_upwards [h1, h2, h3] with t ht1 ht2 ht3 using ⟨ht1, ht2, ht3⟩
  have hA : HasDerivAt (fun t => L.weierstrassP (t + w)) (L.derivWeierstrassP (z + w)) z :=
    (L.hasDerivAt_weierstrassP hadd).comp_add_const z w
  have hp := L.hasDerivAt_weierstrassP hz
  have hq : HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP z ^ 2) z := by
    have := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
    rwa [L.deriv_derivWeierstrassP hz, hg₂, zero_div, sub_zero] at this
  have hs := (hq.sub_const (L.derivWeierstrassP w)).div (hp.sub_const (L.weierstrassP w)) hd
  have hB := (((hs.pow 2).const_mul (1 / 4)).sub hp).sub_const (L.weierstrassP w)
  have hEq : (fun t => L.weierstrassP (t + w)) =ᶠ[𝓝 z] (fun t => 1 / 4 *
      ((L.derivWeierstrassP t - L.derivWeierstrassP w) / (L.weierstrassP t - L.weierstrassP w)) ^ 2
        - L.weierstrassP t - L.weierstrassP w) := by
    filter_upwards [hU] with t ht
    exact MathlibExt.Analysis.WeierstrassAdditionTheoremWanted.weierstrass_addition_theorem
      L t w hw ht.1 ht.2.1 ht.2.2
  have hu := hA.unique (hB.congr_of_eventuallyEq hEq)
  simp only [Pi.div_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hu
  rw [hu, MathlibExt.Analysis.WeierstrassAdditionTheoremWanted.weierstrass_addition_theorem
    L z w hw hz hadd hsub]
  have h1 := L.derivWeierstrassP_sq z hz
  have h2 := L.derivWeierstrassP_sq w hw
  rw [hg₂, zero_mul, sub_zero] at h1 h2
  set x₁ := L.weierstrassP z
  set y₁ := L.derivWeierstrassP z
  set x₂ := L.weierstrassP w
  set y₂ := L.derivWeierstrassP w
  have key : 2 * (6 * x₁ ^ 2 * (x₁ - x₂) - (y₁ - y₂) * y₁) + (y₁ - y₂) ^ 2 -
      4 * (x₁ - x₂) ^ 2 * (2 * x₁ + x₂) = 0 := by
    linear_combination (-1 : ℂ) * h1 + h2
  field_simp
  linear_combination (y₁ - y₂) * key

/-- The map `(x, y) ↦ (6x/(9 + y), (y - 9)/(y + 9))` sends the curve `y² = 4x³ - 27` to the
Fermat cubic. -/
private lemma fermat_of_curve (x y : ℂ) (hc : y ^ 2 = 4 * x ^ 3 - 27) (h9 : 9 + y ≠ 0) :
    (6 * x / (9 + y)) ^ 3 + ((y - 9) / (y + 9)) ^ 3 = 1 := by
  rw [add_comm y 9]
  field_simp
  linear_combination (-54 : ℂ) * hc

/-- **Dixon's addition formula** for `f = 6℘/(9 + ℘')` and `g = (℘' - 9)/(℘' + 9)` on a lattice
with `g₂ = 0` and `g₃ = 27`. -/
private lemma dixon_add (L : PeriodPair) (hg₂ : L.g₂ = 0)
    (hcurve : ∀ t ∉ L.lattice, L.derivWeierstrassP t ^ 2 = 4 * L.weierstrassP t ^ 3 - 27)
    {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hadd : z + w ∉ L.lattice)
    (hsub : z - w ∉ L.lattice) (h2zw : 2 * z + w ∉ L.lattice) (hz2w : z + 2 * w ∉ L.lattice)
    (h9z : 9 + L.derivWeierstrassP z ≠ 0) (h9w : 9 + L.derivWeierstrassP w ≠ 0)
    (h9a : 9 + L.derivWeierstrassP (z + w) ≠ 0) (h9b : 9 - L.derivWeierstrassP (z + w) ≠ 0) :
    let f : ℂ → ℂ := fun t => 6 * L.weierstrassP t / (9 + L.derivWeierstrassP t)
    let g : ℂ → ℂ := fun t => (L.derivWeierstrassP t - 9) / (L.derivWeierstrassP t + 9)
    f (z + w) * (1 - f z ^ 3 * f w ^ 3) =
        f z * g w ^ 2 + f w * g z ^ 2 - f z ^ 2 * f w ^ 2 * g z * g w ∧
      g (z + w) * (1 - f z ^ 3 * f w ^ 3) =
        g z * g w - f z * f w * (f z * g w ^ 2 + f w * g z ^ 2) := by
  intro f g
  have hd : L.weierstrassP z - L.weierstrassP w ≠ 0 := by
    intro he
    rcases (L.weierstrassP_eq_weierstrassP_iff hz hw).mp (sub_eq_zero.mp he) with h | h
    · exact hsub (by simpa using L.lattice.neg_mem h)
    · exact hadd (by simpa [add_comm] using h)
  have hx31 : L.weierstrassP (z + w) - L.weierstrassP z ≠ 0 := by
    intro he
    rcases (L.weierstrassP_eq_weierstrassP_iff hadd hz).mp (sub_eq_zero.mp he) with h | h
    · exact hw (by simpa using L.lattice.neg_mem h)
    · exact h2zw (by convert h using 1; ring)
  have hx32 : L.weierstrassP (z + w) - L.weierstrassP w ≠ 0 := by
    intro he
    rcases (L.weierstrassP_eq_weierstrassP_iff hadd hw).mp (sub_eq_zero.mp he) with h | h
    · exact hz (by convert L.lattice.neg_mem h using 1; ring)
    · exact hz2w (by convert h using 1; ring)
  have hchord := derivWeierstrassP_add_chord L hg₂ hw hz hadd hsub
  have c₁ := hcurve z hz
  have c₂ := hcurve w hw
  have c₃ := hcurve (z + w) hadd
  simp only [f, g]
  set x₁ := L.weierstrassP z
  set y₁ := L.derivWeierstrassP z
  set x₂ := L.weierstrassP w
  set y₂ := L.derivWeierstrassP w
  set x₃ := L.weierstrassP (z + w)
  set y₃ := L.derivWeierstrassP (z + w)
  have hd' : x₂ - x₁ ≠ 0 := fun h => hd (by linear_combination -h)
  obtain ⟨t, ht⟩ : ∃ t, t = (x₃ - x₁) / (x₂ - x₁) := ⟨_, rfl⟩
  have hxt : x₃ = x₁ + t * (x₂ - x₁) := by rw [ht]; field_simp; ring
  have hyt : -y₃ = y₁ + t * (y₂ - y₁) := by
    rw [hchord, ht]
    field_simp
    ring
  have h9z' : y₁ + 9 ≠ 0 := fun h => h9z (by linear_combination h)
  have h9w' : y₂ + 9 ≠ 0 := fun h => h9w (by linear_combination h)
  have hG0 : -y₃ - 9 ≠ 0 := fun h => h9a (by linear_combination -h)
  have hs : (1 - t) * (y₁ + 9) ≠ 0 := by
    refine mul_ne_zero ?_ h9z'
    intro h1
    apply hx32
    have : t = 1 := by linear_combination -h1
    rw [hxt, this]
    ring
  have htt : t * (y₂ + 9) ≠ 0 := by
    refine mul_ne_zero ?_ h9w'
    intro h0
    apply hx31
    rw [hxt, h0]
    ring
  have hsum : (1 - t) * (y₁ + 9) + t * (y₂ + 9) = 9 - y₃ := by linear_combination -hyt
  have hF : ((1 - t) * (y₁ + 9) + t * (y₂ + 9)) * (6 * x₃ / (9 - y₃)) =
      (1 - t) * (y₁ + 9) * (6 * x₁ / (9 + y₁)) + t * (y₂ + 9) * (6 * x₂ / (9 + y₂)) := by
    have e₁ : (1 - t) * (y₁ + 9) * (6 * x₁ / (9 + y₁)) = (1 - t) * (6 * x₁) := by
      field_simp
      ring
    have e₂ : t * (y₂ + 9) * (6 * x₂ / (9 + y₂)) = t * (6 * x₂) := by
      field_simp
      ring
    rw [hsum, mul_div_cancel₀ _ h9b, e₁, e₂, hxt]
    ring
  have hG : ((1 - t) * (y₁ + 9) + t * (y₂ + 9)) * ((-y₃ - 9) / (9 - y₃)) =
      (1 - t) * (y₁ + 9) * ((y₁ - 9) / (y₁ + 9)) + t * (y₂ + 9) * ((y₂ - 9) / (y₂ + 9)) := by
    have e₁ : (1 - t) * (y₁ + 9) * ((y₁ - 9) / (y₁ + 9)) = (1 - t) * (y₁ - 9) := by
      field_simp
    have e₂ : t * (y₂ + 9) * ((y₂ - 9) / (y₂ + 9)) = t * (y₂ - 9) := by
      field_simp
    rw [hsum, mul_div_cancel₀ _ h9b, e₁, e₂]
    linear_combination hyt
  have hfer := fermat_of_curve
  have hQ : (6 * x₃ / (9 - y₃)) ^ 3 + ((-y₃ - 9) / (9 - y₃)) ^ 3 = 1 := by
    have := hfer x₃ (-y₃) (by linear_combination c₃) (fun h => h9b (by linear_combination h))
    simpa [sub_eq_add_neg, add_comm] using this
  have hne : ¬ (6 * x₁ / (9 + y₁) = 6 * x₂ / (9 + y₂) ∧
      (y₁ - 9) / (y₁ + 9) = (y₂ - 9) / (y₂ + 9)) := by
    rintro ⟨hf, hg⟩
    rw [div_eq_div_iff h9z' h9w'] at hg
    have hy : y₁ = y₂ := by linear_combination hg / 18
    rw [hy, div_eq_div_iff h9w h9w] at hf
    apply hd
    have : (x₁ - x₂) * (6 * (9 + y₂)) = 0 := by linear_combination hf
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero (by norm_num) h9w)
  obtain ⟨d₁, d₂⟩ := fermat_dixon (hfer x₁ y₁ c₁ h9z) (hfer x₂ y₂ c₂ h9w) hQ hs htt
    (by rw [hsum]; exact h9b) hne hF hG
  have hG' : (-y₃ - 9) / (9 - y₃) ≠ 0 := div_ne_zero hG0 h9b
  have hφ : 6 * x₃ / (9 + y₃) = -(6 * x₃ / (9 - y₃)) / ((-y₃ - 9) / (9 - y₃)) := by
    rw [neg_div, div_div_div_cancel_right₀ h9b, ← neg_div, eq_div_iff hG0, div_mul_eq_mul_div,
      div_eq_iff h9a]
    ring
  have hψ : (y₃ - 9) / (y₃ + 9) = 1 / ((-y₃ - 9) / (9 - y₃)) := by
    rw [one_div_div, div_eq_div_iff (fun h => h9a (by linear_combination h)) hG0]
    ring
  constructor
  · rw [hφ, div_mul_eq_mul_div, d₁]
    exact mul_div_cancel_left₀ _ hG'
  · rw [hψ, div_mul_eq_mul_div, one_mul, d₂]
    exact mul_div_cancel_left₀ _ hG'

local notation "ρ₀" => Complex.exp (2 * Real.pi * Complex.I / 3)

/-! ### The Eisenstein lattice -/

private lemma rho_isPrimitiveRoot :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 := by
  simpa using Complex.isPrimitiveRoot_exp 3 (by norm_num)

private lemma rho_sq_add :
    Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 + Complex.exp (2 * Real.pi * Complex.I / 3) + 1
      = 0 := by
  have := rho_isPrimitiveRoot.geom_sum_eq_zero (by norm_num : 1 < 3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at this
  linear_combination this

private lemma rho_cube : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1 :=
  rho_isPrimitiveRoot.pow_eq_one

private lemma rho_im_ne_zero : (Complex.exp (2 * Real.pi * Complex.I / 3)).im ≠ 0 := by
  rw [Complex.exp_im]
  have h1 : (2 * Real.pi * Complex.I / 3).re = 0 := by simp
  have h2 : (2 * Real.pi * Complex.I / 3).im = 2 * Real.pi / 3 := by simp
  rw [h1, h2, Real.exp_zero, one_mul]
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'

/-- `1` and `ρ` are linearly independent over `ℝ`. -/
private lemma rho_lin_indep {x y : ℝ}
    (h : (x : ℂ) + y * Complex.exp (2 * Real.pi * Complex.I / 3) = 0) : x = 0 ∧ y = 0 := by
  have him := congrArg Complex.im h
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add, zero_im] at him
  have hy : y = 0 := (mul_eq_zero.mp him).resolve_right rho_im_ne_zero
  subst hy
  simpa using h

private lemma period_pos {ϖ : ℝ} (hϖ : ϖ = ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(2 / 3) : ℝ)) :
    0 < ϖ := by
  rw [hϖ, eisensteinRealPeriod_eq_beta_gamma.2.1]
  have hG := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  positivity

private lemma eis_mem_lattice_iff {L : PeriodPair} {ϖ : ℝ} (hϖ0 : ϖ ≠ 0) (hω₁ : L.ω₁ = ϖ)
    (hω₂ : L.ω₂ = ϖ * Complex.exp (2 * Real.pi * Complex.I / 3)) (w : ℂ) :
    (ϖ : ℂ) * w ∈ L.lattice ↔
      ∃ m n : ℤ, w = m + n * Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [PeriodPair.mem_lattice, hω₁, hω₂]
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, mul_left_cancel₀ (ofReal_ne_zero.mpr hϖ0) (by linear_combination -h)⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by ring⟩

/-- Integer coordinates in `ℤ + ℤρ` are unique. -/
private lemma int_rho_eq {m n m' n' : ℤ}
    (h : (m : ℂ) + n * Complex.exp (2 * Real.pi * Complex.I / 3) =
      m' + n' * Complex.exp (2 * Real.pi * Complex.I / 3)) : m = m' ∧ n = n' := by
  have h' : (((m - m' : ℤ) : ℝ) : ℂ) + ((n - n' : ℤ) : ℝ) *
      Complex.exp (2 * Real.pi * Complex.I / 3) = 0 := by
    push_cast
    linear_combination h
  obtain ⟨h1, h2⟩ := rho_lin_indep h'
  exact ⟨by exact_mod_cast sub_eq_zero.mp (by exact_mod_cast h1),
    by exact_mod_cast sub_eq_zero.mp (by exact_mod_cast h2)⟩

private lemma lam_ne_zero {a b : ℤ} {ℓ : ℕ} (hℓ : ℓ.Prime) (hN : (ℓ : ℤ) = a ^ 2 - a * b + b ^ 2) :
    (a : ℂ) + b * ρ₀ ≠ 0 := by
  intro h
  obtain ⟨rfl, rfl⟩ := int_rho_eq (m := a) (n := b) (m' := 0) (n' := 0) (by simpa using h)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self,
    add_zero, Nat.cast_eq_zero] at hN
  exact hℓ.ne_zero hN

/-- The point `ϖ m / λ` is a lattice point exactly when `ℓ ∣ m`. -/
private lemma divPoint_mem_iff {L : PeriodPair} {ϖ : ℝ} (hϖ0 : ϖ ≠ 0) (hω₁ : L.ω₁ = ϖ)
    (hω₂ : L.ω₂ = ϖ * ρ₀) {a b : ℤ} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hN : (ℓ : ℤ) = a ^ 2 - a * b + b ^ 2) (m : ℤ) :
    (ϖ : ℂ) * (m / ((a : ℂ) + b * ρ₀)) ∈ L.lattice ↔ (ℓ : ℤ) ∣ m := by
  rw [eis_mem_lattice_iff hϖ0 hω₁ hω₂]
  have hlam := lam_ne_zero hℓ hN
  have hNc : (ℓ : ℂ) = (a : ℂ) ^ 2 - a * b + b ^ 2 := by exact_mod_cast hN
  constructor
  · rintro ⟨c, d, h⟩
    have h1 : (m : ℂ) = (a + b * ρ₀) * (c + d * ρ₀) := by
      rw [← h]
      field_simp
    have h2 : ((a * c - b * d : ℤ) : ℂ) + ((a * d + b * c - b * d : ℤ) : ℂ) * ρ₀ =
        (m : ℂ) + ((0 : ℤ) : ℂ) * ρ₀ := by
      push_cast
      linear_combination -h1 - (b : ℂ) * d * rho_sq_add
    obtain ⟨e1, e2⟩ := int_rho_eq h2
    have hm : m ^ 2 = ℓ * (c ^ 2 - c * d + d ^ 2) := by
      rw [hN, ← e1]
      linear_combination (a * c - b * d - (a * d + b * c - b * d)) * e2
    exact (Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (n := 2) ⟨_, hm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k * (a - b), -(k * b), ?_⟩
    rw [div_eq_iff hlam]
    push_cast
    linear_combination (k : ℂ) * hNc + (k : ℂ) * b ^ 2 * rho_sq_add

private lemma three_mul_mem {L : PeriodPair} {x : ℂ} (hx : x ∈ L.lattice) : 3 * x ∈ L.lattice := by
  simpa [zsmul_eq_mul] using L.lattice.smul_mem (3 : ℤ) hx

/-- A nonintegral first coordinate in the period basis rules out lattice membership. -/
private lemma notMem_of_re {L : PeriodPair} {ϖ : ℝ} (hϖ0 : ϖ ≠ 0) (hω₁ : L.ω₁ = ϖ)
    (hω₂ : L.ω₂ = ϖ * ρ₀) {x y : ℝ} (hx : ∀ m : ℤ, (m : ℝ) ≠ x) :
    (ϖ : ℂ) * ((x : ℂ) + y * ρ₀) ∉ L.lattice := by
  rw [eis_mem_lattice_iff hϖ0 hω₁ hω₂]
  rintro ⟨m, n, h⟩
  have h' : (((x - m : ℝ)) : ℂ) + ((y - n : ℝ) : ℂ) * ρ₀ = 0 := by
    push_cast
    linear_combination h
  exact hx m (sub_eq_zero.mp (rho_lin_indep h').1).symm

private lemma notMem_of_im {L : PeriodPair} {ϖ : ℝ} (hϖ0 : ϖ ≠ 0) (hω₁ : L.ω₁ = ϖ)
    (hω₂ : L.ω₂ = ϖ * ρ₀) {x y : ℝ} (hy : ∀ n : ℤ, (n : ℝ) ≠ y) :
    (ϖ : ℂ) * ((x : ℂ) + y * ρ₀) ∉ L.lattice := by
  rw [eis_mem_lattice_iff hϖ0 hω₁ hω₂]
  rintro ⟨m, n, h⟩
  have h' : (((x - m : ℝ)) : ℂ) + ((y - n : ℝ) : ℂ) * ρ₀ = 0 := by
    push_cast
    linear_combination h
  exact hy n (sub_eq_zero.mp (rho_lin_indep h').2).symm

private lemma int_ne_third (m : ℤ) : (m : ℝ) ≠ 1 / 3 := by
  intro h
  have : (3 * m : ℝ) = 1 := by rw [h]; norm_num
  have : 3 * m = 1 := by exact_mod_cast this
  omega

private lemma int_ne_neg_third (m : ℤ) : (m : ℝ) ≠ -(1 / 3) := by
  intro h
  have : (3 * m : ℝ) = -1 := by rw [h]; norm_num
  have : 3 * m = -1 := by exact_mod_cast this
  omega

/-- On the Eisenstein lattice, `g₂ = 0` and `℘'² = 4℘³ - 27`; moreover, at points `z` with
`z` and `3z` off the lattice, `℘'(z) ≠ ±9` and `℘(z) ≠ 0`. -/
private lemma eis_facts {L : PeriodPair} {ϖ : ℝ}
    (hϖ : ϖ = ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(2 / 3) : ℝ))
    (hω₁ : L.ω₁ = ϖ) (hω₂ : L.ω₂ = ϖ * ρ₀) :
    L.g₂ = 0 ∧
    (∀ z ∉ L.lattice, L.derivWeierstrassP z ^ 2 = 4 * L.weierstrassP z ^ 3 - 27) ∧
    (∀ z ∉ L.lattice, 3 * z ∉ L.lattice →
      9 + L.derivWeierstrassP z ≠ 0 ∧ 9 - L.derivWeierstrassP z ≠ 0 ∧ L.weierstrassP z ≠ 0) := by
  have hϖ0 : ϖ ≠ 0 := (period_pos hϖ).ne'
  have H := weierstrassP_eisenstein_lattice L ϖ hϖ hω₁ hω₂
  dsimp only at H
  obtain ⟨H, hP3, hP0, -, -⟩ := H
  have hcurve (z : ℂ) (hz : z ∉ L.lattice) :
      L.derivWeierstrassP z ^ 2 = 4 * L.weierstrassP z ^ 3 - 27 := (H z hz).2.2.2.2.2.2
  -- Four points `z` with `3 z` in the lattice.
  have p₀ : (ϖ : ℂ) / 3 ∉ L.lattice := by
    have e : (ϖ : ℂ) / 3 = (ϖ : ℂ) * (((1 / 3 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * ρ₀) := by
      push_cast
      ring
    rw [e]
    exact notMem_of_re hϖ0 hω₁ hω₂ int_ne_third
  have p₁ : ρ₀ * ((ϖ : ℂ) / 3) ∉ L.lattice := by
    have e : ρ₀ * ((ϖ : ℂ) / 3) = (ϖ : ℂ) * (((0 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) * ρ₀) := by
      push_cast
      ring
    rw [e]
    exact notMem_of_im hϖ0 hω₁ hω₂ int_ne_third
  have p₂ : ρ₀ * (ρ₀ * ((ϖ : ℂ) / 3)) ∉ L.lattice := by
    have e : ρ₀ * (ρ₀ * ((ϖ : ℂ) / 3)) =
        (ϖ : ℂ) * (((-(1 / 3) : ℝ) : ℂ) + ((-(1 / 3) : ℝ) : ℂ) * ρ₀) := by
      push_cast
      linear_combination (ϖ : ℂ) / 3 * rho_sq_add
    rw [e]
    exact notMem_of_re hϖ0 hω₁ hω₂ int_ne_neg_third
  have q₀ : (1 - ρ₀) * (ϖ : ℂ) / 3 ∉ L.lattice := by
    have e : (1 - ρ₀) * (ϖ : ℂ) / 3 =
        (ϖ : ℂ) * (((1 / 3 : ℝ) : ℂ) + ((-(1 / 3) : ℝ) : ℂ) * ρ₀) := by
      push_cast
      ring
    rw [e]
    exact notMem_of_re hϖ0 hω₁ hω₂ int_ne_third
  have m₀ : 3 * ((ϖ : ℂ) / 3) ∈ L.lattice := by
    rw [mul_div_cancel₀ _ (by norm_num), ← hω₁]
    exact L.ω₁_mem_lattice
  have m₁ : 3 * (ρ₀ * ((ϖ : ℂ) / 3)) ∈ L.lattice := by
    have : 3 * (ρ₀ * ((ϖ : ℂ) / 3)) = L.ω₂ := by rw [hω₂]; ring
    rw [this]
    exact L.ω₂_mem_lattice
  have m₂ : 3 * (ρ₀ * (ρ₀ * ((ϖ : ℂ) / 3))) ∈ L.lattice := by
    have : 3 * (ρ₀ * (ρ₀ * ((ϖ : ℂ) / 3))) = -L.ω₁ - L.ω₂ := by
      rw [hω₁, hω₂]
      linear_combination (ϖ : ℂ) * rho_sq_add
    rw [this]
    exact L.lattice.sub_mem (L.lattice.neg_mem L.ω₁_mem_lattice) L.ω₂_mem_lattice
  have n₀ : 3 * ((1 - ρ₀) * (ϖ : ℂ) / 3) ∈ L.lattice := by
    have : 3 * ((1 - ρ₀) * (ϖ : ℂ) / 3) = L.ω₁ - L.ω₂ := by rw [hω₁, hω₂]; ring
    rw [this]
    exact L.lattice.sub_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
  have hP₁ : L.weierstrassP (ρ₀ * ((ϖ : ℂ) / 3)) = ρ₀ * 3 := by rw [(H _ p₀).1, hP3]
  have hP₂ : L.weierstrassP (ρ₀ * (ρ₀ * ((ϖ : ℂ) / 3))) = ρ₀ * (ρ₀ * 3) := by
    rw [(H _ p₁).1, hP₁]
  -- Equal values of `℘` transfer the property `3 z ∈ Λ`.
  have transfer {z z' : ℂ} (hz : z ∉ L.lattice) (hz' : z' ∉ L.lattice)
      (h3 : 3 * z' ∈ L.lattice) (he : L.weierstrassP z = L.weierstrassP z') :
      3 * z ∈ L.lattice := by
    rcases (L.weierstrassP_eq_weierstrassP_iff hz hz').mp he with h | h
    · have := L.lattice.sub_mem h3 (three_mul_mem h)
      convert this using 1
      ring
    · have := L.lattice.sub_mem (three_mul_mem h) h3
      convert this using 1
      ring
  have hg₂ : L.g₂ = 0 := by
    have e₁ := L.derivWeierstrassP_sq _ p₀
    have e₂ := L.derivWeierstrassP_sq _ q₀
    rw [hcurve _ p₀, hP3] at e₁
    rw [hcurve _ q₀, hP0] at e₂
    linear_combination (e₁ - e₂) / 3
  refine ⟨hg₂, hcurve, ?_⟩
  intro z hz h3z
  have hcube : L.derivWeierstrassP z ^ 2 = 81 →
      (L.weierstrassP z - 3) * (L.weierstrassP z - ρ₀ * 3) * (L.weierstrassP z - ρ₀ * (ρ₀ * 3))
        = 0 := by
    intro h81
    have hc := hcurve z hz
    linear_combination (1 / 4 : ℂ) * h81 - (1 / 4 : ℂ) * hc +
      (9 * L.weierstrassP z * ρ₀ - 3 * L.weierstrassP z ^ 2) * rho_sq_add - 27 * rho_cube
  have hnot81 : L.derivWeierstrassP z ^ 2 ≠ 81 := by
    intro h81
    rcases mul_eq_zero.mp (hcube h81) with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h3z (transfer hz p₀ m₀ (by rw [hP3]; linear_combination h))
      · exact h3z (transfer hz p₁ m₁ (by rw [hP₁]; linear_combination h))
    · exact h3z (transfer hz p₂ m₂ (by rw [hP₂]; linear_combination h))
  refine ⟨fun h => hnot81 ?_, fun h => hnot81 ?_, fun h => h3z (transfer hz q₀ n₀ ?_)⟩
  · have : L.derivWeierstrassP z = -9 := by linear_combination h
    rw [this]
    norm_num
  · have : L.derivWeierstrassP z = 9 := by linear_combination -h
    rw [this]
    norm_num
  · rw [h, hP0]

/-! ### The functions `φ` and `ψ` -/

/-- The companion `ψ(u) = (℘'(ϖ u) - 9)/(℘'(ϖ u) + 9)` of `φ`. -/
private noncomputable def eisPsi (L : PeriodPair) (ϖ : ℝ) (u : ℂ) : ℂ :=
  (L.derivWeierstrassP (ϖ * u) - 9) / (L.derivWeierstrassP (ϖ * u) + 9)

private lemma eisPhi_add_lattice {L : PeriodPair} {ϖ : ℝ} {μ : ℂ}
    (hμ : (ϖ : ℂ) * μ ∈ L.lattice) (u : ℂ) :
    eisPhi L ϖ (u + μ) = eisPhi L ϖ u ∧ eisPsi L ϖ (u + μ) = eisPsi L ϖ u := by
  simp only [eisPhi, eisPsi, mul_add]
  rw [L.weierstrassP_add_coe _ ⟨_, hμ⟩, L.derivWeierstrassP_add_coe _ ⟨_, hμ⟩]
  exact ⟨rfl, rfl⟩

/-- **Dixon's addition formula for `φ` and `ψ`.** -/
private lemma eis_dixon {L : PeriodPair} (hg₂ : L.g₂ = 0)
    (hcurve : ∀ t ∉ L.lattice, L.derivWeierstrassP t ^ 2 = 4 * L.weierstrassP t ^ 3 - 27)
    (ϖ : ℝ) {u v : ℂ} (hz : (ϖ : ℂ) * u ∉ L.lattice) (hw : (ϖ : ℂ) * v ∉ L.lattice)
    (hadd : (ϖ : ℂ) * (u + v) ∉ L.lattice) (hsub : (ϖ : ℂ) * (u - v) ∉ L.lattice)
    (h2zw : (ϖ : ℂ) * (2 * u + v) ∉ L.lattice) (hz2w : (ϖ : ℂ) * (u + 2 * v) ∉ L.lattice)
    (h9z : 9 + L.derivWeierstrassP (ϖ * u) ≠ 0) (h9w : 9 + L.derivWeierstrassP (ϖ * v) ≠ 0)
    (h9a : 9 + L.derivWeierstrassP (ϖ * (u + v)) ≠ 0)
    (h9b : 9 - L.derivWeierstrassP (ϖ * (u + v)) ≠ 0) :
    eisPhi L ϖ (u + v) * (1 - eisPhi L ϖ u ^ 3 * eisPhi L ϖ v ^ 3) =
        eisPhi L ϖ u * eisPsi L ϖ v ^ 2 + eisPhi L ϖ v * eisPsi L ϖ u ^ 2 -
          eisPhi L ϖ u ^ 2 * eisPhi L ϖ v ^ 2 * eisPsi L ϖ u * eisPsi L ϖ v ∧
      eisPsi L ϖ (u + v) * (1 - eisPhi L ϖ u ^ 3 * eisPhi L ϖ v ^ 3) =
        eisPsi L ϖ u * eisPsi L ϖ v -
          eisPhi L ϖ u * eisPhi L ϖ v * (eisPhi L ϖ u * eisPsi L ϖ v ^ 2 +
            eisPhi L ϖ v * eisPsi L ϖ u ^ 2) := by
  rw [mul_add] at hadd h9a h9b ⊢
  rw [mul_sub] at hsub
  have e₁ : (ϖ : ℂ) * (2 * u + v) = 2 * (ϖ * u) + ϖ * v := by ring
  have e₂ : (ϖ : ℂ) * (u + 2 * v) = ϖ * u + 2 * (ϖ * v) := by ring
  rw [e₁] at h2zw
  rw [e₂] at hz2w
  have := dixon_add L hg₂ hcurve hz hw hadd hsub h2zw hz2w h9z h9w h9a h9b
  simpa only [eisPhi, eisPsi, mul_add] using this

private lemma eisPhi_continuousAt {L : PeriodPair} {ϖ : ℝ} {u : ℂ} (hz : (ϖ : ℂ) * u ∉ L.lattice)
    (h9 : 9 + L.derivWeierstrassP (ϖ * u) ≠ 0) :
    ContinuousAt (eisPhi L ϖ) u ∧ ContinuousAt (eisPsi L ϖ) u := by
  have hm : ContinuousAt (fun t : ℂ => (ϖ : ℂ) * t) u :=
    (continuous_const.mul continuous_id).continuousAt
  have hP : ContinuousAt (fun t : ℂ => L.weierstrassP (ϖ * t)) u :=
    (L.analyticOnNhd_weierstrassP _ hz).continuousAt.comp_of_eq hm rfl
  have hD : ContinuousAt (fun t : ℂ => L.derivWeierstrassP (ϖ * t)) u :=
    (L.analyticOnNhd_derivWeierstrassP _ hz).continuousAt.comp_of_eq hm rfl
  have h9' : L.derivWeierstrassP (ϖ * u) + 9 ≠ 0 := fun h => h9 (by linear_combination h)
  exact ⟨(continuousAt_const.mul hP).div (continuousAt_const.add hD) h9,
    (hD.sub continuousAt_const).div (hD.add continuousAt_const) h9'⟩

/-- Near a point, an injective affine image avoids the lattice except possibly at the point. -/
private lemma eventually_notMem_affine (L : PeriodPair) {α β : ℂ} (hα : α ≠ 0) (u : ℂ) :
    ∀ᶠ t in 𝓝[≠] u, α * t + β ∉ L.lattice := by
  have hc : ContinuousAt (fun t : ℂ => α * t + β) u :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt
  have h := hc.preimage_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds (α * u + β))
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with t ht htu
  intro hmem
  apply ht
  refine ⟨hmem, ?_⟩
  intro heq
  apply htu
  have : α * (t - u) = 0 := by
    simp only [Set.mem_singleton_iff] at heq
    linear_combination heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hα)

/-- Off the lattice, `℘'` takes each nonzero value only at isolated points when `g₂ = 0`. -/
private lemma eventually_derivWeierstrassP_ne {L : PeriodPair} (hg₂ : L.g₂ = 0) {z : ℂ}
    (hz : z ∉ L.lattice) (c : ℂ) (hc : c ≠ 0) :
    ∀ᶠ w in 𝓝[≠] z, L.derivWeierstrassP w ≠ c := by
  rcases (L.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_or_eventually_ne
    (analyticAt_const (v := c)) with h | h
  · exfalso
    -- `℘'` constant near `z` forces `℘'' = 6 ℘² = 0` and then `℘' = 0` near `z`.
    have hU : ∀ᶠ w in 𝓝 z, w ∉ L.lattice := L.isClosed_lattice.isOpen_compl.mem_nhds hz
    have hd : ∀ᶠ w in 𝓝 z, deriv L.derivWeierstrassP w = 0 := by
      filter_upwards [h.eventually_nhds] with w hw
      have := Filter.EventuallyEq.deriv_eq
        (show L.derivWeierstrassP =ᶠ[𝓝 w] fun _ => c from hw)
      rw [this, deriv_const]
    have hP : ∀ᶠ w in 𝓝 z, L.weierstrassP w = 0 := by
      filter_upwards [hd, hU] with w hw hwU
      rw [L.deriv_derivWeierstrassP hwU, hg₂, zero_div, sub_zero] at hw
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination hw / 6)
    have h0 : L.derivWeierstrassP z = 0 := by
      have := Filter.EventuallyEq.deriv_eq (show L.weierstrassP =ᶠ[𝓝 z] fun _ => (0 : ℂ) from hP)
      rw [L.deriv_weierstrassP] at this
      simpa using this
    exact hc (h0 ▸ h.self_of_nhds).symm
  · exact h

/-- **Dixon's addition formula for `φ` and `ψ`**, wherever both sides are defined. -/
private lemma eis_dixon' {L : PeriodPair} (hg₂ : L.g₂ = 0)
    (hcurve : ∀ t ∉ L.lattice, L.derivWeierstrassP t ^ 2 = 4 * L.weierstrassP t ^ 3 - 27)
    {ϖ : ℝ} (hϖ0 : ϖ ≠ 0) {u v : ℂ} (hz : (ϖ : ℂ) * u ∉ L.lattice) (hw : (ϖ : ℂ) * v ∉ L.lattice)
    (hadd : (ϖ : ℂ) * (u + v) ∉ L.lattice)
    (h9z : 9 + L.derivWeierstrassP (ϖ * u) ≠ 0) (h9w : 9 + L.derivWeierstrassP (ϖ * v) ≠ 0)
    (h9a : 9 + L.derivWeierstrassP (ϖ * (u + v)) ≠ 0) :
    eisPhi L ϖ (u + v) * (1 - eisPhi L ϖ u ^ 3 * eisPhi L ϖ v ^ 3) =
        eisPhi L ϖ u * eisPsi L ϖ v ^ 2 + eisPhi L ϖ v * eisPsi L ϖ u ^ 2 -
          eisPhi L ϖ u ^ 2 * eisPhi L ϖ v ^ 2 * eisPsi L ϖ u * eisPsi L ϖ v ∧
      eisPsi L ϖ (u + v) * (1 - eisPhi L ϖ u ^ 3 * eisPhi L ϖ v ^ 3) =
        eisPsi L ϖ u * eisPsi L ϖ v -
          eisPhi L ϖ u * eisPhi L ϖ v * (eisPhi L ϖ u * eisPsi L ϖ v ^ 2 +
            eisPhi L ϖ v * eisPsi L ϖ u ^ 2) := by
  have hϖ0' : (ϖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hϖ0
  -- The two sides are continuous at `u` and agree on a punctured neighbourhood.
  obtain ⟨cu, cu'⟩ := eisPhi_continuousAt hz h9z
  have hsh : ContinuousAt (fun t : ℂ => t + v) u :=
    (continuous_id.add continuous_const).continuousAt
  obtain ⟨ca, ca'⟩ := eisPhi_continuousAt (u := u + v) hadd h9a
  have ca2 : ContinuousAt (fun t => eisPhi L ϖ (t + v)) u := ca.comp_of_eq hsh rfl
  have ca2' : ContinuousAt (fun t => eisPsi L ϖ (t + v)) u := ca'.comp_of_eq hsh rfl
  have hopen (s : Set ℂ) (hs : IsOpen s) (f : ℂ → ℂ) (hf : ContinuousAt f u) (h : f u ∈ s) :
      ∀ᶠ t in 𝓝[≠] u, f t ∈ s := nhdsWithin_le_nhds (hf.preimage_mem_nhds (hs.mem_nhds h))
  have hm : ContinuousAt (fun t : ℂ => (ϖ : ℂ) * t) u :=
    (continuous_const.mul continuous_id).continuousAt
  have hm2 : ContinuousAt (fun t : ℂ => (ϖ : ℂ) * (t + v)) u :=
    (continuous_const.mul (continuous_id.add continuous_const)).continuousAt
  have hD : ContinuousAt (fun t : ℂ => 9 + L.derivWeierstrassP (ϖ * t)) u :=
    continuousAt_const.add ((L.analyticOnNhd_derivWeierstrassP _ hz).continuousAt.comp_of_eq hm rfl)
  have hD2 : ContinuousAt (fun t : ℂ => 9 + L.derivWeierstrassP (ϖ * (t + v))) u :=
    continuousAt_const.add
      ((L.analyticOnNhd_derivWeierstrassP _ hadd).continuousAt.comp_of_eq hm2 rfl)
  have e1 := hopen _ L.isClosed_lattice.isOpen_compl _ hm hz
  have e2 := hopen _ L.isClosed_lattice.isOpen_compl _ hm2 hadd
  have e3 := hopen _ isOpen_ne _ hD h9z
  have e4 := hopen _ isOpen_ne _ hD2 h9a
  have e5 : ∀ᶠ t in 𝓝[≠] u, (ϖ : ℂ) * (t - v) ∉ L.lattice := by
    filter_upwards [eventually_notMem_affine L (β := -(ϖ * v)) hϖ0' u] with t ht
    convert ht using 2
    ring
  have e6 : ∀ᶠ t in 𝓝[≠] u, (ϖ : ℂ) * (2 * t + v) ∉ L.lattice := by
    filter_upwards [eventually_notMem_affine L (β := ϖ * v) (mul_ne_zero hϖ0' two_ne_zero) u]
      with t ht
    convert ht using 2
    ring
  have e7 : ∀ᶠ t in 𝓝[≠] u, (ϖ : ℂ) * (t + 2 * v) ∉ L.lattice := by
    filter_upwards [eventually_notMem_affine L (β := ϖ * (2 * v)) hϖ0' u] with t ht
    convert ht using 2
    ring
  have e8 : ∀ᶠ t in 𝓝[≠] u, 9 - L.derivWeierstrassP (ϖ * (t + v)) ≠ 0 := by
    have hne := eventually_derivWeierstrassP_ne hg₂ hadd 9 (by norm_num)
    have ht : Filter.Tendsto (fun t : ℂ => (ϖ : ℂ) * (t + v)) (𝓝[≠] u) (𝓝[≠] (ϖ * (u + v))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hm2.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t htu
      intro heq
      apply htu
      have : (ϖ : ℂ) * (t - u) = 0 := by
        simp only [Set.mem_singleton_iff] at heq
        linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hϖ0')
    filter_upwards [ht.eventually hne] with t h h0
    exact h (by linear_combination -h0)
  have hev : ∀ᶠ t in 𝓝[≠] u, _ := (((((((e1.and e2).and e3).and e4).and e5).and e6).and e7).and e8)
  have key := hev.mono fun t ht => by
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := ht
    exact eis_dixon hg₂ hcurve ϖ (u := t) (v := v) h1 hw h2 h5 h6 h7 h3 h9w h4 h8
  constructor
  · have hl : Filter.Tendsto (fun t => eisPhi L ϖ (t + v) * (1 - eisPhi L ϖ t ^ 3 *
        eisPhi L ϖ v ^ 3) - (eisPhi L ϖ t * eisPsi L ϖ v ^ 2 + eisPhi L ϖ v * eisPsi L ϖ t ^ 2 -
          eisPhi L ϖ t ^ 2 * eisPhi L ϖ v ^ 2 * eisPsi L ϖ t * eisPsi L ϖ v)) (𝓝[≠] u)
        (𝓝 (eisPhi L ϖ (u + v) * (1 - eisPhi L ϖ u ^ 3 * eisPhi L ϖ v ^ 3) -
          (eisPhi L ϖ u * eisPsi L ϖ v ^ 2 + eisPhi L ϖ v * eisPsi L ϖ u ^ 2 -
            eisPhi L ϖ u ^ 2 * eisPhi L ϖ v ^ 2 * eisPsi L ϖ u * eisPsi L ϖ v))) := by
      refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
      exact (ca2.mul (continuousAt_const.sub ((cu.pow 3).mul continuousAt_const))).sub
        (((cu.mul continuousAt_const).add (continuousAt_const.mul (cu'.pow 2))).sub
          ((((cu.pow 2).mul continuousAt_const).mul cu').mul continuousAt_const))
    have h0 : Filter.Tendsto (fun t => eisPhi L ϖ (t + v) * (1 - eisPhi L ϖ t ^ 3 *
        eisPhi L ϖ v ^ 3) - (eisPhi L ϖ t * eisPsi L ϖ v ^ 2 + eisPhi L ϖ v * eisPsi L ϖ t ^ 2 -
          eisPhi L ϖ t ^ 2 * eisPhi L ϖ v ^ 2 * eisPsi L ϖ t * eisPsi L ϖ v)) (𝓝[≠] u) (𝓝 0) :=
      tendsto_const_nhds.congr' (key.mono fun t ht => (sub_eq_zero.mpr ht.1).symm)
    exact sub_eq_zero.mp (tendsto_nhds_unique hl h0)
  · have hl : Filter.Tendsto (fun t => eisPsi L ϖ (t + v) * (1 - eisPhi L ϖ t ^ 3 *
        eisPhi L ϖ v ^ 3) - (eisPsi L ϖ t * eisPsi L ϖ v - eisPhi L ϖ t * eisPhi L ϖ v *
          (eisPhi L ϖ t * eisPsi L ϖ v ^ 2 + eisPhi L ϖ v * eisPsi L ϖ t ^ 2))) (𝓝[≠] u)
        (𝓝 (eisPsi L ϖ (u + v) * (1 - eisPhi L ϖ u ^ 3 * eisPhi L ϖ v ^ 3) -
          (eisPsi L ϖ u * eisPsi L ϖ v - eisPhi L ϖ u * eisPhi L ϖ v *
            (eisPhi L ϖ u * eisPsi L ϖ v ^ 2 + eisPhi L ϖ v * eisPsi L ϖ u ^ 2)))) := by
      refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
      exact (ca2'.mul (continuousAt_const.sub ((cu.pow 3).mul continuousAt_const))).sub
        ((cu'.mul continuousAt_const).sub ((cu.mul continuousAt_const).mul
          ((cu.mul continuousAt_const).add (continuousAt_const.mul (cu'.pow 2)))))
    have h0 : Filter.Tendsto (fun t => eisPsi L ϖ (t + v) * (1 - eisPhi L ϖ t ^ 3 *
        eisPhi L ϖ v ^ 3) - (eisPsi L ϖ t * eisPsi L ϖ v - eisPhi L ϖ t * eisPhi L ϖ v *
          (eisPhi L ϖ t * eisPsi L ϖ v ^ 2 + eisPhi L ϖ v * eisPsi L ϖ t ^ 2))) (𝓝[≠] u) (𝓝 0) :=
      tendsto_const_nhds.congr' (key.mono fun t ht => (sub_eq_zero.mpr ht.2).symm)
    exact sub_eq_zero.mp (tendsto_nhds_unique hl h0)

/-- **Tripling for `φ` and `ψ`.** With `X = φ(u)³`, `φ(3u) P(X) = 3 φ(u) ψ(u) (1 - X + X²)²` and
`ψ(3u) P(X) = s(X)`, where `P(X) = 1 + 2X - 8X² + 10X³ - 7X⁴ + X⁵` and
`s(X) = 1 - 7X + 10X² - 8X³ + 2X⁴ + X⁵`. -/
private lemma eis_triple {L : PeriodPair} (hg₂ : L.g₂ = 0)
    (hcurve : ∀ t ∉ L.lattice, L.derivWeierstrassP t ^ 2 = 4 * L.weierstrassP t ^ 3 - 27)
    {ϖ : ℝ} (hϖ0 : ϖ ≠ 0) {u : ℂ} (h1 : (ϖ : ℂ) * u ∉ L.lattice)
    (h2 : (ϖ : ℂ) * (2 * u) ∉ L.lattice) (h3 : (ϖ : ℂ) * (3 * u) ∉ L.lattice)
    (h91 : 9 + L.derivWeierstrassP (ϖ * u) ≠ 0) (h91' : 9 - L.derivWeierstrassP (ϖ * u) ≠ 0)
    (h92 : 9 + L.derivWeierstrassP (ϖ * (2 * u)) ≠ 0)
    (h93 : 9 + L.derivWeierstrassP (ϖ * (3 * u)) ≠ 0) :
    eisPhi L ϖ (3 * u) * (1 + 2 * eisPhi L ϖ u ^ 3 - 8 * (eisPhi L ϖ u ^ 3) ^ 2 +
        10 * (eisPhi L ϖ u ^ 3) ^ 3 - 7 * (eisPhi L ϖ u ^ 3) ^ 4 + (eisPhi L ϖ u ^ 3) ^ 5) =
      3 * eisPhi L ϖ u * eisPsi L ϖ u * (1 - eisPhi L ϖ u ^ 3 + (eisPhi L ϖ u ^ 3) ^ 2) ^ 2 ∧
    eisPsi L ϖ (3 * u) * (1 + 2 * eisPhi L ϖ u ^ 3 - 8 * (eisPhi L ϖ u ^ 3) ^ 2 +
        10 * (eisPhi L ϖ u ^ 3) ^ 3 - 7 * (eisPhi L ϖ u ^ 3) ^ 4 + (eisPhi L ϖ u ^ 3) ^ 5) =
      1 - 7 * eisPhi L ϖ u ^ 3 + 10 * (eisPhi L ϖ u ^ 3) ^ 2 - 8 * (eisPhi L ϖ u ^ 3) ^ 3 +
        2 * (eisPhi L ϖ u ^ 3) ^ 4 + (eisPhi L ϖ u ^ 3) ^ 5 := by
  have e2 : u + u = 2 * u := by ring
  have e3 : 2 * u + u = 3 * u := by ring
  have D2 := eis_dixon' hg₂ hcurve hϖ0 h1 h1 (by rw [e2]; exact h2) h91 h91 (by rw [e2]; exact h92)
  have D3 := eis_dixon' hg₂ hcurve hϖ0 h2 h1 (by rw [e3]; exact h3) h92 h91 (by rw [e3]; exact h93)
  rw [e2] at D2
  rw [e3] at D3
  have hfer := fermat_of_curve _ _ (hcurve _ h1) h91
  set x := eisPhi L ϖ u with hx
  set y := eisPsi L ϖ u with hy
  have hfer' : x ^ 3 + y ^ 3 = 1 := hfer
  have hy0 : y ≠ 0 := div_ne_zero (fun h => h91' (by linear_combination -h))
    (fun h => h91 (by linear_combination h))
  set f2 := eisPhi L ϖ (2 * u)
  set g2 := eisPsi L ϖ (2 * u)
  set f3 := eisPhi L ϖ (3 * u)
  set g3 := eisPsi L ϖ (3 * u)
  -- Doubling, with the factor `ψ(u)²` cancelled.
  have e1 : f2 * (y * (1 + x ^ 3)) = x * (2 - x ^ 3) := by
    have h : y ^ 2 * (f2 * (y * (1 + x ^ 3)) - x * (2 - x ^ 3)) = 0 := by
      linear_combination D2.1 + f2 * (1 + x ^ 3) * hfer'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hy0))
  have e2' : g2 * (y * (1 + x ^ 3)) = 1 - 2 * x ^ 3 := by
    have h : y ^ 2 * (g2 * (y * (1 + x ^ 3)) - (1 - 2 * x ^ 3)) = 0 := by
      linear_combination D2.2 + g2 * (1 + x ^ 3) * hfer'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hy0))
  set M := y * (1 + x ^ 3)
  have k1 : f3 * (M ^ 3 - (x * (2 - x ^ 3)) ^ 3 * x ^ 3) =
      x * (2 - x ^ 3) * y ^ 2 * M ^ 2 + x * (1 - 2 * x ^ 3) ^ 2 * M -
        (x * (2 - x ^ 3)) ^ 2 * x ^ 2 * (1 - 2 * x ^ 3) * y := by
    rw [← e1, ← e2']
    linear_combination M ^ 3 * D3.1
  have k2 : g3 * (M ^ 3 - (x * (2 - x ^ 3)) ^ 3 * x ^ 3) =
      (1 - 2 * x ^ 3) * y * M ^ 2 - x * (2 - x ^ 3) * x *
        (x * (2 - x ^ 3) * y ^ 2 * M + x * (1 - 2 * x ^ 3) ^ 2) := by
    rw [← e1, ← e2']
    linear_combination M ^ 3 * D3.2
  constructor
  · linear_combination k1 + (-(1 + x ^ 3) ^ 3 * f3 + x * y * (2 - x ^ 3) * (1 + x ^ 3) ^ 2) * hfer'
  · linear_combination k2 + (-(1 + x ^ 3) ^ 3 * g3 + (1 - 4 * x ^ 3 - 3 * (x ^ 3) ^ 2 +
      (x ^ 3) ^ 3 - (x ^ 3) ^ 4)) * hfer'

/-! ### Multiplication by `n ≡ 1 (mod 3)` -/

/-- The tripling polynomials `p = 3(1 - X + X²)²`, `q = P` and `s`. -/
private noncomputable def triP : Polynomial ℤ :=
  3 * (1 - Polynomial.X + Polynomial.X ^ 2) ^ 2
private noncomputable def triQ : Polynomial ℤ :=
  1 + 2 * Polynomial.X - 8 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 - 7 * Polynomial.X ^ 4 +
    Polynomial.X ^ 5
private noncomputable def triS : Polynomial ℤ :=
  1 - 7 * Polynomial.X + 10 * Polynomial.X ^ 2 - 8 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 +
    Polynomial.X ^ 5

/-- Numerators and common denominator of `φ(nu)/φ(u)` and `ψ(nu)/ψ(u)` as polynomials in
`φ(u)³`, for `n = 1 + 3k`. -/
private noncomputable def mulPoly : ℕ → Polynomial ℤ × Polynomial ℤ × Polynomial ℤ
  | 0 => (1, 1, 1)
  | k + 1 =>
    let a := (mulPoly k).1
    let b := (mulPoly k).2.1
    let c := (mulPoly k).2.2
    let X := Polynomial.X
    (a * triS ^ 2 * b ^ 2 * triQ + (1 - X) * triP * c ^ 2 * b * triQ ^ 2 -
        X * (1 - X) * a ^ 2 * triP ^ 2 * c * triS,
      b ^ 3 * triQ ^ 3 - X ^ 2 * (1 - X) * a ^ 3 * triP ^ 3,
      c * triS * b ^ 2 * triQ ^ 2 -
        X * a * triP * (a * triS ^ 2 * b + (1 - X) * triP * c ^ 2 * triQ))

private lemma mulPoly_eval_zero (k : ℕ) : (mulPoly k).2.1.eval 0 = 1 := by
  induction k with
  | zero => simp [mulPoly]
  | succ k ih =>
    simp only [mulPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, ih, triQ, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    norm_num

/-- **Multiplication by `n = 1 + 3k`.** At points `u` with `j ϖ u` and `3 j ϖ u` off the
lattice for `1 ≤ j ≤ n`, `φ(nu) b(φ(u)³) = φ(u) a(φ(u)³)` and `ψ(nu) b(φ(u)³) = ψ(u) c(φ(u)³)`. -/
private lemma eis_mul {L : PeriodPair} (hg₂ : L.g₂ = 0)
    (hcurve : ∀ t ∉ L.lattice, L.derivWeierstrassP t ^ 2 = 4 * L.weierstrassP t ^ 3 - 27)
    (hnp : ∀ z ∉ L.lattice, 3 * z ∉ L.lattice →
      9 + L.derivWeierstrassP z ≠ 0 ∧ 9 - L.derivWeierstrassP z ≠ 0 ∧ L.weierstrassP z ≠ 0)
    {ϖ : ℝ} (hϖ0 : ϖ ≠ 0) (k : ℕ) {u : ℂ}
    (hgood : ∀ j : ℕ, 1 ≤ j → j ≤ 1 + 3 * k →
      (ϖ : ℂ) * (j * u) ∉ L.lattice ∧ 3 * ((ϖ : ℂ) * (j * u)) ∉ L.lattice) :
    eisPhi L ϖ ((1 + 3 * k : ℕ) * u) * Polynomial.aeval (eisPhi L ϖ u ^ 3) (mulPoly k).2.1 =
        eisPhi L ϖ u * Polynomial.aeval (eisPhi L ϖ u ^ 3) (mulPoly k).1 ∧
      eisPsi L ϖ ((1 + 3 * k : ℕ) * u) * Polynomial.aeval (eisPhi L ϖ u ^ 3) (mulPoly k).2.1 =
        eisPsi L ϖ u * Polynomial.aeval (eisPhi L ϖ u ^ 3) (mulPoly k).2.2 := by
  induction k with
  | zero => simp [mulPoly]
  | succ k ih =>
    have ih' := ih fun j h1 h2 => hgood j h1 (by omega)
    have g := fun j h1 h2 => hgood j h1 h2
    obtain ⟨g1, g1'⟩ := g 1 le_rfl (by omega)
    obtain ⟨g2, g2'⟩ := g 2 (by norm_num) (by omega)
    obtain ⟨g3, g3'⟩ := g 3 (by norm_num) (by omega)
    obtain ⟨gn, gn'⟩ := g (1 + 3 * k) (by omega) (by omega)
    obtain ⟨gm, gm'⟩ := g (1 + 3 * (k + 1)) (by omega) (by omega)
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at g1 g1' g2 g2' g3 g3'
    obtain ⟨h91, h91', -⟩ := hnp _ g1 g1'
    obtain ⟨h92, -, -⟩ := hnp _ g2 g2'
    obtain ⟨h93, -, -⟩ := hnp _ g3 g3'
    obtain ⟨h9n, -, -⟩ := hnp _ gn gn'
    obtain ⟨h9m, -, -⟩ := hnp _ gm gm'
    obtain ⟨T1, T2⟩ := eis_triple hg₂ hcurve hϖ0 g1 g2 g3 h91 h91' h92 h93
    have em : ((1 + 3 * k : ℕ) : ℂ) * u + 3 * u = ((1 + 3 * (k + 1) : ℕ) : ℂ) * u := by
      push_cast
      ring
    have D := eis_dixon' hg₂ hcurve hϖ0 (u := ((1 + 3 * k : ℕ) : ℂ) * u) (v := 3 * u) gn g3
      (by rw [em]; exact gm) h9n h93 (by rw [em]; exact h9m)
    rw [em] at D
    have hfer : eisPhi L ϖ u ^ 3 + eisPsi L ϖ u ^ 3 = 1 := fermat_of_curve _ _ (hcurve _ g1) h91
    set x := eisPhi L ϖ u
    set y := eisPsi L ϖ u
    set X0 := x ^ 3
    set a := Polynomial.aeval X0 (mulPoly k).1
    set b := Polynomial.aeval X0 (mulPoly k).2.1
    set c := Polynomial.aeval X0 (mulPoly k).2.2
    set p := Polynomial.aeval X0 triP
    set q := Polynomial.aeval X0 triQ
    set s := Polynomial.aeval X0 triS
    have hp : p = 3 * (1 - X0 + X0 ^ 2) ^ 2 := by
      simp only [p, triP, map_mul, map_pow, map_sub, map_add, map_one, Polynomial.aeval_X,
        map_ofNat]
    have hq : q = 1 + 2 * X0 - 8 * X0 ^ 2 + 10 * X0 ^ 3 - 7 * X0 ^ 4 + X0 ^ 5 := by
      simp only [q, triQ, map_mul, map_pow, map_sub, map_add, map_one, Polynomial.aeval_X,
        map_ofNat]
    have hs : s = 1 - 7 * X0 + 10 * X0 ^ 2 - 8 * X0 ^ 3 + 2 * X0 ^ 4 + X0 ^ 5 := by
      simp only [s, triS, map_mul, map_pow, map_sub, map_add, map_one, Polynomial.aeval_X,
        map_ofNat]
    set Fn := eisPhi L ϖ (((1 + 3 * k : ℕ) : ℂ) * u)
    set Gn := eisPsi L ϖ (((1 + 3 * k : ℕ) : ℂ) * u)
    set F3 := eisPhi L ϖ (3 * u)
    set G3 := eisPsi L ϖ (3 * u)
    set Fm := eisPhi L ϖ (((1 + 3 * (k + 1) : ℕ) : ℂ) * u)
    set Gm := eisPsi L ϖ (((1 + 3 * (k + 1) : ℕ) : ℂ) * u)
    have T1' : F3 * q = x * y * p := by rw [hp, hq]; linear_combination T1
    have T2' : G3 * q = s := by rw [hq, hs]; linear_combination T2
    obtain ⟨I1, I2⟩ := ih'
    have k1 : Fm * (b ^ 3 * q ^ 3 - (Fn * b) ^ 3 * (F3 * q) ^ 3) =
        (Fn * b) * (G3 * q) ^ 2 * b ^ 2 * q + (F3 * q) * (Gn * b) ^ 2 * b * q ^ 2 -
          (Fn * b) ^ 2 * (F3 * q) ^ 2 * (Gn * b) * (G3 * q) := by
      linear_combination b ^ 3 * q ^ 3 * D.1
    have k2 : Gm * (b ^ 3 * q ^ 3 - (Fn * b) ^ 3 * (F3 * q) ^ 3) =
        (Gn * b) * (G3 * q) * b ^ 2 * q ^ 2 - (Fn * b) * (F3 * q) *
          ((Fn * b) * (G3 * q) ^ 2 * b + (F3 * q) * (Gn * b) ^ 2 * q) := by
      linear_combination b ^ 3 * q ^ 3 * D.2
    rw [I1, I2, T1', T2'] at k1 k2
    have hb' : Polynomial.aeval X0 (mulPoly (k + 1)).2.1 =
        b ^ 3 * q ^ 3 - X0 ^ 2 * (1 - X0) * a ^ 3 * p ^ 3 := by
      simp [mulPoly, a, b, p, q]
    have ha' : Polynomial.aeval X0 (mulPoly (k + 1)).1 =
        a * s ^ 2 * b ^ 2 * q + (1 - X0) * p * c ^ 2 * b * q ^ 2 -
          X0 * (1 - X0) * a ^ 2 * p ^ 2 * c * s := by
      simp [mulPoly, a, b, c, p, q, s]
    have hc' : Polynomial.aeval X0 (mulPoly (k + 1)).2.2 =
        c * s * b ^ 2 * q ^ 2 - X0 * a * p * (a * s ^ 2 * b + (1 - X0) * p * c ^ 2 * q) := by
      simp [mulPoly, a, b, c, p, q, s]
    rw [hb', ha', hc']
    constructor
    · linear_combination k1 + (Fm * a ^ 3 * p ^ 3 * x ^ 6 + x * p * c ^ 2 * b * q ^ 2 -
        x * x ^ 3 * a ^ 2 * p ^ 2 * c * s) * hfer
    · linear_combination k2 +
        (Gm * a ^ 3 * p ^ 3 * x ^ 6 - y * x ^ 3 * a * p ^ 2 * c ^ 2 * q) * hfer

/-- The algebraic integers of the subfield of `ℂ` generated by `s`. -/
private noncomputable def intK (s : Set ℂ) : Subring ℂ :=
  (integralClosure ℤ ℂ).toSubring ⊓ (IntermediateField.adjoin ℚ s).toSubalgebra.toSubring

private lemma mem_intK {s : Set ℂ} {x : ℂ} :
    x ∈ intK s ↔ IsIntegral ℤ x ∧ x ∈ IntermediateField.adjoin ℚ s := by
  simp [intK, Subring.mem_inf, mem_integralClosure_iff]

/-! ### Residues modulo `ℓ` -/

private lemma ell_mod_three {a b : ℤ} {ℓ : ℕ} (ha : a % 3 = 1) (hb : b % 3 = 0)
    (hN : (ℓ : ℤ) = a ^ 2 - a * b + b ^ 2) : ℓ % 3 = 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, a = 3 * s + 1 := ⟨a / 3, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, b = 3 * t := ⟨b / 3, by omega⟩
  have h : (ℓ : ℤ) = 3 * (3 * s ^ 2 + 2 * s - 3 * s * t - t + 3 * t ^ 2) + 1 := by
    rw [hN]
    ring
  generalize 3 * s ^ 2 + 2 * s - 3 * s * t - t + 3 * t ^ 2 = K at h
  omega

/-- The residue `r₀` is a primitive cube root of unity modulo `ℓ`. -/
private lemma r0_isPrimitiveRoot {a b : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hN : (ℓ : ℤ) = a ^ 2 - a * b + b ^ 2) {r₀ : ZMod ℓ}
    (hr₀ : (a : ZMod ℓ) + b * r₀ = 0) : IsPrimitiveRoot r₀ 3 := by
  have := Fact.mk hℓ
  have h3 := ell_mod_three ha hb hN
  have hb0 : (b : ZMod ℓ) ≠ 0 := by
    intro hb0
    have ha0 : (a : ZMod ℓ) = 0 := by rwa [hb0, zero_mul, add_zero] at hr₀
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha0 hb0
    obtain ⟨c, hc⟩ := ha0
    obtain ⟨d, hd⟩ := hb0
    have hpos : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
    have h1 : (ℓ : ℤ) * 1 = (ℓ : ℤ) * (ℓ * (c ^ 2 - c * d + d ^ 2)) := by
      rw [mul_one]
      nth_rewrite 1 [hN]
      rw [hc, hd]
      ring
    have h2 := mul_left_cancel₀ hpos h1
    have h4 : (ℓ : ℤ) ∣ 1 := ⟨_, h2⟩
    have h5 : (ℓ : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h4
    exact hℓ.one_lt.ne' (by exact_mod_cast h5)
  have hq : r₀ ^ 2 + r₀ + 1 = 0 := by
    have hN' : ((ℓ : ℤ) : ZMod ℓ) = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod ℓ) := by rw [hN]
    push_cast at hN'
    rw [ZMod.natCast_self] at hN'
    have ha' : (a : ZMod ℓ) = -(b * r₀) := eq_neg_of_add_eq_zero_left hr₀
    rw [ha'] at hN'
    have h : (b : ZMod ℓ) ^ 2 * (r₀ ^ 2 + r₀ + 1) = 0 := by linear_combination -hN'
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hb0)
  have hcube : r₀ ^ 3 = 1 := by linear_combination (r₀ - 1) * hq
  have hne : r₀ ≠ 1 := by
    intro h1
    rw [h1] at hq
    have h3' : ((3 : ℕ) : ZMod ℓ) = 0 := by
      push_cast
      linear_combination hq
    rw [ZMod.natCast_eq_zero_iff] at h3'
    have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp h3'
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (orderOf_eq_prime hcube hne) ▸ IsPrimitiveRoot.orderOf r₀

private lemma chi_eq_one_iff {a b : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hN : (ℓ : ℤ) = a ^ 2 - a * b + b ^ 2) {r₀ : ZMod ℓ}
    (hr₀ : (a : ZMod ℓ) + b * r₀ = 0) {χ : ZMod ℓ → ℂ} (hχ : ∀ t : ZMod ℓ, t ≠ 0 → ∃ k : ℕ,
      χ t = Complex.exp (2 * Real.pi * Complex.I / 3) ^ k ∧ t ^ ((ℓ - 1) / 3) = r₀ ^ k)
    {t : ZMod ℓ} (ht : t ≠ 0) : χ t = 1 ↔ t ^ ((ℓ - 1) / 3) = 1 := by
  obtain ⟨k, hk, hk'⟩ := hχ t ht
  have hρ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 := by
    simpa using Complex.isPrimitiveRoot_exp 3 (by norm_num)
  rw [hk, hk', hρ.pow_eq_one_iff_dvd, (r0_isPrimitiveRoot ha hb hℓ hN hr₀).pow_eq_one_iff_dvd]

private lemma card_cubes {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : ℓ % 3 = 1) :
    ((Finset.Ioo 0 ℓ).filter (fun r : ℕ => (r : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1)).card =
      (ℓ - 1) / 3 := by
  have := Fact.mk hℓ
  have hℓ2 := hℓ.two_le
  have hm : 0 < (ℓ - 1) / 3 := by
    have : ℓ ≠ 4 := by
      rintro rfl
      exact absurd hℓ (by decide)
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod ℓ)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  have hprim : IsPrimitiveRoot (g : ZMod ℓ) (ℓ - 1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (hg ▸ IsPrimitiveRoot.orderOf g)
  have hm' : IsPrimitiveRoot ((g : ZMod ℓ) ^ 3) ((ℓ - 1) / 3) :=
    hprim.pow_of_dvd (by norm_num) (by omega)
  have himage : ((Finset.Ioo 0 ℓ).filter
      (fun r : ℕ => (r : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1)).image (fun r : ℕ => (r : ZMod ℓ)) =
      Polynomial.nthRootsFinset ((ℓ - 1) / 3) (1 : ZMod ℓ) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ioo,
      Polynomial.mem_nthRootsFinset hm]
    constructor
    · rintro ⟨r, ⟨_, hr⟩, rfl⟩
      exact hr
    · intro hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [zero_pow hm.ne'] at hx
        exact zero_ne_one hx
      refine ⟨x.val, ⟨⟨?_, ZMod.val_lt x⟩, by simpa using hx⟩, ZMod.natCast_zmod_val x⟩
      exact Nat.pos_of_ne_zero ((ZMod.val_ne_zero x).mpr hx0)
  conv_rhs => rw [← hm'.card_nthRootsFinset, ← himage]
  refine (Finset.card_image_of_injOn ?_).symm
  intro r hr s hs hrs
  simp only [Finset.coe_filter, Finset.mem_Ioo, Set.mem_ofPred_eq] at hr hs
  have := congrArg ZMod.val hrs
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hr.1.2, Nat.mod_eq_of_lt hs.1.2] at this
  exact this

private lemma prod_cubes_sq {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (∏ r ∈ (Finset.Ioo 0 ℓ).filter (fun r : ℕ => (r : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1),
      (r : ZMod ℓ)) ^ 2 = 1 := by
  have := Fact.mk hℓ
  set S := (Finset.Ioo 0 ℓ).filter (fun r : ℕ => (r : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1) with hS
  have hne : ∀ r ∈ S, (r : ZMod ℓ) ≠ 0 := by
    intro r hr
    obtain ⟨h0, hl⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hr).1
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt h0 hl
  have hinvS : ∀ r ∈ S, ((r : ZMod ℓ)⁻¹).val ∈ S := by
    intro r hr
    have hr0 := hne r hr
    rw [hS, Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (inv_ne_zero hr0)), ZMod.val_lt _⟩, ?_⟩
    rw [ZMod.natCast_zmod_val, inv_pow, (Finset.mem_filter.mp hr).2, inv_one]
  have hval : ∀ r ∈ S, (r : ZMod ℓ).val = r := by
    intro r hr
    exact ZMod.val_cast_of_lt (Finset.mem_Ioo.mp (Finset.mem_filter.mp hr).1).2
  have hinv : ∏ r ∈ S, (r : ZMod ℓ) = ∏ r ∈ S, (r : ZMod ℓ)⁻¹ := by
    apply Finset.prod_nbij' (fun r : ℕ => ((r : ZMod ℓ)⁻¹).val)
      (fun r : ℕ => ((r : ZMod ℓ)⁻¹).val)
      hinvS hinvS
    · intro r hr
      simp only [ZMod.natCast_zmod_val, inv_inv]
      exact hval r hr
    · intro r hr
      simp only [ZMod.natCast_zmod_val, inv_inv]
      exact hval r hr
    · intro r hr
      simp
  rw [sq]
  nth_rewrite 2 [hinv]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun r hr => mul_inv_cancel₀ (hne r hr)

/-! ### Division values -/

/-- A small integer is not divisible by `ℓ`. -/
private lemma ndvd_of_mod {ℓ : ℕ} {x : ℤ} (c : ℤ) (h0 : 0 < x - c * ℓ) (h1 : x - c * ℓ < ℓ) :
    ¬ (ℓ : ℤ) ∣ x := by
  intro h
  have h' : (ℓ : ℤ) ∣ x - c * ℓ := dvd_sub h (dvd_mul_left _ _)
  exact absurd (Int.le_of_dvd h0 h') (not_le.mpr h1)

/-- At a division point `m/λ` with `ℓ ∤ m`, the point `ϖ m/λ` is off the lattice, `9 ± ℘'` do
not vanish there and neither does `℘`. -/
private lemma divPoint_facts {L : PeriodPair} {ϖ : ℝ}
    (hϖ : ϖ = ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(2 / 3) : ℝ))
    (hω₁ : L.ω₁ = ϖ) (hω₂ : L.ω₂ = ϖ * ρ₀) {a b : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hN : (ℓ : ℤ) = a ^ 2 - a * b + b ^ 2) {m : ℤ}
    (hm : ¬ (ℓ : ℤ) ∣ m) :
    (ϖ : ℂ) * (m / ((a : ℂ) + b * ρ₀)) ∉ L.lattice ∧
      9 + L.derivWeierstrassP (ϖ * (m / ((a : ℂ) + b * ρ₀))) ≠ 0 ∧
      9 - L.derivWeierstrassP (ϖ * (m / ((a : ℂ) + b * ρ₀))) ≠ 0 ∧
      L.weierstrassP (ϖ * (m / ((a : ℂ) + b * ρ₀))) ≠ 0 := by
  have hϖ0 : ϖ ≠ 0 := (period_pos hϖ).ne'
  have hz : (ϖ : ℂ) * (m / ((a : ℂ) + b * ρ₀)) ∉ L.lattice :=
    (divPoint_mem_iff hϖ0 hω₁ hω₂ hℓ hN m).not.mpr hm
  have h3 : ¬ (ℓ : ℤ) ∣ 3 * m := by
    intro h
    rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd h with h | h
    · have h' : ℓ ∣ 3 := by exact_mod_cast h
      have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp h'
      have := ell_mod_three ha hb hN
      omega
    · exact hm h
  have h3z : 3 * ((ϖ : ℂ) * (m / ((a : ℂ) + b * ρ₀))) ∉ L.lattice := by
    have e : 3 * ((ϖ : ℂ) * (m / ((a : ℂ) + b * ρ₀))) =
        (ϖ : ℂ) * (((3 * m : ℤ) : ℂ) / ((a : ℂ) + b * ρ₀)) := by
      push_cast
      ring
    rw [e]
    exact (divPoint_mem_iff hϖ0 hω₁ hω₂ hℓ hN _).not.mpr h3
  exact ⟨hz, (eis_facts hϖ hω₁ hω₂).2.2 _ hz h3z⟩

section
open Polynomial

/-- Tripling sends both the open unit disc and the exterior of the closed unit disc
into the open unit disc, in the coordinate `φ³`. -/
private lemma triple_lt_one (V : ValuationSubring ℂ) {t w : ℂ}
    (h : w * aeval t triQ ^ 3 = t * (1 - t) * aeval t triP ^ 3)
    (ht : V.valuation t ≠ 1) : V.valuation w < 1 := by
  have small (x : ℂ) (hx : V.valuation x < 1) (q p : ℤ[X]) (hq : q.eval 0 = 1)
      (he : w * aeval x q ^ 3 = x * aeval x p) : V.valuation w < 1 := by
    have bound (f : ℤ[X]) : V.valuation (aeval x f) ≤ 1 := by
      rw [V.valuation_le_one_iff, aeval_eq_sum_range]
      exact V.toSubring.sum_mem fun i _ => V.toSubring.zsmul_mem
        (V.pow_mem ((V.valuation_le_one_iff x).mp hx.le) _) _
    obtain ⟨b, hb⟩ : X ∣ q - 1 := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      simp [hq]
    have eq : aeval x q = 1 + x * aeval x b := by
      rw [show q = 1 + X * b by linear_combination hb, map_add, map_one, map_mul, aeval_X]
    have hv : V.valuation (aeval x q) = 1 := by
      rw [eq]
      apply V.valuation.map_one_add_of_lt
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (bound b)).trans_lt hx
    have e := congrArg V.valuation he
    rw [map_mul, map_pow, hv, one_pow, mul_one, map_mul] at e
    exact e ▸ (mul_le_of_le_one_right zero_le (bound p)).trans_lt hx
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · apply small t hlt triQ ((1 - X) * triP ^ 3) (by simp [triQ])
    simpa only [map_mul, map_sub, map_pow, map_one, aeval_X, mul_assoc] using h
  · have ht0 : t ≠ 0 := by rintro rfl; simp at hgt
    have hinv : V.valuation t⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
    apply small t⁻¹ hinv triS ((X - 1) * triP ^ 3) (by simp [triS])
    have revQ : aeval t⁻¹ triS = aeval t triQ / t ^ 5 := by
      simp only [triQ, triS, map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, aeval_X]
      field_simp
      ring
    have revP : aeval t⁻¹ triP = aeval t triP / t ^ 4 := by
      simp only [triP, map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, aeval_X]
      field_simp
      ring
    rw [revQ, map_mul, map_sub, aeval_X, map_one, map_pow, revP, div_pow, ← mul_div_assoc, h]
    field_simp

/-- Division values are integral: their orbits under tripling are periodic. -/
private lemma divisionValue_integral {L : PeriodPair} {ϖ : ℝ}
    (hϖ : ϖ = ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(2 / 3) : ℝ))
    (hω₁ : L.ω₁ = ϖ) (hω₂ : L.ω₂ = ϖ * ρ₀) {a b : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hN : (ℓ : ℤ) = a ^ 2 - a * b + b ^ 2) {m : ℤ}
    (hm : ¬ (ℓ : ℤ) ∣ m) : IsIntegral ℤ (eisPhi L ϖ (m / (a + b * ρ₀))) := by
  have := Fact.mk hℓ
  have hϖ0 := (period_pos hϖ).ne'
  have h3 := ell_mod_three ha hb hN
  have hℓ2 := hℓ.two_le
  have h2z : (2 : ZMod ℓ) ≠ 0 := by
    have h := ndvd_of_mod (ℓ := ℓ) (x := 2) 0 (by omega) (by omega)
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd 2 ℓ).not.mpr h
  have h3z : (3 : ZMod ℓ) ≠ 0 := by
    have h := ndvd_of_mod (ℓ := ℓ) (x := 3) 0 (by omega) (by omega)
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd 3 ℓ).not.mpr h
  have hmz := (ZMod.intCast_zmod_eq_zero_iff_dvd m ℓ).not.mpr hm
  let lam : ℂ := (a : ℂ) + b * ρ₀
  let u (i : ℕ) := (3 : ℂ) ^ i * m / lam
  let t (i : ℕ) := eisPhi L ϖ (u i) ^ 3
  have ht (i : ℕ) : t (i + 1) * aeval (t i) triQ ^ 3 =
      t i * (1 - t i) * aeval (t i) triP ^ 3 := by
    obtain ⟨hg₂, hcurve, -⟩ := eis_facts hϖ hω₁ hω₂
    have dp (j : ℤ) (hj : (j : ZMod ℓ) ≠ 0) := divPoint_facts hϖ hω₁ hω₂ ha hb hℓ hN
      ((ZMod.intCast_zmod_eq_zero_iff_dvd j ℓ).not.mp hj)
    have g1 := dp (3 ^ i * m) (by push_cast; exact mul_ne_zero (pow_ne_zero _ h3z) hmz)
    have g2 := dp (2 * (3 ^ i * m)) (by
      push_cast
      exact mul_ne_zero h2z (mul_ne_zero (pow_ne_zero _ h3z) hmz))
    have g3 := dp (3 * (3 ^ i * m)) (by
      push_cast
      exact mul_ne_zero h3z (mul_ne_zero (pow_ne_zero _ h3z) hmz))
    push_cast at g1 g2 g3
    rw [mul_div_assoc] at g2 g3
    have he := (eis_triple hg₂ hcurve hϖ0 g1.1 g2.1 g3.1 g1.2.1 g1.2.2.1 g2.2.1 g3.2.1).1
    have hd : eisPhi L ϖ (u (i + 1)) * aeval (t i) triQ =
        eisPhi L ϖ (u i) * eisPsi L ϖ (u i) * aeval (t i) triP := by
      rw [show u (i + 1) = 3 * u i by simp only [u, pow_succ']; ring]
      simp only [triP, triQ, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, aeval_X, t]
      convert he using 1
      ring
    have hf : t i + eisPsi L ϖ (u i) ^ 3 = 1 := fermat_of_curve _ _ (hcurve _ g1.1) g1.2.1
    change eisPhi L ϖ (u (i + 1)) ^ 3 * _ = _
    rw [← mul_pow, hd, mul_pow, mul_pow, show 1 - t i = eisPsi L ϖ (u i) ^ 3 by
      linear_combination -hf]
  have hper : t (ℓ - 1) = t 0 := by
    have hd : (ℓ : ℤ) ∣ 3 ^ (ℓ - 1) * m - m := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.pow_card_sub_one_eq_one h3z, one_mul, sub_self]
    have hp := (eisPhi_add_lattice ((divPoint_mem_iff hϖ0 hω₁ hω₂ hℓ hN _).mpr hd) (u 0)).1
    have e : u 0 + (((3 ^ (ℓ - 1) * m - m : ℤ) : ℂ) / lam) = u (ℓ - 1) := by
      simp only [u]
      push_cast
      ring
    rw [e] at hp
    exact congrArg (· ^ 3) hp
  suffices IsIntegral ℤ (t 0) by
    apply IsIntegral.of_pow (n := 3) (by norm_num)
    simpa [t, u, lam] using this
  change t 0 ∈ (integralClosure ℤ ℂ).toSubring
  by_contra h
  obtain ⟨V, -, hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn h
  rw [← V.valuation_le_one_iff, not_le] at hV
  have small (i : ℕ) : V.valuation (t (i + 1)) < 1 := by
    induction i with
    | zero => exact triple_lt_one V (ht 0) hV.ne'
    | succ i ih => exact triple_lt_one V (ht (i + 1)) ih.ne
  have hlast := small (ℓ - 2)
  rw [show ℓ - 2 + 1 = ℓ - 1 by omega, hper] at hlast
  exact hlast.not_ge hV.le

/-- A removable singularity of a rational function over `K` at a point of `K` has value
in `K`, even if the given denominator vanishes there. -/
private lemma rational_limit_mem (K : IntermediateField ℚ ℂ) {u : ℂ} (x : K)
    {f g d : ℂ → ℂ} (hf : Tendsto f (𝓝[≠] u) (𝓝[≠] (x : ℂ)))
    (hg : ContinuousAt g u) (hd : ContinuousAt d u) (hd0 : d u ≠ 0) (hdK : d u ∈ K)
    (p q : K[X]) (hq : q ≠ 0)
    (he : ∀ᶠ z in 𝓝[≠] u, g z * aeval (f z) q = d z * aeval (f z) p) : g u ∈ K := by
  have ev (r : K[X]) : Tendsto (fun z => aeval (f z) r) (𝓝[≠] u) (𝓝 ((r.eval x : K) : ℂ)) := by
    have er : aeval (x : ℂ) r = ((r.eval x : K) : ℂ) := by
      change aeval (algebraMap K ℂ x) r = algebraMap K ℂ _
      rw [aeval_algebraMap_apply, coe_aeval_eq_eval]
    rw [← er]
    exact (Polynomial.continuous_aeval r).continuousAt.tendsto.comp
      (hf.mono_right nhdsWithin_le_nhds)
  induction hn : q.natDegree using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    have hlim : g u * ((q.eval x : K) : ℂ) = d u * ((p.eval x : K) : ℂ) :=
      tendsto_nhds_unique_of_eventuallyEq ((hg.tendsto.mono_left nhdsWithin_le_nhds).mul (ev q))
        ((hd.tendsto.mono_left nhdsWithin_le_nhds).mul (ev p)) he
    by_cases hqx : q.eval x = 0
    · have hpx : p.eval x = 0 := by
        rw [hqx, IntermediateField.coe_zero, mul_zero] at hlim
        exact Subtype.ext ((mul_eq_zero.mp hlim.symm).resolve_left hd0)
      obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from hpx)
      obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr (show q.IsRoot x from hqx)
      have hr0 : r ≠ 0 := by intro e; simp [e, hr] at hq
      have hdeg : r.natDegree < n := by
        rw [← hn, hr, natDegree_mul (X_sub_C_ne_zero _) hr0, natDegree_X_sub_C]
        omega
      refine ih _ hdeg s r hr0 ?_ rfl
      have hne : ∀ᶠ z in 𝓝[≠] u, f z ≠ (x : ℂ) := hf.eventually self_mem_nhdsWithin
      filter_upwards [he, hne] with z hz hz'
      rw [hr, hs, map_mul, map_mul, map_sub, aeval_X, aeval_C, mul_left_comm,
        mul_left_comm (d z)] at hz
      exact mul_left_cancel₀ (sub_ne_zero.mpr hz') hz
    · have hq0 : ((q.eval x : K) : ℂ) ≠ 0 := fun e => hqx (Subtype.ext e)
      rw [(eq_div_iff hq0).mpr hlim]
      exact IntermediateField.div_mem _ (IntermediateField.mul_mem _ hdK (p.eval x).2) (q.eval x).2

/-- `φ` takes its limiting value zero at each lattice point. -/
private lemma eisPhi_at_period {L : PeriodPair} {ϖ : ℝ} {u : ℂ} (hu : (ϖ : ℂ) * u ∈ L.lattice) :
    ContinuousAt (eisPhi L ϖ) u ∧ eisPhi L ϖ u = 0 := by
  let f (z : ℂ) := 6 * (z ^ 3 * L.weierstrassPExcept 0 z + z) /
    (z ^ 3 * (9 + L.derivWeierstrassPExcept 0 z) - 2)
  have hf : ContinuousAt f 0 := by
    have hP := (L.hasFPowerSeriesAt_weierstrassPExcept 0).continuousAt
    have hD := (L.hasFPowerSeriesAt_derivWeierstrassPExcept 0).continuousAt
    exact (continuousAt_const.mul (((continuousAt_id.pow 3).mul hP).add continuousAt_id)).div
      (((continuousAt_id.pow 3).mul (continuousAt_const.add hD)).sub continuousAt_const) (by simp)
  have he : eisPhi L ϖ = fun v => f (ϖ * (v - u)) := by
    funext v
    have h := (eisPhi_add_lattice hu (v - u)).1
    rw [sub_add_cancel] at h
    rw [h, eisPhi, ← L.weierstrassPExcept_add 0, ← L.derivWeierstrassPExcept_sub 0]
    simp only [Submodule.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, f]
    set z : ℂ := ϖ * (v - u)
    by_cases hz : z = 0
    · simp [hz]
    rw [← mul_div_mul_left _ _ (pow_ne_zero 3 hz)]
    congr 1 <;> field_simp
    ring
  rw [he]
  exact ⟨hf.comp_of_eq (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
    (by simp), by simp [f]⟩

/-- The constant coefficients record the linear term of multiplication. -/
private lemma mulPoly_initial (k : ℕ) :
    (mulPoly k).1.eval 0 = 1 + 3 * k ∧ (mulPoly k).2.2.eval 0 = 1 := by
  induction k with
  | zero => simp [mulPoly]
  | succ k ih =>
    simp [mulPoly, triP, triQ, triS, ih.1, ih.2, mulPoly_eval_zero]
    ring

-- Multiplication in the field generated by the chosen division value and ρ.
private lemma divisionValue_multiple_aux {L : PeriodPair} {ϖ : ℝ}
    (hϖ : ϖ = ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(2 / 3) : ℝ))
    (hω₁ : L.ω₁ = ϖ) (hω₂ : L.ω₂ = ϖ * ρ₀) {a b : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hN : (ℓ : ℤ) = a ^ 2 - a * b + b ^ 2) {m : ℤ}
    (hm : ¬ (ℓ : ℤ) ∣ m) (n : ℕ) (hn : n % 3 = 1) :
    let u₀ := (m : ℂ) / ((a : ℂ) + b * ρ₀)
    let Λ := eisPhi L ϖ u₀
    ∃ z ∈ intK {ρ₀, Λ}, eisPhi L ϖ (n * u₀) = Λ * (n + Λ * z) := by
  intro u₀ Λ
  obtain ⟨k, rfl⟩ : ∃ k, n = 1 + 3 * k := ⟨n / 3, by omega⟩
  let n := 1 + 3 * k
  have hϖ0 := (period_pos hϖ).ne'
  have hϖ0' := ofReal_ne_zero.mpr hϖ0
  obtain ⟨hg₂, hcurve, hnp⟩ := eis_facts hϖ hω₁ hω₂
  obtain ⟨hz1, h91, h91', hp1⟩ := divPoint_facts hϖ hω₁ hω₂ ha hb hℓ hN hm
  have hΛ0 : Λ ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hp1) h91
  let ψ₀ := (-9 + L.derivWeierstrassP (ϖ * u₀)) / (9 + L.derivWeierstrassP (ϖ * u₀))
  have hψ : ψ₀ ≠ 0 := div_ne_zero (fun h => h91' (by linear_combination -h)) h91
  have hd : HasDerivAt (eisPhi L ϖ) (-3 * ϖ * ψ₀ ^ 2) u₀ :=
    ((eisensteinPhiPsi_properties L ϖ hϖ hω₁ hω₂).1 u₀ hz1 h91).2.2.2.2.1
  have c1 : ContinuousAt (eisPhi L ϖ) u₀ := hd.continuousAt
  let x := eisPhi L ϖ (n * u₀)
  obtain ⟨c, hxI⟩ : ContinuousAt (eisPhi L ϖ) (n * u₀) ∧ IsIntegral ℤ x := by
    have e : (((n : ℤ) * m : ℤ) : ℂ) / (a + b * ρ₀) = (n : ℂ) * u₀ := by
      simp only [u₀, Int.cast_mul, Int.cast_natCast, mul_div_assoc]
    by_cases hnm : (ℓ : ℤ) ∣ (n : ℤ) * m
    · have hu := (divPoint_mem_iff hϖ0 hω₁ hω₂ hℓ hN _).mpr hnm
      rw [e] at hu
      have h := eisPhi_at_period hu
      exact ⟨h.1, by rw [show x = 0 from h.2]; exact isIntegral_zero⟩
    · obtain ⟨hz, h9, -⟩ := divPoint_facts hϖ hω₁ hω₂ ha hb hℓ hN hnm
      have hi := divisionValue_integral hϖ hω₁ hω₂ ha hb hℓ hN hnm
      rw [e] at hz h9 hi
      exact ⟨(eisPhi_continuousAt hz h9).1, hi⟩
  have cn : ContinuousAt (fun u => eisPhi L ϖ ((n : ℂ) * u)) u₀ :=
    c.comp_of_eq (continuous_const.mul continuous_id).continuousAt rfl
  -- Use the multiplication identity away from all poles first.
  have hev : ∀ᶠ u in 𝓝[≠] u₀, ∀ i : ℕ, 1 ≤ i → i ≤ n →
      (ϖ : ℂ) * (i * u) ∉ L.lattice ∧ 3 * ((ϖ : ℂ) * (i * u)) ∉ L.lattice := by
    have hfin : ∀ᶠ u in 𝓝[≠] u₀, ∀ i ∈ Finset.Icc 1 n,
        (ϖ : ℂ) * (i * u) ∉ L.lattice ∧ 3 * ((ϖ : ℂ) * (i * u)) ∉ L.lattice := by
      rw [Filter.eventually_all_finset]
      intro i hi
      have hi0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := Finset.mem_Icc.mp hi; omega)
      filter_upwards [eventually_notMem_affine L (α := ϖ * i) (β := 0) (mul_ne_zero hϖ0' hi0) u₀,
        eventually_notMem_affine L (α := 3 * (ϖ * i)) (β := 0)
          (mul_ne_zero three_ne_zero (mul_ne_zero hϖ0' hi0)) u₀] with u h1 h2
      constructor
      · convert h1 using 2; ring
      · convert h2 using 2; ring
    filter_upwards [hfin] with u hu i hi1 hi2
    exact hu i (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)
  have key : ∀ᶠ u in 𝓝[≠] u₀, eisPhi L ϖ ((n : ℂ) * u) *
      Polynomial.aeval (eisPhi L ϖ u ^ 3) (mulPoly k).2.1 =
        eisPhi L ϖ u * Polynomial.aeval (eisPhi L ϖ u ^ 3) (mulPoly k).1 := by
    filter_upwards [hev] with u hu
    exact (eis_mul hg₂ hcurve hnp hϖ0 k hu).1
  let K := IntermediateField.adjoin ℚ ({ρ₀, Λ} : Set ℂ)
  have hΛK : Λ ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
  have hxK : x ∈ K := by
    have ht : Tendsto (fun u => eisPhi L ϖ u ^ 3) (𝓝[≠] u₀) (𝓝[≠] (Λ ^ 3)) := by
      apply (hd.pow 3).tendsto_nhdsNE
      change (3 : ℂ) * Λ ^ (3 - 1 : ℕ) * (-3 * ϖ * ψ₀ ^ 2) ≠ 0
      exact mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero _ hΛ0))
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr three_ne_zero) hϖ0') (pow_ne_zero _ hψ))
    apply rational_limit_mem K ⟨Λ ^ 3, pow_mem hΛK _⟩ ht cn c1 hΛ0 hΛK
      ((mulPoly k).1.map (algebraMap ℤ K)) ((mulPoly k).2.1.map (algebraMap ℤ K))
    · intro e
      have he := congrArg (aeval (0 : ℂ)) e
      rw [aeval_map_algebraMap, map_zero] at he
      have h' := aeval_algebraMap_apply ℂ (0 : ℤ) (mulPoly k).2.1
      rw [map_zero, coe_aeval_eq_eval, mulPoly_eval_zero, map_one] at h'
      exact one_ne_zero (h'.symm.trans he)
    · simpa only [aeval_map_algebraMap] using key
  let T := intK {ρ₀, Λ}
  have hΛT : Λ ∈ T := mem_intK.mpr ⟨divisionValue_integral hϖ hω₁ hω₂ ha hb hℓ hN hm, hΛK⟩
  have hxT : x ∈ T := mem_intK.mpr ⟨hxI, hxK⟩
  have expansion (p : ℤ[X]) : ∃ y ∈ T, aeval (Λ ^ 3) p = (p.eval 0 : ℤ) + Λ ^ 3 * y := by
    obtain ⟨q, hq⟩ : X ∣ p - C (p.eval 0) := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      simp
    refine ⟨aeval (Λ ^ 3) q, ?_, ?_⟩
    · rw [aeval_eq_sum_range]
      exact T.sum_mem fun i _ => T.zsmul_mem (T.pow_mem (T.pow_mem hΛT 3) _) _
    · have h := congrArg (aeval (Λ ^ 3)) hq
      rw [map_sub, aeval_C, map_mul, aeval_X, algebraMap_int_eq] at h
      linear_combination h
  obtain ⟨A, hA, eA⟩ := expansion (mulPoly k).1
  obtain ⟨B, hB, eB⟩ := expansion (mulPoly k).2.1
  rw [(mulPoly_initial k).1] at eA
  rw [mulPoly_eval_zero] at eB
  push_cast at eA eB
  have cA : ContinuousAt (fun u => Polynomial.aeval (eisPhi L ϖ u ^ 3) (mulPoly k).1) u₀ :=
    (Polynomial.continuous_aeval _).continuousAt.comp_of_eq (c1.pow 3) rfl
  have cB : ContinuousAt (fun u => Polynomial.aeval (eisPhi L ϖ u ^ 3) (mulPoly k).2.1) u₀ :=
    (Polynomial.continuous_aeval _).continuousAt.comp_of_eq (c1.pow 3) rfl
  have hlim := tendsto_nhds_unique_of_eventuallyEq
    ((cn.mul cB).tendsto.mono_left nhdsWithin_le_nhds) ((c1.mul cA).tendsto.mono_left
      nhdsWithin_le_nhds) key
  change x * aeval (Λ ^ 3) (mulPoly k).2.1 = Λ * aeval (Λ ^ 3) (mulPoly k).1 at hlim
  rw [eA, eB] at hlim
  refine ⟨Λ * (Λ * A - x * B), T.mul_mem hΛT (T.sub_mem (T.mul_mem hΛT hA) (T.mul_mem hxT hB)), ?_⟩
  change x = Λ * (((1 + 3 * k : ℕ) : ℂ) + Λ * _)
  push_cast
  linear_combination hlim

/-- Multiplication by `n ≡ 1 (mod 3)` at any nonzero division point, including when `ℓ ∣ n`. -/
public lemma divisionValue_multiple {L : PeriodPair} {ϖ : ℝ}
    (hϖ : ϖ = ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(2 / 3) : ℝ))
    (hω₁ : L.ω₁ = ϖ) (hω₂ : L.ω₂ = ϖ * ρ₀) {a b : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hN : (ℓ : ℤ) = a ^ 2 - a * b + b ^ 2) {m : ℤ}
    (hm : ¬ (ℓ : ℤ) ∣ m) (n : ℕ) (hn : n % 3 = 1) :
    let lam := (a : ℂ) + b * ρ₀
    let φ : ℂ → ℂ := fun u => 6 * L.weierstrassP (ϖ * u) / (9 + L.derivWeierstrassP (ϖ * u))
    let u₀ := (m : ℂ) / lam
    ∃ z : ℂ, IsIntegral ℤ z ∧ φ (n * u₀) = φ u₀ * (n + φ u₀ * z) := by
  obtain ⟨z, hz, he⟩ := divisionValue_multiple_aux hϖ hω₁ hω₂ ha hb hℓ hN hm n hn
  exact ⟨z, (mem_intK.mp hz).1, he⟩

/-- Integral congruences at the division points. -/
public lemma divisionValue_data {L : PeriodPair} {ϖ : ℝ}
    (hϖ : ϖ = ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(2 / 3) : ℝ))
    (hω₁ : L.ω₁ = ϖ) (hω₂ : L.ω₂ = ϖ * ρ₀) {a b : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hN : (ℓ : ℤ) = a ^ 2 - a * b + b ^ 2) :
    let lam := (a : ℂ) + b * ρ₀
    let φ : ℂ → ℂ := fun u => 6 * L.weierstrassP (ϖ * u) / (9 + L.derivWeierstrassP (ϖ * u))
    let Λ := φ (1 / lam)
    let T := (integralClosure ℤ ℂ).toSubring ⊓
      (IntermediateField.adjoin ℚ ({ρ₀, Λ} : Set ℂ)).toSubalgebra.toSubring
    Λ ∈ T ∧ (∃ w ∈ T, (ℓ : ℂ) = Λ * w) ∧
      ∀ r : ℕ, ∃ y ∈ T, φ (r / lam) = Λ * (r + Λ * y) := by
  intro lam φ Λ T
  have h3 := ell_mod_three ha hb hN
  have hϖ0 := (period_pos hϖ).ne'
  have h1 : ¬ (ℓ : ℤ) ∣ 1 := ndvd_of_mod 0 (by omega) (by have := hℓ.two_le; omega)
  have hΛ0 : Λ ≠ 0 := by
    obtain ⟨-, h9, -, hp⟩ := divPoint_facts hϖ hω₁ hω₂ ha hb hℓ hN h1
    simp only [Int.cast_one] at hp h9
    exact div_ne_zero (mul_ne_zero (by norm_num) hp) h9
  have hΛT : Λ ∈ T := by
    refine mem_intK.mpr ⟨?_, IntermediateField.subset_adjoin _ _ (by simp)⟩
    change IsIntegral ℤ (eisPhi L ϖ (1 / lam))
    simpa only [Int.cast_one] using divisionValue_integral hϖ hω₁ hω₂ ha hb hℓ hN h1
  have mul (n : ℕ) (hn : n % 3 = 1) :
      ∃ z ∈ T, eisPhi L ϖ (n * (1 / lam)) = Λ * (n + Λ * z) := by
    have h := divisionValue_multiple_aux hϖ hω₁ hω₂ ha hb hℓ hN h1 n hn
    simp only [Int.cast_one] at h
    exact h
  obtain ⟨w, hw, he⟩ := mul ℓ h3
  have hp := (divPoint_mem_iff hϖ0 hω₁ hω₂ hℓ hN ℓ).mpr (dvd_refl _)
  rw [Int.cast_natCast, ← mul_one_div] at hp
  rw [(eisPhi_at_period hp).2] at he
  have hw' : (ℓ : ℂ) = Λ * -w := by
    linear_combination (mul_eq_zero.mp he.symm).resolve_left hΛ0
  refine ⟨hΛT, ⟨-w, T.neg_mem hw, hw'⟩, ?_⟩
  intro r
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (r + j * ℓ) % 3 = 1 := by
    rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with h | h | h
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
    · exact ⟨2, by omega⟩
  obtain ⟨z, hz, h⟩ := mul (r + j * ℓ) hj
  have e : ((r + j * ℓ : ℕ) : ℂ) * (1 / lam) = r / lam + ((j * ℓ : ℤ) : ℂ) / lam := by
    push_cast
    ring
  rw [e, (eisPhi_add_lattice ((divPoint_mem_iff hϖ0 hω₁ hω₂ hℓ hN _).mpr
    (dvd_mul_left _ _)) _).1] at h
  refine ⟨j * -w + z, T.add_mem (T.mul_mem (natCast_mem T _) (T.neg_mem hw)) hz, ?_⟩
  change eisPhi L ϖ (r / lam) = _
  rw [h]
  push_cast
  linear_combination Λ * (j : ℂ) * hw'

end

/-- A product of elements `c i + Λ * y i` with `y i` in a subring `T` and `Λ ∈ T` is
`∏ c i + Λ * z` with `z ∈ T`. -/
private lemma prod_add_mul_mem (T : Subring ℂ) {Λ : ℂ} (hΛ : Λ ∈ T) (s : Finset ℕ)
    (c : ℕ → ℂ) (hc : ∀ i ∈ s, c i ∈ T) (y : ℕ → ℂ) (hy : ∀ i ∈ s, y i ∈ T) :
    ∃ z ∈ T, ∏ i ∈ s, (c i + Λ * y i) = ∏ i ∈ s, c i + Λ * z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, T.zero_mem, by simp⟩
  | insert i s hi ih =>
    obtain ⟨z, hz, hzs⟩ := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
      (fun j hj => hy j (Finset.mem_insert_of_mem hj))
    have hci := hc i (Finset.mem_insert_self i s)
    have hyi := hy i (Finset.mem_insert_self i s)
    have hP : ∏ j ∈ s, c j ∈ T := T.prod_mem fun j hj => hc j (Finset.mem_insert_of_mem hj)
    refine ⟨c i * z + y i * ∏ j ∈ s, c j + Λ * y i * z,
      T.add_mem (T.add_mem (T.mul_mem hci hz) (T.mul_mem hyi hP))
        (T.mul_mem (T.mul_mem hΛ hyi) hz), ?_⟩
    rw [Finset.prod_insert hi, Finset.prod_insert hi, hzs]
    ring

end Helpers

/-- **Congruence for the square of $\tilde\lambda$.** Let $\rho = e^{2\pi i/3}$, let
$\varpi_1 = \int_0^1 (1 - t^3)^{-2/3}\,dt$, let $\wp$ be the Weierstrass function of the lattice
spanned by $\varpi_1$ and $\varpi_1\rho$, and put
$\varphi(u) = 6\wp(\varpi_1 u)/(9 + \wp'(\varpi_1 u))$. Let $a, b$ be integers with $a \equiv 1$ and
$b \equiv 0 \pmod 3$ such that $\ell = a^2 - ab + b^2$ is prime, and put $\lambda = a + b\rho$.
Let $r_0 \in \mathbb{Z}/\ell$ satisfy $a + b r_0 = 0$, and let
$\chi : \mathbb{Z}/\ell \to \mathbb{C}$ be such that for every $t \ne 0$ there is
$j \in \mathbb{N}$ with $\chi(t) = \rho^j$ and $t^{(\ell-1)/3} = r_0^j$. Put
$\Lambda = \varphi(1/\lambda)$ and $\tilde\lambda = \prod \varphi(r/\lambda)$, the product
over the integers $0 < r < \ell$ with $\chi(r) = 1$. Then
$\tilde\lambda^2 - \Lambda^{2(\ell-1)/3} = \Lambda^{2(\ell-1)/3 + 1} x$ for some algebraic
integer $x$ in the subfield $\mathbb{Q}(\rho, \Lambda)$ of $\mathbb{C}$.

Here $\lambda\bar\lambda = \ell$, $\rho \mapsto r_0$ identifies $\mathbb{Z}[\rho]/(\lambda)$ with
$\mathbb{Z}/\ell$, and $\chi$ is the cubic residue character modulo $\lambda$. The statement is
the congruence $\tilde\lambda^2 \equiv \Lambda^{2(\ell-1)/3}$ modulo $\Lambda^{2(\ell-1)/3 + 1}$
in the ring of integers of $\mathbb{Q}(\rho, \Lambda)$.

Source: Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 10 (`integers-2026-A112-lem-10`). -/
public theorem eisensteinLambdaTilde_sq_congr (L : PeriodPair) (ϖ : ℝ)
    (hϖ : ϖ = ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(2 / 3) : ℝ))
    (hω₁ : L.ω₁ = ϖ) (hω₂ : L.ω₂ = ϖ * Complex.exp (2 * Real.pi * Complex.I / 3))
    (a b : ℤ) (ha : a % 3 = 1) (hb : b % 3 = 0) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hN : (ℓ : ℤ) = a ^ 2 - a * b + b ^ 2) (r₀ : ZMod ℓ) (hr₀ : (a : ZMod ℓ) + b * r₀ = 0)
    (χ : ZMod ℓ → ℂ) (hχ : ∀ t : ZMod ℓ, t ≠ 0 → ∃ k : ℕ,
      χ t = Complex.exp (2 * Real.pi * Complex.I / 3) ^ k ∧ t ^ ((ℓ - 1) / 3) = r₀ ^ k) :
    let ρ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    let lam : ℂ := a + b * ρ
    let φ : ℂ → ℂ := fun u => 6 * L.weierstrassP (ϖ * u) / (9 + L.derivWeierstrassP (ϖ * u))
    let Λ : ℂ := φ (1 / lam)
    let lamTilde : ℂ :=
      ∏ r ∈ (Finset.Ioo 0 ℓ).filter (fun r : ℕ => χ (r : ZMod ℓ) = 1), φ ((r : ℂ) / lam)
    ∃ x : ℂ, IsIntegral ℤ x ∧ x ∈ IntermediateField.adjoin ℚ ({ρ, Λ} : Set ℂ) ∧
      lamTilde ^ 2 - Λ ^ (2 * (ℓ - 1) / 3) = Λ ^ (2 * (ℓ - 1) / 3 + 1) * x := by
  intro ρ lam φ Λ lamTilde
  -- The integral elements of `ℚ(ρ, Λ)` form a subring.
  set T := intK ({ρ, Λ} : Set ℂ)
  have h3 : ℓ % 3 = 1 := ell_mod_three ha hb hN
  -- The filter by `χ` is the filter by cubic residues.
  set S := (Finset.Ioo 0 ℓ).filter (fun r : ℕ => χ (r : ZMod ℓ) = 1) with hS
  have hS' : S = (Finset.Ioo 0 ℓ).filter (fun r : ℕ => (r : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1) := by
    rw [hS]
    apply Finset.filter_congr
    intro r hr
    have hr0 : (r : ZMod ℓ) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      obtain ⟨h0, hl⟩ := Finset.mem_Ioo.mp hr
      exact Nat.not_dvd_of_pos_of_lt h0 hl
    exact chi_eq_one_iff ha hb hℓ hN hr₀ hχ hr0
  have hcard : S.card = (ℓ - 1) / 3 := hS' ▸ card_cubes hℓ h3
  have hprod : (∏ r ∈ S, (r : ZMod ℓ)) ^ 2 = 1 := hS' ▸ prod_cubes_sq hℓ
  -- Integral data.
  obtain ⟨hΛT, ⟨w, hwT, hw⟩, hdiv⟩ := divisionValue_data hϖ hω₁ hω₂ ha hb hℓ hN
  change Λ ∈ T at hΛT
  choose y hyT hy using hdiv
  -- The product of the `r` is `±1` modulo `ℓ`.
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (∏ r ∈ S, (r : ℤ)) ^ 2 - 1 = ℓ * n := by
    have h : (((∏ r ∈ S, (r : ℤ)) ^ 2 - 1 : ℤ) : ZMod ℓ) = 0 := by
      push_cast
      rw [hprod, sub_self]
    obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp h
    exact ⟨n, hn⟩
  obtain ⟨z, hzT, hz⟩ := prod_add_mul_mem T hΛT S (fun r => (r : ℂ))
    (fun r _ => natCast_mem T r) y (fun r _ => hyT r)
  have hlamTilde : lamTilde = Λ ^ ((ℓ - 1) / 3) * ((∏ r ∈ S, (r : ℤ) : ℤ) + Λ * z) := by
    have : lamTilde = ∏ r ∈ S, (Λ * ((r : ℂ) + Λ * y r)) :=
      Finset.prod_congr rfl fun r _ => hy r
    rw [this, Finset.prod_mul_distrib, Finset.prod_const, hcard, hz]
    push_cast
    ring
  have hexp : 2 * (ℓ - 1) / 3 = 2 * ((ℓ - 1) / 3) := by omega
  have hx : w * n + 2 * (∏ r ∈ S, (r : ℤ) : ℤ) * z + Λ * z ^ 2 ∈ T :=
    T.add_mem (T.add_mem (T.mul_mem hwT (intCast_mem T n))
      (T.mul_mem (T.mul_mem (ofNat_mem T 2) (intCast_mem T _)) hzT))
      (T.mul_mem hΛT (T.pow_mem hzT 2))
  refine ⟨_, (mem_intK.mp hx).1, (mem_intK.mp hx).2, ?_⟩
  rw [hlamTilde, hexp]
  have hn' : ((∏ r ∈ S, (r : ℤ) : ℤ) : ℂ) ^ 2 - 1 = (ℓ : ℂ) * n := by exact_mod_cast hn
  have hw' : (ℓ : ℂ) = Λ * w := hw
  clear_value lamTilde Λ
  linear_combination Λ ^ (2 * ((ℓ - 1) / 3)) * hn' + Λ ^ (2 * ((ℓ - 1) / 3)) * n * hw'

end MetaMathlibExt
