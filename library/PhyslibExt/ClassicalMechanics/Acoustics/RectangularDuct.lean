/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sound in a rigid rectangular duct

The transverse cosine frequencies determine whether a pressure mode travels or decays.

## i. Overview

Use physical pressure `Re(P exp(−iωt))` in a uniform inviscid fluid at rest. The Helmholtz
and wall equations hold for either sign of the axial wavenumber. The sign matters when
choosing propagation or decay towards increasing `x`. At cut-off the two roots coincide.

## ii. Key results

* `Acoustics.rectangular_duct_modes` verifies the pressure modes and classifies the outgoing root.

## iii. Table of contents

* A. Pressure modes and cut-off

## iv. References

* [Lord Rayleigh, *The Theory of Sound* (vol. II, 2nd ed., 1896,
  §268, pp. 72–74)][rayleigh1896soundII] (not read; unverified).
-/

public section

open Complex Real Set

namespace Acoustics

/-! ## A. Pressure modes and cut-off -/

/-- **Acoustic modes and cut-off frequencies in a rigid rectangular duct.** For widths `a,b > 0`,
sound speed `c > 0`, frequency `ω > 0`, natural indices `m,n` and nonzero complex amplitude `A`,
put `p = mπ/a`, `q = nπ/b` and `Ω = c√(p² + q²)`. For `ω² = c²(k² + p² + q²)`, the pressure
amplitude `A cos(py) cos(qz) exp(ikx)` solves the classical Helmholtz equation for `x > 0`,
`0 < y < a`, `0 < z < b`. The four side walls have zero normal derivative; there is no
condition at `x = 0`. Nonzero `A` selects a mode, though the equations also hold at zero.

A root with nonnegative real and imaginary parts exists. With this choice, above `Ω` the root
is real and positive and phase `Re(k)x − ωt` travels towards increasing `x`. Below `Ω` the
axial factor is `exp(−κx)` with `κ = √(Ω² − ω²)/c > 0`. At equality `k = 0`. The plane mode
travels at every positive frequency. All claims are derived here. Lean returns zero for division
by zero, `Real.sqrt` on negative inputs and `deriv` at nondifferentiability points. The displayed
quotients and roots are used in their physical ranges; smooth extensions give the wall traces.

Source: [Lord Rayleigh, *The Theory of Sound* (vol. II, 2nd ed., §268, (1)–(7) and discussion
after (7), pp. 72–74)][rayleigh1896soundII] (not read; unverified). -/
theorem rectangular_duct_modes {a b c ω : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hω : 0 < ω) (m n : ℕ) {A : ℂ} (_hA : A ≠ 0) :
    let p := m * π / a
    let q := n * π / b
    let Ω := c * √(p ^ 2 + q ^ 2)
    let D (k : ℂ) := (ω : ℂ) ^ 2 = (c : ℂ) ^ 2 * (k ^ 2 + (p : ℂ) ^ 2 + (q : ℂ) ^ 2)
    let E (k : ℂ) (x : ℝ) := Complex.exp (I * k * x)
    let P (k : ℂ) (x y z : ℝ) := A * Complex.cos (p * (y : ℂ)) * Complex.cos (q * (z : ℂ)) * E k x
    let travels (k : ℂ) := k.im = 0 ∧ 0 < k.re ∧ 0 < ω / k.re ∧
      ∀ x t : ℝ, k.re * (x + ω / k.re * t) - ω * t = k.re * x
    (∃ k : ℂ, D k ∧ 0 ≤ k.re ∧ 0 ≤ k.im) ∧ ∀ k : ℂ, D k →
      ContDiffOn ℝ 2 (fun u : ℝ × ℝ × ℝ => P k u.1 u.2.1 u.2.2) (Ioi 0 ×ˢ Ioo 0 a ×ˢ Ioo 0 b) ∧
      (∀ x > 0, ∀ y ∈ Ioo 0 a, ∀ z ∈ Ioo 0 b,
        deriv (deriv (fun u => P k u y z)) x + deriv (deriv (fun u => P k x u z)) y +
          deriv (deriv (P k x y)) z + ((ω / c : ℝ) : ℂ) ^ 2 * P k x y z = 0) ∧
      (∀ x > 0, ∀ z ∈ Icc 0 b,
        HasDerivAt (fun y => P k x y z) 0 0 ∧ HasDerivAt (fun y => P k x y z) 0 a) ∧
      (∀ x > 0, ∀ y ∈ Icc 0 a, HasDerivAt (P k x y) 0 0 ∧ HasDerivAt (P k x y) 0 b) ∧
      (0 ≤ k.re → 0 ≤ k.im → (Ω < ω → travels k) ∧
        (ω < Ω → let κ := √(Ω ^ 2 - ω ^ 2) / c
                 0 < κ ∧ ∀ x > 0, E k x = (Real.exp (-κ * x) : ℂ)) ∧
        (ω = Ω → k = 0) ∧ (m = 0 → n = 0 → travels k)) := by
  intro p q Ω D E P travels
  have hΩ : 0 ≤ Ω := mul_nonneg hc.le (Real.sqrt_nonneg _)
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hD (k : ℂ) : D k ↔ (c : ℂ) ^ 2 * k ^ 2 = (ω : ℂ) ^ 2 - (Ω : ℂ) ^ 2 := by
    have h : Ω ^ 2 = c ^ 2 * (p ^ 2 + q ^ 2) := by
      unfold Ω
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    unfold D
    rw [← ofReal_pow, ← ofReal_pow Ω, h]
    push_cast
    constructor <;> intro he <;> linear_combination -he
  let r := √(ω ^ 2 - Ω ^ 2) / c
  let s := √(Ω ^ 2 - ω ^ 2) / c
  have hr (h : Ω ≤ ω) : D r := by
    rw [hD]
    norm_cast
    unfold r
    rw [div_pow, Real.sq_sqrt (by nlinarith)]
    field_simp
  have hs (h : ω < Ω) : D (s * I) := by
    rw [hD, mul_pow, I_sq, mul_neg_one, mul_neg, neg_eq_iff_eq_neg, neg_sub]
    norm_cast
    unfold s
    rw [div_pow, Real.sq_sqrt (by nlinarith)]
    field_simp
  constructor
  · rcases le_or_gt Ω ω with h | h
    · exact ⟨r, hr h, by simpa using (show 0 ≤ r by unfold r; positivity), by simp⟩
    · exact ⟨s * I, hs h, by simp, by simpa using (show 0 ≤ s by unfold s; positivity)⟩
  intro k hk
  have d (v : ℂ) (t : ℝ) : HasDerivAt (fun u : ℂ => v * u) v (t : ℂ) := by
    simpa only [mul_one] using (hasDerivAt_id' (t : ℂ)).const_mul v
  have dx (x y z : ℝ) := ((d (I * k) x).cexp.const_mul
    (A * Complex.cos (p * (y : ℂ)) * Complex.cos (q * (z : ℂ)))).comp_ofReal
  have dy (x y z : ℝ) := ((((d p y).ccos.const_mul A).mul_const
    (Complex.cos (q * (z : ℂ)))).mul_const (E k x)).comp_ofReal
  have dz (x y z : ℝ) := (((d q z).ccos.const_mul
    (A * Complex.cos (p * (y : ℂ)))).mul_const (E k x)).comp_ofReal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    have hcos : ContDiff ℝ 2 Complex.cos := Complex.contDiff_cos.restrict_scalars ℝ
    have hcast : ContDiff ℝ 2 Complex.ofReal := ofRealCLM.contDiff
    unfold P E
    fun_prop
  · intro x _ y _ z _
    have hfreq : ((ω / c : ℝ) : ℂ) ^ 2 = k ^ 2 + (p : ℂ) ^ 2 + (q : ℂ) ^ 2 := by
      rw [ofReal_div, div_pow, hk, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc')]
    rw [funext fun u => (dx u y z).deriv, funext fun u => (dy x u z).deriv,
      funext fun u => (dz x y u).deriv,
      (((d (I * k) x).cexp.mul_const (I * k)).const_mul
        (A * Complex.cos (p * (y : ℂ)) * Complex.cos (q * (z : ℂ)))).comp_ofReal.deriv,
      (((((d p y).csin.fun_neg.mul_const p).const_mul A).mul_const
        (Complex.cos (q * (z : ℂ)))).mul_const (E k x)).comp_ofReal.deriv,
      ((((d q z).csin.fun_neg.mul_const q).const_mul
        (A * Complex.cos (p * (y : ℂ)))).mul_const (E k x)).comp_ofReal.deriv, hfreq]
    unfold P E
    ring_nf
    simp [I_sq]
  · intro x _ z _
    have hp : (p : ℂ) * a = m * (π : ℂ) := by exact_mod_cast div_mul_cancel₀ (m * π) ha.ne'
    exact ⟨(dy x 0 z).congr_deriv (by simp),
      (dy x a z).congr_deriv (by simp [hp, Complex.sin_nat_mul_pi])⟩
  · intro x _ y _
    have hq : (q : ℂ) * b = n * (π : ℂ) := by exact_mod_cast div_mul_cancel₀ (n * π) hb.ne'
    exact ⟨(dz x y 0).congr_deriv (by simp),
      (dz x y b).congr_deriv (by simp [hq, Complex.sin_nat_mul_pi])⟩
  intro hre him
  have heq {w : ℂ} (hw : D w) (h₁ : 0 ≤ w.re) (h₂ : 0 ≤ w.im) : k = w := by
    have he := mul_left_cancel₀ (pow_ne_zero 2 hc') (((hD k).mp hk).trans ((hD w).mp hw).symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact h
    · subst k
      simp at hre him
      apply Complex.ext <;> simp <;> linarith
  have hprop (h : Ω < ω) : travels k := by
    have hpos : 0 < r := div_pos (Real.sqrt_pos.mpr (by nlinarith)) hc
    have he : k = r := heq (hr h.le) hpos.le (by simp)
    unfold travels
    rw [he, ofReal_im, ofReal_re]
    refine ⟨rfl, hpos, div_pos hω hpos, fun x t => ?_⟩
    field_simp
    ring
  refine ⟨hprop, ?_, ?_, ?_⟩
  · intro h
    have hpos : 0 < s := div_pos (Real.sqrt_pos.mpr (by nlinarith)) hc
    have he : k = s * I := heq (hs h) (by simp) (by simpa using hpos.le)
    refine ⟨hpos, fun x _ => ?_⟩
    change Complex.exp (I * k * x) = (Real.exp (-s * x) : ℂ)
    rw [he, ofReal_exp, ofReal_mul, ofReal_neg, mul_left_comm, I_mul_I, mul_neg_one]
  · intro h
    apply heq _ (by simp) (by simp)
    rw [hD, h]
    simp
  · intro hm hn
    apply hprop
    simpa [Ω, p, q, hm, hn] using hω

end Acoustics
