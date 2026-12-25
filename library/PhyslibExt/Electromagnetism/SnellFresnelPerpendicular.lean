/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# Snell's law and Fresnel equations for perpendicular polarization

## i. Overview

We match frequencies and tangential wavevectors before introducing a refracted angle.
The reflected phase need not be determined when its amplitude vanishes.

## ii. Key result

`WantedExt.Physics.snellFresnelPerpendicular` gives the matching laws, amplitude ratios and
energy balance for perpendicular polarization.

## iii. Table of contents

- A. Matching the boundary phases and normal components
- B. Amplitude ratios and refraction

## A. Matching the boundary phases and normal components
-/

open PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves

namespace WantedExt.Physics

private lemma phaseSlope_eq {a b : ℝ}
    (h : ∀ s : ℝ, Complex.exp (Complex.I * ↑(b * s)) = Complex.exp (Complex.I * ↑(a * s))) :
    b = a := by
  by_contra hne
  have he := (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr (h (Real.pi / (b - a)))
  rw [← Complex.exp_sub, ← mul_sub, ← Complex.ofReal_sub, ← sub_mul,
    mul_div_cancel₀ _ (sub_ne_zero.mpr hne), mul_comm, Complex.exp_pi_mul_I] at he
  norm_num at he

-- Sample at 0, s and 2s. The product of the outer samples minus the square of the
-- middle sample isolates the two phases without dividing by the transmitted amplitude.
private lemma phaseCoefficients {A B C : ℂ} {a b c : ℝ} (hA : A ≠ 0)
    (h : ∀ s : ℝ, A * Complex.exp (Complex.I * ↑(a * s)) +
        B * Complex.exp (Complex.I * ↑(b * s)) = C * Complex.exp (Complex.I * ↑(c * s))) :
    (B ≠ 0 → b = a) ∧ (C ≠ 0 → c = a) := by
  have h₀ : A + B = C := by simpa using h 0
  have hb : B ≠ 0 → b = a := by
    intro hB
    apply phaseSlope_eq
    intro s
    let p (x : ℝ) := Complex.exp (Complex.I * ↑(x * s))
    have h₁ : A * p a + B * p b = C * p c := h s
    have h₂ : A * p a ^ 2 + B * p b ^ 2 = C * p c ^ 2 := by
      simpa only [p, sq, mul_add, Complex.ofReal_add, Complex.exp_add] using h (s + s)
    have hz : A * B * (p b - p a) ^ 2 = 0 := by
      calc
        _ = (A + B) * (A * p a ^ 2 + B * p b ^ 2) - (A * p a + B * p b) ^ 2 := by ring
        _ = 0 := by rw [h₀, h₁, h₂]; ring
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hA hB)))
  refine ⟨hb, fun hC ↦ phaseSlope_eq fun s ↦ mul_left_cancel₀ hC ?_⟩
  rw [← h s, ← h₀, add_mul]
  by_cases hB : B = 0
  · simp [hB]
  · rw [hb hB]

-- No angles or sign conventions for the transmitted wave enter this calculation.
private lemma matchWavevectors {n₁ n₂ c ω : ℝ} {E₀ E₀' E₀'' : ℂ}
    {ω' ω'' kx ky kx' ky' kx'' ky'' : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c) (hω : 0 < ω) (hE₀ : E₀ ≠ 0)
    (hx : 0 < kx) (hkx' : kx' ≤ 0)
    (hdisp : kx ^ 2 + ky ^ 2 = (ω * n₁ / c) ^ 2)
    (hdisp' : kx' ^ 2 + ky' ^ 2 = (ω' * n₁ / c) ^ 2)
    (hdisp'' : kx'' ^ 2 + ky'' ^ 2 = (ω'' * n₂ / c) ^ 2)
    (hcontE : ∀ y t : ℝ,
      E₀ * Complex.exp (Complex.I * ↑(ω * t - ky * y)) +
        E₀' * Complex.exp (Complex.I * ↑(ω' * t - ky' * y)) =
        E₀'' * Complex.exp (Complex.I * ↑(ω'' * t - ky'' * y)))
    (hcontB : ∀ y t : ℝ,
      ↑(kx / ω) * E₀ * Complex.exp (Complex.I * ↑(ω * t - ky * y)) +
        ↑(kx' / ω') * E₀' * Complex.exp (Complex.I * ↑(ω' * t - ky' * y)) =
        ↑(kx'' / ω'') * E₀'' * Complex.exp (Complex.I * ↑(ω'' * t - ky'' * y))) :
    (n₁ ≠ n₂ → E₀' ≠ 0 ∧ ω' = ω ∧ ω'' = ω ∧ ky' = ky ∧ ky'' = ky ∧ kx' = -kx) ∧
    (n₁ = n₂ → E₀' = 0 ∧ E₀'' = E₀ ∧ ω'' = ω ∧ kx'' = kx ∧ ky'' = ky) ∧
    ω'' = ω ∧ ky'' = ky ∧ E₀ + E₀' = E₀'' ∧
    ↑(kx + kx'') * E₀'' = ↑(2 * kx) * E₀ := by
  have ht := phaseCoefficients (a := ω) (b := ω') (c := ω'') (B := E₀') (C := E₀'') hE₀
    (fun s ↦ by simpa only [mul_zero, sub_zero] using hcontE 0 s)
  have hy := phaseCoefficients (a := ky) (b := ky') (c := ky'') (B := E₀') (C := E₀'') hE₀
    (fun s ↦ by simpa only [mul_zero, mul_neg, zero_sub, neg_neg] using hcontE (-s) 0)
  have hr (h : E₀' ≠ 0) : kx' = -kx := by
    rw [ht.1 h, hy.1 h, ← hdisp] at hdisp'
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel hdisp')).resolve_left
      (ne_of_lt (hkx'.trans_lt hx))
  have hE : E₀ + E₀' = E₀'' := by simpa using hcontE 0 0
  have hB : ↑(kx / ω) * E₀ + ↑(kx' / ω') * E₀' = ↑(kx'' / ω'') * E₀'' := by
    simpa using hcontB 0 0
  -- Even with no reflected wave we can eliminate its magnetic contribution.
  have hterm : ↑(kx' / ω') * E₀' = -↑(kx / ω) * E₀' := by
    by_cases h : E₀' = 0
    · simp [h]
    · rw [hr h, ht.1 h, neg_div, Complex.ofReal_neg]
  rw [hterm] at hB
  have hflux : (↑(kx / ω) + ↑(kx'' / ω'') : ℂ) * E₀'' = 2 * ↑(kx / ω) * E₀ := by
    linear_combination -(↑(kx / ω) : ℂ) * hE - hB
  have hT : E₀'' ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hflux
    exact (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr (div_pos hx hω).ne')) hE₀) hflux.symm
  have hw := ht.2 hT
  have hky := hy.2 hT
  rw [hw, hky] at hdisp''
  have hamp : ↑(kx + kx'') * E₀'' = ↑(2 * kx) * E₀ := by
    rw [hw, ← Complex.ofReal_add, ← add_div, Complex.ofReal_div, Complex.ofReal_div] at hflux
    have hω₀ := Complex.ofReal_ne_zero.mpr hω.ne'
    field_simp at hflux
    push_cast at hflux ⊢
    exact hflux
  refine ⟨?_, ?_, hw, hky, hE, hamp⟩
  · intro hne
    have hR : E₀' ≠ 0 := by
      intro hz
      rw [hz, add_zero] at hE
      rw [← hE] at hamp
      have he := Complex.ofReal_inj.mp (mul_right_cancel₀ hE₀ hamp)
      have heq : kx'' = kx := by linarith only [he]
      rw [heq, hdisp] at hdisp''
      apply hne
      apply mul_left_cancel₀ hω.ne'
      apply (div_left_inj₀ hc.ne').mp
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hdisp''
    exact ⟨hR, ht.1 hR, hw, hy.1 hR, hky, hr hR⟩
  · intro heq
    rw [← heq, ← hdisp] at hdisp''
    have he : kx'' = kx := by
      refine (sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel hdisp'')).resolve_right ?_
      intro hneg
      rw [hneg, add_neg_cancel, Complex.ofReal_zero, zero_mul] at hamp
      exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hE₀) hamp.symm
    rw [he, ← two_mul] at hamp
    have heT := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)) hamp
    rw [heT] at hE
    exact ⟨add_eq_left.mp hE, heT, hw, he, hky⟩

/-! ## B. Amplitude ratios and refraction -/

private lemma interfaceAmplitudes {A B C : ℂ} {p u v : ℝ}
    (hA : A ≠ 0) (hp : 0 < p) (hu : 0 < u) (hv : 0 < v) (hE : A + B = C)
    (hB : ↑(p * u + p * v) * C = ↑(2 * (p * u)) * A) :
    B / A = ↑(fresnelR u v) ∧ C / A = ↑(fresnelT u v) := by
  have ht : ↑(u + v) * C = ↑(2 * u) * A := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      mul_add, mul_left_comm p 2]
    exact hB
  have hsum := Complex.ofReal_ne_zero.mpr (add_pos hu hv).ne'
  rw [fresnelR, fresnelT, Complex.ofReal_div, Complex.ofReal_div,
    div_eq_div_iff hA hsum, div_eq_div_iff hA hsum]
  constructor
  · push_cast at ht ⊢
    linear_combination ((u : ℂ) + v) * hE + ht
  · rw [mul_comm C]
    exact ht

private lemma fresnelSine {n₁ n₂ θᵢ θₜ : ℝ} (hs : snell n₁ n₂ θᵢ θₜ)
    (hden : 0 < n₁ * Real.cos θᵢ + n₂ * Real.cos θₜ)
    (hsum : θᵢ + θₜ ∈ Set.Ioo 0 Real.pi) :
    fresnelR (n₁ * Real.cos θᵢ) (n₂ * Real.cos θₜ) =
      -Real.sin (θᵢ - θₜ) / Real.sin (θᵢ + θₜ) := by
  unfold snell at hs
  rw [fresnelR, div_eq_div_iff hden.ne' (Real.sin_pos_of_pos_of_lt_pi hsum.1 hsum.2).ne',
    Real.sin_sub, Real.sin_add]
  linear_combination 2 * Real.cos θᵢ * Real.cos θₜ * hs

/-- **Snell's law and perpendicular Fresnel amplitudes for propagating plane waves**

A plane wave crossing the flat boundary `x = 0` between two transparent nonmagnetic
media (`x < 0` of real index `n₁ > 0`, `x > 0` of index `n₂ > 0`) keeps its frequency
and tangential wavevector, which gives Snell's law; for an electric field perpendicular
to the plane of incidence (along `e_z`), the reflected and transmitted amplitudes follow
from continuity of the tangential `E` and `B` fields.

With `ω > 0`, `0 ≤ θᵢ < π / 2`, `E₀ ≠ 0`, incident wavevector
`kx = (ωn₁/c) cos θᵢ`, `ky = (ωn₁/c) sin θᵢ`, each wave satisfying its medium's
dispersion relation `|k|² = ω²n²/c²`, the reflected wave travelling away from the
boundary (`kx' ≤ 0`), and the tangential components of `E` and `B` (with `B = k × E / ω`)
continuous across `x = 0` for all `y` and `t`: if `n₁ ≠ n₂` then `E₀' ≠ 0`,
`ω' = ω'' = ω`, `ky' = ky'' = ky` and `kx' = -kx`; if `n₁ = n₂` there is no reflected
wave ($E_0' = 0$; boundary matching does not fix its phase) and the transmitted wave continues
the incident one. If `n₁ sin θᵢ < n₂`, the transmitted angle `θₜ ∈ [0, π/2)` defined by
Snell's law `n₂ sin θₜ = n₁ sin θᵢ` (`snell`) and the outgoing transmitted wave give the
Fresnel amplitude ratios, the sine-quotient form for `0 < θᵢ`, the normal-incidence
values (`fresnelR`) with reflected intensity fraction `fresnelR n₁ n₂ ^ 2`, and energy
conservation `|E₀'/E₀|² + (n₂ cos θₜ)/(n₁ cos θᵢ) |E₀''/E₀|² = 1`.

This statement uses a positive speed of light and real frequencies and wavevector components.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. II, New Millennium Edition, Basic Books, 2010, Sections 33-3 and 33-4,
Eqs. (33.32)–(33.57); free online edition, California Institute of Technology,
Chapter 33: https://www.feynmanlectures.caltech.edu/II_33.html -/
public theorem snellFresnelPerpendicular
    {n₁ n₂ c ω θᵢ : ℝ} {E₀ E₀' E₀'' : ℂ}
    {ω' ω'' kx ky kx' ky' kx'' ky'' : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc : 0 < c)
    (hω : 0 < ω) (hθᵢ : θᵢ ∈ Set.Ico 0 (Real.pi / 2))
    (hE₀ : E₀ ≠ 0)
    (hkx : kx = ω * n₁ / c * Real.cos θᵢ)
    (hky : ky = ω * n₁ / c * Real.sin θᵢ)
    (hkx' : kx' ≤ 0)
    (hdisp : kx ^ 2 + ky ^ 2 = (ω * n₁ / c) ^ 2)
    (hdisp' : kx' ^ 2 + ky' ^ 2 = (ω' * n₁ / c) ^ 2)
    (hdisp'' : kx'' ^ 2 + ky'' ^ 2 = (ω'' * n₂ / c) ^ 2)
    (hcontE : ∀ y t : ℝ,
      E₀ * Complex.exp (Complex.I * ↑(ω * t - ky * y)) +
        E₀' * Complex.exp (Complex.I * ↑(ω' * t - ky' * y)) =
        E₀'' * Complex.exp (Complex.I * ↑(ω'' * t - ky'' * y)))
    (hcontB : ∀ y t : ℝ,
      ↑(kx / ω) * E₀ * Complex.exp (Complex.I * ↑(ω * t - ky * y)) +
        ↑(kx' / ω') * E₀' * Complex.exp (Complex.I * ↑(ω' * t - ky' * y)) =
        ↑(kx'' / ω'') * E₀'' * Complex.exp (Complex.I * ↑(ω'' * t - ky'' * y)))
    : (n₁ ≠ n₂ →
        E₀' ≠ 0 ∧ ω' = ω ∧ ω'' = ω ∧ ky' = ky ∧ ky'' = ky ∧ kx' = -kx)
      ∧ (n₁ = n₂ →
        E₀' = 0 ∧ E₀'' = E₀ ∧ ω'' = ω ∧ kx'' = kx ∧ ky'' = ky)
      ∧ (n₁ * Real.sin θᵢ < n₂ →
        ∃ θₜ ∈ Set.Ico 0 (Real.pi / 2),
          snell n₁ n₂ θᵢ θₜ ∧
            (kx'' = ω * n₂ / c * Real.cos θₜ →
              E₀' / E₀ = ↑((n₁ * Real.cos θᵢ - n₂ * Real.cos θₜ) /
                (n₁ * Real.cos θᵢ + n₂ * Real.cos θₜ)) ∧
              E₀'' / E₀ = ↑(2 * n₁ * Real.cos θᵢ /
                (n₁ * Real.cos θᵢ + n₂ * Real.cos θₜ)) ∧
              (0 < θᵢ → E₀' / E₀ =
                ↑(-Real.sin (θᵢ - θₜ) / Real.sin (θᵢ + θₜ))) ∧
              (θᵢ = 0 →
                Real.sin (θᵢ - θₜ) = 0 ∧ Real.sin (θᵢ + θₜ) = 0 ∧
                  E₀' / E₀ = ↑(fresnelR n₁ n₂)) ∧
              (θᵢ = 0 → ‖E₀' / E₀‖ ^ 2 = fresnelR n₁ n₂ ^ 2) ∧
              ‖E₀' / E₀‖ ^ 2 + (n₂ * Real.cos θₜ) / (n₁ * Real.cos θᵢ) *
                ‖E₀'' / E₀‖ ^ 2 = 1)) := by
  have hcos {θ : ℝ} (h : θ ∈ Set.Ico 0 (Real.pi / 2)) : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans_le h.1, h.2⟩
  have hx : 0 < kx := hkx.symm ▸ mul_pos (div_pos (mul_pos hω hn₁) hc) (hcos hθᵢ)
  obtain ⟨hne, heq, hw, hy, hE, hB⟩ := matchWavevectors hn₁ hn₂ hc hω hE₀ hx hkx'
    hdisp hdisp' hdisp'' hcontE hcontB
  refine ⟨hne, heq, fun hprop ↦ ?_⟩
  -- The sign of the tangential component comes from its matched phase, not dispersion.
  let s := c * ky'' / (ω'' * n₂)
  have hs : s = n₁ * Real.sin θᵢ / n₂ := by
    dsimp [s]
    rw [hw, hy, hky]
    field_simp
  have hs₀ : 0 ≤ s := by
    rw [hs]
    exact div_nonneg (mul_nonneg hn₁.le (Real.sin_nonneg_of_nonneg_of_le_pi hθᵢ.1
      (by linarith only [hθᵢ.1, hθᵢ.2]))) hn₂.le
  have hs₁ : s < 1 := by rw [hs]; exact (div_lt_one hn₂).mpr hprop
  let θₜ := Real.arcsin s
  have ht : θₜ ∈ Set.Ico 0 (Real.pi / 2) :=
    ⟨Real.arcsin_nonneg.mpr hs₀, Real.arcsin_lt_pi_div_two.mpr hs₁⟩
  have hsnell : snell n₁ n₂ θᵢ θₜ := by
    rw [snell, show Real.sin θₜ = s from Real.sin_arcsin (by linarith only [hs₀]) hs₁.le,
      hs, mul_div_cancel₀ _ hn₂.ne']
  refine ⟨θₜ, ht, hsnell, fun hout ↦ ?_⟩
  have hu := mul_pos hn₁ (hcos hθᵢ)
  have hv := mul_pos hn₂ (hcos ht)
  rw [hkx, hout, show ω * n₁ / c * Real.cos θᵢ = ω / c * (n₁ * Real.cos θᵢ) by ring,
    show ω * n₂ / c * Real.cos θₜ = ω / c * (n₂ * Real.cos θₜ) by ring] at hB
  obtain ⟨hr, htr⟩ := interfaceAmplitudes hE₀ (div_pos hω hc) hu hv hE hB
  have hnormal (hi : θᵢ = 0) : Real.sin (θᵢ - θₜ) = 0 ∧ Real.sin (θᵢ + θₜ) = 0 ∧
      E₀' / E₀ = ↑(fresnelR n₁ n₂) := by
    have ht₀ : θₜ = 0 := by simp [θₜ, hs, hi]
    simp [hr, hi, ht₀]
  refine ⟨hr, ?_, ?_, hnormal, ?_, ?_⟩
  · simpa only [fresnelT, mul_assoc] using htr
  · intro hi
    rw [hr, fresnelSine hsnell (add_pos hu hv)
      ⟨add_pos_of_pos_of_nonneg hi ht.1, by linarith only [hθᵢ.2, ht.2]⟩]
  · intro hi
    rw [(hnormal hi).2.2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [hr, htr, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    exact fresnel_energy hu hv

end WantedExt.Physics
