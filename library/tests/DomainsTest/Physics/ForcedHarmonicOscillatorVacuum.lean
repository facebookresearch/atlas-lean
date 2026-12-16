/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.ForcedHarmonicOscillatorVacuum

/-! # Observable consequences of forced-oscillator vacuum persistence -/

open MeasureTheory Complex WantedExt.Physics

namespace DomainsTest.Physics

local notation "𝓗" => Lp ℂ 2 (volume : Measure ℝ)
local notation "𝓢" => SchwartzMap ℝ ℂ
local notation "q" => SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))
local notation "D" => SchwartzMap.derivCLM ℂ ℂ

variable (ω a b : ℝ) (hω : 0 < ω) (hab : a ≤ b)
variable (φ : 𝓢) (hn : ‖φ.toLp 2 volume‖ = 1)
variable (U : ℝ → ℝ → 𝓗 ≃ₗᵢ[ℂ] 𝓗)
variable (hid : ∀ s ψ, U s s ψ = ψ) (hcomp : ∀ r s t ψ, U t s (U s r ψ) = U t r ψ)
variable (hc : ∀ s ψ, Continuous (fun t ↦ U t s ψ))

local notation "lower(" w ")" => ((Real.sqrt (2 * w) : ℂ)⁻¹) • ((w : ℂ) • q + D)
local notation "raise(" w ")" => ((Real.sqrt (2 * w) : ℂ)⁻¹) • ((w : ℂ) • q - D)
local notation "H₀(" w ")" =>
  (w : ℂ) • (raise(w) ∘L lower(w) + (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ 𝓢)
local notation "A" => inner ℂ (φ.toLp 2 volume) (U b a (φ.toLp 2 volume))

variable (hground : lower(ω) φ = 0)

include hω hab hn hid hcomp hc hground in
-- With no drive the amplitude retains the free phase, with its negative sign.
example (he : ∀ s t : ℝ, ∀ f : 𝓢, ∀ ψ : 𝓗,
    HasDerivAt (fun u : ℝ ↦ inner ℂ (f.toLp 2 volume) (U u s ψ))
      (-I * inner ℂ ((H₀(ω) f).toLp 2 volume) (U t s ψ)) t) :
    A = exp (-I * (ω * (b - a) / 2 : ℝ)) := by
  have h := forced_harmonic_oscillator_vacuum_persistence ω a b hω hab (fun _ ↦ 0)
    continuous_const (by simp) φ hn U hid hcomp hc hground (by simpa using he)
  have hv : exp (I * (ω * (b - a) / 2 : ℝ)) * A = 1 := by simpa using h.1
  simpa [← mul_assoc, ← Complex.exp_add, neg_mul] using
    congrArg (exp (-(I * (ω * (b - a) / 2 : ℝ))) * ·) hv

include hω hab hn hid hcomp hc hground in
-- A drive can be nonzero: exact survival only tests its Fourier component at resonance.
example (γ : ℝ → ℝ) (hγ : Continuous γ) (hs : ∀ t, t ∉ Set.Icc a b → γ t = 0)
    (he : ∀ s t : ℝ, ∀ f : 𝓢, ∀ ψ : 𝓗,
      HasDerivAt (fun u : ℝ ↦ inner ℂ (f.toLp 2 volume) (U u s ψ))
        (-I * inner ℂ (((H₀(ω) - (γ t : ℂ) • q) f).toLp 2 volume) (U t s ψ)) t) :
    ‖A‖ ^ 2 = 1 ↔ (∫ t : ℝ, exp (-I * (ω * t : ℝ)) * (γ t : ℂ)) = 0 := by
  have h := forced_harmonic_oscillator_vacuum_persistence ω a b hω hab γ hγ hs φ hn U
    hid hcomp hc hground he
  rw [h.2.2.2, Real.exp_eq_one_iff]
  simp [hω.ne']

end DomainsTest.Physics
