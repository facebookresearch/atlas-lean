/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.TateLocalFunctionalEquation

open LanglandsTunnell.TateLocal MeasureTheory IsDedekindDomain
open scoped NumberField

namespace MathlibExtTest.RepresentationTheory.TateLocalFunctionalEquation

variable (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
  [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]
  [LocallyCompactSpace (v.adicCompletion K)]

local notation "F" => v.adicCompletion K

variable (ψ : AddChar (v.adicCompletion K) ℂ) (hψ : Continuous ψ) (hψ₀ : ψ ≠ 1)
  (hunitary : ∀ x, ‖ψ x‖ = 1) (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure]
  (hself : ∀ f ∈ testSpace (v.adicCompletion K),
    tateFourier ψ μ (tateFourier ψ μ f) = fun x => f (-x))

include hψ hψ₀ hunitary hself

example : ∃ f ∈ testSpace F, ∀ s : ℂ, 0 < s.re →
    localZeta μ f 1 s = localLFactorAt K v 1 s := by
  obtain ⟨σ, _, hu, A, B, γ, ε, c, a, _, _, _, _, _, _, _, _, _, _, ht⟩ :=
    tate_local_functional_equation K v 1 continuous_const ψ hψ hψ₀ hunitary μ hself
  have hσ : 0 = σ := hu 0 (by intro u; simp)
  subst σ
  obtain ⟨hA, _⟩ := ht 1 zero_lt_one
  obtain ⟨f, hf, h1⟩ := hA.contains_one
  refine ⟨f, hf, fun s hs => ?_⟩
  have hs' : -(0 : ℝ) < s.re := by simpa using hs
  have h := hA.agrees f hf s hs'
  rw [h1] at h
  simp only [Pi.one_apply, Complex.ofReal_one, one_mul] at h
  simpa using ((eq_div_iff (hA.l_regular s hs')).mp h).symm

example (χ : Fˣ →* ℂˣ) (hχ : Continuous χ) (hu : ∀ u, ‖(χ u : ℂ)‖ = 1) :
    ∃ γ : ℂ, ∀ f ∈ testSpace F,
      localZeta μ (tateFourier ψ μ f) χ⁻¹ (1 / 2) = γ * localZeta μ f χ (1 / 2) := by
  obtain ⟨σ, _, huniq, A, B, γ, ε, c, a, _, _, _, _, _, _, _, _, _, hstrip, _⟩ :=
    tate_local_functional_equation K v χ hχ ψ hψ hψ₀ hunitary μ hself
  have hσ : 0 = σ := huniq 0 (by simpa using hu)
  subst σ
  have hg := (hstrip (1 / 2) (by norm_num) (by norm_num)).1
  refine ⟨γ (1 / 2), fun f hf => ?_⟩
  simpa only [show (1 : ℂ) - 1 / 2 = 1 / 2 by ring] using hg.functional_equation f hf

end MathlibExtTest.RepresentationTheory.TateLocalFunctionalEquation
