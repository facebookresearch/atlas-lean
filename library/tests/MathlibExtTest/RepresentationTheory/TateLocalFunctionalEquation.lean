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

section UnramifiedZeta

open scoped Pointwise

local notation "π" => NumberField.AdelicLevel.uniformizerUnit (𝓞 K) K v
local notation "O" => v.adicCompletionIntegers K

-- For the trivial character the indicator function of the integers has zeta integral
-- `vol(O^×) * L(s, 1)` on the half-plane `0 < re s`.
example (c : ℤ) (hc : ∀ x ∈ (π ^ c) • (O : Set F), ψ x = 1)
    (hc' : ∃ x ∈ (π ^ (c - 1)) • (O : Set F), ψ x ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    localZeta μ ((O : Set F).indicator 1) 1 s =
      ((mulMeasure μ).real {x : F | ‖x‖ = 1} : ℂ) * localLFactorAt K v 1 s := by
  obtain ⟨h1, h2, -⟩ := unramified_local_tate_zeta v μ 1 continuous_const
    (hasConductorExponentAt_one_zero K v) ψ hψ hψ₀ hunitary c hc hc'
  have hr := (h1 0 (by simp) s).mp (by simpa using hs)
  exact (h2 s hr).2.1

-- For a self-dual measure the integers have measure `q ^ (c / 2)`.
example (c : ℤ) (hc : ∀ x ∈ (π ^ c) • (O : Set F), ψ x = 1)
    (hc' : ∃ x ∈ (π ^ (c - 1)) • (O : Set F), ψ x ≠ 1) :
    μ.real (O : Set F) = (Ideal.absNorm v.asIdeal : ℝ) ^ ((c : ℝ) / 2) := by
  obtain ⟨-, -, h, -⟩ := unramified_local_tate_zeta v μ 1 continuous_const
    (hasConductorExponentAt_one_zero K v) ψ hψ hψ₀ hunitary c hc hc'
  exact (h hself).1

-- For an unramified additive character (`c = 0`) and the trivial character, the indicator
-- function of the integers is its own Fourier transform and the epsilon factor at `s = 1 / 2`
-- is `1`.
example (hc : ∀ x ∈ (π ^ (0 : ℤ)) • (O : Set F), ψ x = 1)
    (hc' : ∃ x ∈ (π ^ ((0 : ℤ) - 1)) • (O : Set F), ψ x ≠ 1) :
    tateFourier ψ μ ((O : Set F).indicator 1) = (O : Set F).indicator 1 ∧
      IsLocalEpsilonFactorAt K v μ ψ 1 (1 / 2) 1 := by
  obtain ⟨h1, -, h, -⟩ := unramified_local_tate_zeta v μ 1 continuous_const
    (hasConductorExponentAt_one_zero K v) ψ hψ hψ₀ hunitary 0 hc hc'
  obtain ⟨hF, heps, -⟩ := (h hself).2.2.2.2 rfl
  have hr := (h1 0 (by simp) (1 / 2)).mp (by norm_num)
  refine ⟨hF, heps (1 / 2) hr ?_⟩
  have hr' := (h1 0 (by simp) (1 - 1 / 2)).mp (by norm_num)
  simpa using hr'

end UnramifiedZeta

end MathlibExtTest.RepresentationTheory.TateLocalFunctionalEquation
