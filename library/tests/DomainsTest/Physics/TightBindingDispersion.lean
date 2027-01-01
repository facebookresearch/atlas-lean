/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.TightBindingDispersion
import Mathlib.Tactic.NormNum

open WantedExt.Physics.TightBindingDispersion
open Domains.Physics.QuantumMechanics.TightBindingImpurityChain

-- Both ends of the band belong to the spectrum, but neither is a lattice eigenvalue.
example : ∃ T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
    spectrum ℂ T = Complex.ofReal '' Set.Icc (-1) 7 ∧
      ¬ Module.End.HasEigenvalue T.toLinearMap (-1) ∧
      ¬ Module.End.HasEigenvalue T.toLinearMap 7 := by
  obtain ⟨T, hT, hsa, _⟩ := (tightBinding_impurityChain (E₀ := 3) (A := 2) (by norm_num)).1 0
  obtain ⟨_, hspec, hnone⟩ := ((tightBinding_dispersion_bandwidth
    (ε₀ := 3) (t := 2) (a := 2) (by norm_num)).1 (by norm_num)).1 T hT hsa
  exact ⟨T, by norm_num at hspec; exact hspec, hnone _, hnone _⟩

-- A delta one site to the right carries the negative Fourier phase, at nonunit spacing.
example : ∃ F : lp (fun _ : ℤ => ℂ) 2 ≃ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 (brillouinZoneMeasure 2),
    ⇑(F (lp.single 2 (1 : ℤ) (1 : ℂ))) =ᵐ[brillouinZoneMeasure 2] fun k =>
      Complex.exp (-((k : ℂ) * 2) * Complex.I) := by
  obtain ⟨T, hT, hsa, _⟩ := (tightBinding_impurityChain (E₀ := 3) (A := 2) (by norm_num)).1 0
  obtain ⟨⟨F, hF, _⟩, _⟩ := ((tightBinding_dispersion_bandwidth
    (ε₀ := 3) (t := 2) (a := 2) (by norm_num)).1 (by norm_num)).1 T hT hsa
  exact ⟨F, by simpa using hF 1⟩

-- Negative hopping reverses the band edges. The spacing sets the zone boundary at π/2.
example : tightBindingDispersion 3 (-2) 2 0 = 7 ∧
    tightBindingDispersion 3 (-2) 2 (-Real.pi / 2) = -1 := by
  obtain ⟨hc, _, he, _⟩ := (tightBinding_dispersion_bandwidth
    (ε₀ := 3) (t := -2) (a := 2) (by norm_num)).2.1 (by norm_num)
  norm_num at hc he
  exact ⟨hc, he⟩

example (k : ℝ) : tightBindingDispersion 3 0 2 k = 3 :=
  (tightBinding_dispersion_bandwidth (a := 2) (by norm_num)).2.2 rfl k
