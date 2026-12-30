/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.MosquitoInfectionStatics
import Mathlib.Tactic.NormNum

/-!
# Tests for mosquito infection statics and the entomological inoculation rate

The inoculation rate is computed for sample parameters and for no infectious human; the human
blood index, the small-prevalence bound and the sporozoite equilibrium are checked; and the
survivorship of a constant death rate is evaluated at age $1$, the daily survival.
-/

open Domains.Biology.Epidemiology.MosquitoInfectionStatics

-- Ten mosquitoes per human biting at rate `3/10`, infection probability `1/2`, a fifth of humans
-- infectious, mortality `1/10` and no incubation period: `EIR = (9/100) / (13/100) = 9/13`.
example : entomologicalInoculationRate 10 (3 / 10) (1 / 2) (1 / 5) (1 / 10) 0 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) = 9 / 13 := by
  rw [entomologicalInoculationRate_eq]
  norm_num

-- No infectious human, no infectious bites.
example (m a c g n : ℝ) (hg : 0 < g) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    entomologicalInoculationRate m a c 0 g n hg ha hc le_rfl = 0 := by
  rw [entomologicalInoculationRate_eq]
  simp

-- The human blood index for biting rate `1` and mortality `1/10` is `1 / (1 + 1/10) = 10/11`.
example : ∫ A in Set.Ioi (0 : ℝ), (1 / 10) * Real.exp (-((1 / 10) * A)) *
    (1 - Real.exp (-(1 * A))) = 10 / 11 := by
  rw [(integral_cohort (1 / 10) 1 0 (by norm_num) (by norm_num)).1]
  norm_num

-- The sample inoculation rate `9/13` is below `c C X = (1/2) * 9 * (1/5) = 9/10`.
example : entomologicalInoculationRate 10 (3 / 10) (1 / 2) (1 / 5) (1 / 10) 0 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ≤ 9 / 10 := by
  have h := (small_prevalence 10 (3 / 10) (1 / 2) (1 / 5) (1 / 10) 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.1
  norm_num at h
  linarith

-- The static sporozoite rate is an equilibrium of the sporozoite equation.
example (a c X g n : ℝ) (hg : 0 < g) (ha : 0 ≤ a) (hc : 0 ≤ c) (hX : 0 ≤ X) :
    a * c * X * (Real.exp (-(g * n)) - a * c * X / (g + a * c * X) * Real.exp (-(g * n))) -
      g * (a * c * X / (g + a * c * X) * Real.exp (-(g * n))) = 0 :=
  (sporozoite_equilibrium_iff a c X g n _ hg ha hc hX).mpr rfl

-- The survivorship of a constant death rate `g` is `exp (-(g A))`.
example (g : ℝ) (hg : 0 < g) (ℓ : ℝ → ℝ) (h0 : ℓ 0 = 1)
    (h : ∀ A ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ℓ (-g * ℓ A) (Set.Ici 0) A) :
    ℓ 1 = Real.exp (-g) := by
  simpa using (survivorship g 0 hg).1 ℓ h0 h 1 (by norm_num)
