/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ModalProtocellComposition

import Mathlib.Tactic.NormNum

/-!
# Tests for modal protocell composition

## Main results

The examples apply
`WantedExt.Biology.ModalProtocellCompositionWanted.fastSlow_protocell_modalComposition`
to the corrected zero-complementarity mode, positive-complementarity interior and boundary
modes, all three asymptotic regimes, the endpoint, and the collective fitness gap.

Source: Daniel B. Cooney, Fernando W. Rossine, Dylan H. Morris and Simon A. Levin,
"A PDE Model for Protocell Evolution and the Origin of Chromosomes via Multilevel
Selection", Bulletin of Mathematical Biology 84 (2022), 109, Proposition 2.3,
https://doi.org/10.1007/s11538-022-01062-y;
preprint arXiv:2109.09357, https://doi.org/10.48550/arXiv.2109.09357.
-/

public section

namespace DomainsTest.Biology.Dynamics.ModalProtocellComposition

open Filter Set WantedExt.Biology.FastSlowProtocellWanted
  WantedExt.Biology.ModalProtocellCompositionWanted

example : IsMaxOn (protocellSteadyDensity 1 0 10 2) (Icc (0 : ℝ) 1) (7 / 8) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      protocellSteadyDensity 1 0 10 2 x = protocellSteadyDensity 1 0 10 2 (7 / 8) ↔
      x = 7 / 8) := by
  have h := (fastSlow_protocell_modalComposition (s := 1) (η := 0) (θ := 2)
    (by norm_num) (by norm_num [mem_Icc]) (by norm_num)).1 10 (by norm_num)
  have hm : fastSlowModalFormula 1 0 10 2 = 7 / 8 := by norm_num [fastSlowModalFormula]
  rw [hm] at h
  exact ⟨h.2.1, h.2.2.1⟩

example : protocellSteadyDensity 1 0 10 2 1 < protocellSteadyDensity 1 0 10 2 (7 / 8) := by
  have h := (fastSlow_protocell_modalComposition (s := 1) (η := 0) (θ := 2)
    (by norm_num) (by norm_num [mem_Icc]) (by norm_num)).1 10 (by norm_num)
  have hm : fastSlowModalFormula 1 0 10 2 = 7 / 8 := by norm_num [fastSlowModalFormula]
  rw [hm] at h
  have hn : protocellSteadyDensity 1 0 10 2 1 ≠ protocellSteadyDensity 1 0 10 2 (7 / 8) := by
    intro he
    have hx := (h.2.2.1 1 (by norm_num [mem_Icc])).mp he
    norm_num at hx
  exact lt_of_le_of_ne (h.2.1 (by norm_num [mem_Icc])) hn

example : ∀ x ∈ Icc (0 : ℝ) 1,
    protocellSteadyDensity 1 0 10 1 x = protocellSteadyDensity 1 0 10 1 1 ↔ x = 1 := by
  have h := (fastSlow_protocell_modalComposition (s := 1) (η := 0) (θ := 1)
    (by norm_num) (by norm_num [mem_Icc]) (by norm_num)).1 10 (by norm_num)
  have hm : fastSlowModalFormula 1 0 10 1 = 1 := by norm_num [fastSlowModalFormula]
  rw [hm] at h
  exact h.2.2.1

example : ∀ x ∈ Icc (0 : ℝ) 1,
    protocellSteadyDensity 1 (1 / 2) 16 2 x =
      protocellSteadyDensity 1 (1 / 2) 16 2 (1 / 2) ↔ x = 1 / 2 := by
  have h := (fastSlow_protocell_modalComposition (s := 1) (η := 1 / 2) (θ := 2)
    (by norm_num) (by norm_num [mem_Icc]) (by norm_num)).1 16 (by norm_num)
  have hsqrt : Real.sqrt (36 : ℝ) = 6 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have hm : fastSlowModalFormula 1 (1 / 2) 16 2 = 1 / 2 := by
    norm_num [fastSlowModalFormula, hsqrt]
  rw [hm] at h
  exact h.2.2.1

example : ∀ x ∈ Icc (0 : ℝ) 1,
    protocellSteadyDensity 1 (1 / 4) 4 1 x =
      protocellSteadyDensity 1 (1 / 4) 4 1 1 ↔ x = 1 := by
  have h := (fastSlow_protocell_modalComposition (s := 1) (η := 1 / 4) (θ := 1)
    (by norm_num) (by norm_num [mem_Icc]) (by norm_num)).1 4 (by norm_num)
  have hm : fastSlowModalFormula 1 (1 / 4) 4 1 = 1 := by norm_num [fastSlowModalFormula]
  rw [hm] at h
  exact h.2.2.1

example : ∀ x ∈ Icc (0 : ℝ) 1,
    protocellSteadyDensity 1 (3 / 4) 16 1 x =
      protocellSteadyDensity 1 (3 / 4) 16 1 (1 / 6) ↔ x = 1 / 6 := by
  have h := (fastSlow_protocell_modalComposition (s := 1) (η := 3 / 4) (θ := 1)
    (by norm_num) (by norm_num [mem_Icc]) (by norm_num)).1 16 (by norm_num)
  have hsqrt : Real.sqrt (100 : ℝ) = 10 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have hm : fastSlowModalFormula 1 (3 / 4) 16 1 = 1 / 6 := by
    norm_num [fastSlowModalFormula, hsqrt]
  rw [hm] at h
  exact h.2.2.1

example : (∀ᶠ lam : ℝ in atTop, 3 < lam) ∧
    Tendsto (fun lam : ℝ => fastSlowModalFormula 1 0 lam 2) atTop (nhds 1) := by
  have h := (fastSlow_protocell_modalComposition (s := 1) (η := 0) (θ := 2)
    (by norm_num) (by norm_num [mem_Icc]) (by norm_num)).2.1 (by norm_num)
  refine ⟨?_, ?_⟩
  · filter_upwards [h.1] with lam hl
    norm_num at hl
    exact hl
  · simpa using h.2

example : Tendsto (fun lam : ℝ => fastSlowModalFormula 1 (1 / 4) lam 2) atTop (nhds 1) := by
  have h := (fastSlow_protocell_modalComposition (s := 1) (η := 1 / 4) (θ := 2)
    (by norm_num) (by norm_num [mem_Icc]) (by norm_num)).2.1 (by norm_num)
  norm_num at h
  exact h.2

example : Tendsto (fun lam : ℝ => fastSlowModalFormula 1 (1 / 2) lam 2) atTop (nhds 1) := by
  have h := (fastSlow_protocell_modalComposition (s := 1) (η := 1 / 2) (θ := 2)
    (by norm_num) (by norm_num [mem_Icc]) (by norm_num)).2.1 (by norm_num)
  norm_num at h
  exact h.2

example : Tendsto (fun lam : ℝ => fastSlowModalFormula 1 (3 / 4) lam 2) atTop (nhds (1 / 3)) := by
  have h := (fastSlow_protocell_modalComposition (s := 1) (η := 3 / 4) (θ := 2)
    (by norm_num) (by norm_num [mem_Icc]) (by norm_num)).2.1 (by norm_num)
  norm_num at h
  exact h.2

example : (¬ ∃ lam : ℝ, 3 < lam * (1 - (1 : ℝ))) ∧
    Tendsto (fun lam : ℝ => fastSlowModalFormula 1 1 lam 2) atTop (nhds 0) := by
  have h := (fastSlow_protocell_modalComposition (s := 1) (η := 1) (θ := 2)
    (by norm_num) (by norm_num [mem_Icc]) (by norm_num)).2.2.1 rfl
  simpa only [one_mul, show (2 : ℝ) + 1 = 3 by norm_num] using h

example : IsMaxOn (fastSlowFitness (3 / 4)) (Icc (0 : ℝ) 1) (2 / 3) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      fastSlowFitness (3 / 4) x = fastSlowFitness (3 / 4) (2 / 3) ↔ x = 2 / 3) ∧
    (1 : ℝ) / 3 < 2 / 3 := by
  have h := (fastSlow_protocell_modalComposition (s := 1) (η := 3 / 4) (θ := 2)
    (by norm_num) (by norm_num [mem_Icc]) (by norm_num)).2.2.2 (by norm_num)
  have hm : (1 : ℝ) / (2 * (3 / 4)) = 2 / 3 := by norm_num
  rw [hm] at h
  refine ⟨h.2.1, h.2.2.1, ?_⟩
  convert h.2.2.2 using 1
  norm_num

end DomainsTest.Biology.Dynamics.ModalProtocellComposition
