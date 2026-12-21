/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.HoltLawtonParasitoid
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FunProp

namespace Domains.Biology.Ecology.HoltLawtonParasitoid

open MeasureTheory Real

-- Without parasitoids and with no attack, one generation multiplies the host by its fecundity and
-- brings in the immigrants: `(3, 5) ↦ (2 · 3, 1)`.
example : step (k := 1) (fun _ => 2) (fun _ => 0) 1 (fun _ => 3, 5) = (fun _ => 6, 1) := by
  rw [step_apply]
  ext i <;> norm_num

-- A state without hosts moves to the immigration level of the parasitoid.
example {k : ℕ} (R a : Fin k → ℝ) (I y : ℝ) : step R a I (0, y) = (0, I) := by
  rw [step_apply]
  ext i <;> simp

-- The trajectory starts at the initial state and follows one generation at a time.
example {k : ℕ} (R a : ℕ → Fin k → ℝ) (I : ℕ → ℝ) (z₀ : (Fin k → ℝ) × ℝ) :
    traj R a I z₀ 0 = z₀ ∧
      traj R a I z₀ 2 = step (R 1) (a 1) (I 1) (step (R 0) (a 0) (I 0) z₀) := by
  rw [traj_succ, traj_succ, traj_zero]
  exact ⟨rfl, rfl⟩

-- With fecundity `1` and no attack, the state `(1, I)` is fixed, so its Dirac mass is invariant.
example (I : ℝ) :
    IsInvariant (Measure.dirac ((fun _ => 1, fun _ => 0, I) : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ))
      (Measure.dirac ((fun _ => 1, I) : (Fin 1 → ℝ) × ℝ)) := by
  have hm : Measurable fun p : ((Fin 1 → ℝ) × ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ =>
      step p.2.1 p.2.2.1 p.2.2.2 p.1 := by
    simp only [step_apply]
    fun_prop
  rw [isInvariant_iff, Measure.dirac_prod_dirac, Measure.map_dirac' hm, step_apply]
  congr 1
  ext i <;> simp

-- Trajectories of two hosts with parameters in `[1, 2]`, `[1, 1]` and `[1, 1]` stay, from
-- generation `4` on, in a compact set of states with parasitoid density at least `1`.
example : ∃ S : Set ((Fin 2 → ℝ) × ℝ), IsCompact S ∧
    ∀ (R a : ℕ → Fin 2 → ℝ) (I : ℕ → ℝ), (∀ t i, R t i ∈ Set.Icc 1 2) →
      (∀ t i, a t i ∈ Set.Icc 1 1) → (∀ t, I t ∈ Set.Icc 1 1) →
      ∀ z₀ : (Fin 2 → ℝ) × ℝ, (∀ i, 0 ≤ z₀.1 i) → 0 ≤ z₀.2 →
        ∀ t, 4 ≤ t → 1 ≤ (traj R a I z₀ t).2 := by
  obtain ⟨S, hS, hsub, h⟩ := exists_isCompact_traj_mem (k := 2) (Rlo := 1) (Rhi := 2)
    (alo := 1) (ahi := 1) (Ilo := 1) (Ihi := 1) one_pos one_pos one_pos
  exact ⟨S, hS, fun R a I hR ha hI z₀ hx hy t ht => (hsub (h R a I hR ha hI z₀ hx hy t ht)).2⟩

end Domains.Biology.Ecology.HoltLawtonParasitoid
