/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.MinimizerDensityLimit
import Domains.Biology.ComputationalBiology.UniversalSetMinimizers

/-! # Boundary cases for the large-window density limit -/

namespace DomainsTest.Biology.ComputationalBiology.MinimizerDensityLimit

open Filter Topology Asymptotics
open Domains.Biology.ComputationalBiology.ModMinimizer
open Domains.Biology.ComputationalBiology.ForwardSchemeDensity
open Domains.Biology.ComputationalBiology.MinimizerDensityLimit
open Domains.Biology.ComputationalBiology.UniversalSetMinimizers

-- Every occurrence of the empty word has the same rank. The floor forces density one.
example {w : ℕ} (hw : 0 < w) :
    HasDensity (minimizerScheme hw (fun _ : Fin 0 → Fin 2 => (0 : ℝ))) 1 := by
  obtain ⟨d, hd, _, hfloor, _⟩ := minimizer_density_large_windows
    (fun _ : Fin 0 → Fin 2 => (0 : ℝ)) (fun _ _ _ => Subsingleton.elim _ _)
  have he : d w = 1 := le_antisymm (le_one_of_hasDensity _ (hd w hw))
    (by simpa using (hfloor w hw).1)
  exact he ▸ hd w hw

-- Binary single letters give a nontrivial limit, independently of the width-one endpoint.
example : ∃ d : ℕ → ℝ, (∀ w (hw : 0 < w), HasDensity
    (minimizerScheme hw (fun x : Fin 1 → Fin 2 => ((x 0).val : ℝ))) (d w)) ∧
    d 2 ≤ d 1 ∧ Tendsto d atTop (𝓝 (1 / 2)) := by
  obtain ⟨d, hd, hm, _, ht⟩ := minimizer_density_large_windows
    (fun x : Fin 1 → Fin 2 => ((x 0).val : ℝ)) (by
      intro x y h
      funext i
      rw [Subsingleton.elim i 0]
      exact Fin.ext (Nat.cast_injective (R := ℝ) h))
  exact ⟨d, hd, hm (by simp) (by simp) (by decide), by simpa using ht⟩

-- A forward scheme can use the letters between empty words even at k = 0.
example : ∃ d : ℕ → ℝ, (∀ w : ℕ, 0 < w → ∃ f : (Fin (w + 0 - 1) → Fin 2) → Fin w,
    IsForward (k := 0) f ∧ HasDensity (k := 0) f (d w)) ∧
    (fun w : ℕ => d w * (w + 1)) =O[atTop] (fun w : ℕ => Real.sqrt w) :=
  exists_forward_densityFactor_isBigO_sqrt (α := Fin 2) (by simp) 0

end DomainsTest.Biology.ComputationalBiology.MinimizerDensityLimit
