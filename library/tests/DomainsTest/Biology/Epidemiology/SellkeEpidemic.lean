/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SellkeEpidemic
import Mathlib.Tactic.NormNum

open Biology.Epidemiology.Sellke
open Filter Topology
open scoped ENNReal NNReal

noncomputable section

-- An isolated susceptible never crosses a threshold. The minimum includes zero.
example : IsSellke 1 (fun _ : Fin 1 => 0) (fun _ => 1) (fun _ => ∞) (fun _ => ∞) ∅ := by
  simp [IsSellke]

example : 0 ∈ stops 1 (fun _ : Fin 1 => 0) (fun _ => 1) (fun _ => ∞) (Equiv.refl _) := by
  simp [stops, prefixPressure]

-- An index case of zero duration is removed immediately and contributes no pressure.
example : removed (fun _ : Fin 1 => 0) (fun _ => 0) 0 = 1 := by
  simp [removed, state]

example : pressure 1 (fun _ : Fin 1 => 3) (fun _ => 0) (fun _ => 0) 5 = 0 := by
  simp [pressure]

-- A positive-period index case: membership at the left endpoint, removal at the right.
example : state (fun _ : Fin 1 => 1) (fun _ => 0) 0 0 = .infectious ∧
    state (fun _ : Fin 1 => 1) (fun _ => 0) 1 0 = .recovered := by
  simp [state]

-- All initially infective: the sentinel supplies the stopping index.
example : ∃ z, IsLeast (stops 1 (fun _ : Fin 2 => 1) (fun _ => 1) (fun _ => 0)
    (Equiv.refl _)) z ∧ Tendsto (removed (fun _ : Fin 2 => 1) (fun _ => 0)) atTop (𝓝 z) := by
  apply finalSize (seed := Finset.univ) <;> simp [IsSellke, Ordered]

-- The comparison is strict, even at a tie of zero probability.
example : 1 ∉ stops 1 (fun _ : Fin 2 => 1) (fun _ => 1) (fun i => if i = 0 then 0 else 1)
    (Equiv.refl _) := by
  simp [stops, prefixPressure, Fin.exists_fin_two]

-- With one susceptible and one infective both of degree two, the infection rate is four.
private def counts : Counts := Finsupp.single 2 (1, 1)

example : infectionRate 1 counts 2 = 4 ∧ exitRate 1 3 counts = 7 := by
  norm_num [infectionRate, exitRate, counts, Finsupp.support_single]

example : generator 1 3 counts (counts.update 2 (0, 2)) = 4 ∧
    generator 1 3 counts (counts.update 2 (1, 0)) = 3 ∧ generator 1 3 counts counts = -7 := by
  have hn (a : ℕ × ℕ) (ha : a ≠ (1, 1)) : counts ≠ counts.update 2 a := by
    intro he
    exact ha (by simpa [counts] using (congrArg (fun x : Counts => x 2) he).symm)
  have hd : counts.update 2 (0, 2) ≠ counts.update 2 (1, 0) := by
    intro he
    simpa using congrArg (fun x : Counts => x 2) he
  have h₁ := hn (0, 2) (by decide)
  have h₂ := hn (1, 0) (by decide)
  unfold counts at h₁ h₂ hd
  norm_num [generator, h₁, h₂, hd, hd.symm, exitRate, infectionRate, counts, Finsupp.support_single]

-- Degree zero has no force of infection, even in a mixed population.
example (x : Fractions 2) : (field 2 3 x).1 0 = 0 ∧ (field 2 3 x).2 0 = -3 * x.2 0 := by
  simp [field]
