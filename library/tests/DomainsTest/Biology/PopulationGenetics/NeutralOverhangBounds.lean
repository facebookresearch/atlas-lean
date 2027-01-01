/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.NeutralOverhangBounds

/-! The cutoff and no-indel fallback tests are deterministic; the half-retention midpoint assumes
jointly independent, measurable site indicators of common rate `0 < ρ < 1` on a probability space. -/

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.GeometricIntergapLengthsWanted
open WantedExt.Biology.NeutralOverhangBoundsWanted

-- A first indel at index two is the third site counted; no indel gives the fallback value one.
example : neutralDistance (fun n (_ : Unit) => decide (n = 2)) () = 3 := by
  norm_num [neutralDistance, intergapLength, hittingAfter]
  change (2 : ℝ) + 1 = 3
  norm_num

example : neutralDistance (fun _ (_ : Unit) => false) () = 1 := by
  simp [neutralDistance, intergapLength, hittingAfter]

-- Adding one excess segment exactly at the cutoff contributes one, regardless of the fitted scale.
example (C : ℝ) (ρ : unitInterval) :
    excessCount (fun n => neutralHistogram C ρ n + if n = 5 then 1 else 0) C ρ 5 = 1 := by
  unfold excessCount
  rw [tsum_eq_single 5]
  · simp
  · intro n hn
    simp [hn]

-- Two segments of length five contribute six sites after a two-site correction, not ten.
example : purifiedMass (fun n => if n = 5 then 2 else 0) (fun _ => 2) 5 = 6 ∧
    purifiedMass (fun n => if n = 5 then 2 else 0) (fun _ => 2) 6 = 0 := by
  constructor <;> unfold purifiedMass <;> rw [tsum_eq_single 5]
  all_goals first | (intro n hn; simp [hn]) | norm_num

-- Retaining half of the other distance gives the midpoint, without an independence assumption on Z.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 2 → ℕ → Ω → Bool) (ρ : unitInterval) (hρ : 0 < (ρ : ℝ)) (hρ₁ : (ρ : ℝ) < 1)
    (hm : ∀ i n, Measurable (X i n)) (hi : iIndepFun (fun j : Fin 2 × ℕ => X j.1 j.2) P)
    (hp : ∀ i n, P.real {ω | X i n ω = true} = ρ) :
    (∫ ω, allocatedOverhang (X 0) (fun w => neutralDistance (X 1) w / 2) ω ∂P) =
      (1 / (ρ : ℝ)) + (1 / (ρ : ℝ)) / 2 := by
  have side := (neutral_overhang_bounds P X ρ hρ hρ₁ hm hi hp).1
  simp only [allocatedOverhang, integral_add (side 0).1 ((side 1).1.div_const 2),
    integral_div, (side 0).2, (side 1).2]
