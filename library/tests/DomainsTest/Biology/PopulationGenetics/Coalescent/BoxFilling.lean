/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.PopulationGenetics.Coalescent.BoxFilling

/-! # Tests for box-filling coalescence -/

open MeasureTheory Filter Topology
open Domains.Biology.PopulationGenetics.Coalescent.BoxFilling
open MathlibExt.Probability.FellerGenealogy MathlibExt.Probability.InhomogeneousGaltonWatsonTree

-- Merging the boxes two by two doubles every box at every step.
example : boxSize (fun _ _ => 2) 3 5 = 8 := by decide

-- A group of size `0` makes an empty box, and the next group starts at the first unused box:
-- at step `1` box `1` merges boxes `0, 1, 2` of step `0`.
example : boxSize (fun _ i => if i = 0 then 0 else 3) 1 0 = 0 := by decide

example : boxSize (fun _ i => if i = 0 then 0 else 3) 1 1 = 3 := by decide

-- The ancestral tree of a box has as many lineages at the last cut as the box has balls.
example : (ancestralTree (fun _ _ => 2) 3 0).width 3 = 8 := by
  rw [← boxSize_eq_width]
  decide

-- Step `1` leaves box `0` empty and puts one ball in box `1`; at step `2` box `0` merges both.
-- The empty box stays in the ancestral tree as a childless lineage: two lineages at cut `1`,
-- one at cut `2`.
example :
    (ancestralTree (fun n i => if n = 1 then (if i = 0 then 0 else 1) else 2) 2 0).width 1 = 2 ∧
      boxSize (fun n i => if n = 1 then (if i = 0 then 0 else 1) else 2) 2 0 = 1 := by
  decide

-- With groups of size `1` the boxes never change.
private theorem boxSize_one : ∀ n i, boxSize (fun _ _ => 1) n i = 1
  | 0, _ => rfl
  | n + 1, i => by
    simp only [boxSize, Finset.sum_range_one, boxSize_one n]

-- So a process with groups of size `1` is critical.
example : IsCritical (Measure.dirac ()) (fun _ _ _ => 1) := by
  simp [IsCritical, HasGrowthRate, boxSize_one]

-- With groups of size `0` every box is empty from step `1` on, so the process is subcritical.
example : IsSubcritical (Measure.dirac ()) (fun _ _ _ => 0) := by
  refine ⟨0, zero_lt_one, ?_⟩
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hN
  simp [boxSize, ENNReal.zero_rpow_of_pos, Nat.cast_add_one_pos]

-- Two generalized linear-fractional steps with `a = 2` and `b = 1`: `A* = 4` and
-- `B* = 1 · 2 + 1 = 3`.
example {zc θ z : ℝ} (hθ : θ ≠ 0) (hz : z < zc) :
    stepComp (fun _ => thetaMech zc θ 2 1) 2 z = thetaMech zc θ 4 3 z := by
  have h1 : Finset.Icc 1 2 = {1, 2} := by decide
  have h2 : Finset.Ioc 1 2 = {2} := by decide
  have h3 : Finset.Ioc 2 2 = ∅ := by decide
  rw [stepComp_thetaMech (a := fun _ => 2) (b := fun _ => 1) hθ hz 2 (fun _ _ => two_pos)
    (fun _ _ => zero_le_one)]
  norm_num [h1, h2, h3]

-- For `a = b = 1`: `f(z) = (1 + z)² - 1`, `f(0) = 0`, and the first mechanism is
-- `f(z) / f(1) = (2 z + z²) / 3`.
example : (quadMap 1 1)^[2] 0 = 0 := by
  rw [quadMap_iterate]
  norm_num

example (z : ℝ) : quadStep 1 1 0 z = (2 * z + z ^ 2) / 3 := by
  simp only [quadStep, quadMap, Function.iterate_zero, id]
  ring
