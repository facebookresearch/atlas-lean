/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.TropicalLaplace

/-! # Tropical Laplace tests in zero and two free dimensions -/

open Domains.Biology.Phylogenetics.TropicalLaplace MeasureTheory ProbabilityTheory

-- Changing every distance by the same amount does not change the chart point.
example : project ![2, 5, 5] = project ![7, 10, 10] := by
  ext j
  fin_cases j <;> norm_num [project]

-- The first entry must take part in the extrema, even when the free entries coincide.
example : tropicalDist ![3, 3] 0 = 3 := by
  norm_num [tropicalDist, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide,
    Finset.sup'_insert, Finset.inf'_insert, max_def, min_def]

example : tropicalDist ![-2, 3] 0 = 5 := by
  norm_num [tropicalDist, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide,
    Finset.sup'_insert, Finset.inf'_insert, max_def, min_def]

example : (∫ x : Fin 0 → ℝ, Real.exp (-tropicalDist x 0 / 2)) = 1 := by
  rw [integral_tropicalLaplace 0 two_pos]
  norm_num

example : (∫ x : Fin 2 → ℝ, Real.exp (-tropicalDist x ![1, -1] / 2)) = 24 := by
  rw [integral_tropicalLaplace _ two_pos]
  norm_num [Nat.factorial]

example : HasLaw (fun x : Fin 2 → ℝ => tropicalDist x 0) (gammaMeasure 2 (1 / 3))
    (volume.withDensity fun x => ENNReal.ofReal (laplaceDensity 0 3 x)) := by
  simpa [one_div] using hasLaw_tropicalDist_laplace (n := 2) (by decide) 0 (σ := 3) (by norm_num)

example : (∫ s : ℝ in Set.Ioi 0, Real.exp (-tropicalDist (s • ![1, 1]) 0 / 2)) = 2 := by
  apply integral_tropicalLaplace_ray _ _ two_pos
  norm_num [tropicalDist, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide,
    Finset.sup'_insert, Finset.inf'_insert, max_def, min_def]
