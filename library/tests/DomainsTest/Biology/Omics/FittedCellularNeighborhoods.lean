/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.FittedCellularNeighborhoods

/-!
# Checks for the fitted cellular-neighbourhood workflow
-/

namespace DomainsTest.Biology.Omics.FittedCellularNeighborhoods

open Finset Domains.Biology.Omics.CellularNeighborhoods

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def positions : Fin 10 → Plane := fun _ => 0

private def oneRegion : Fin 10 → Unit := fun _ => ()

private def fullWindows : Fin 10 → Finset (Fin 10) := fun _ => univ

private def validWindows :
    {W : Fin 10 → Finset (Fin 10) // IsTenCellRegionalWindowFamily positions oneRegion W} :=
  ⟨fullWindows, by constructor <;> simp [fullWindows, oneRegion]⟩

-- Coincident positions do not permit windows to borrow cells from a different region.
example : ¬ IsTenCellRegionalWindowFamily positions (id : Fin 10 → Fin 10) fullWindows := by
  intro h
  exact (by decide : (1 : Fin 10) ≠ 0) (h.same_region 0 1 (mem_univ 1))

private noncomputable def checkFrequencies (f : Fin 10 → EuclideanSpace ℝ (Fin 29))
    (_ : Fin 10) : Fin 10 := by
  classical
  exact if f 0 28 = 1 then 3 else 4

-- Ten occurrences of raw type 28 give frequency one, not a count of ten. The raw type does not
-- remove the cell; the designated fitted cluster does.
example : fittedNeighborhoodLabels (fun _ => 28) validWindows checkFrequencies 4 0 = some 3 := by
  norm_num [fittedNeighborhoodLabels, checkFrequencies, validWindows, fullWindows,
    Function.comp_apply, composition]

example : fittedNeighborhoodLabels (fun _ => 28) validWindows checkFrequencies 3 0 = none := by
  norm_num [fittedNeighborhoodLabels, checkFrequencies, validWindows, fullWindows,
    Function.comp_apply, composition]

-- Each cell takes the fit's label at its own row, not that of an adjacent row.
example : fittedNeighborhoodLabels (fun _ => 0) validWindows (fun _ i => i) 0 1 = some 1 :=
  rfl

-- Ten cells at the origin and one at distance one.
private noncomputable def line : Fin 11 → Plane :=
  fun j => if j = 10 then EuclideanSpace.single 0 1 else 0

private def nearest : Fin 11 → Finset (Fin 11) :=
  fun i => if i = 10 then univ.erase 0 else univ.erase 10

-- A window keeps the ten nearest cells: the far cell is left out of the origin's windows.
example : IsTenCellRegionalWindowFamily line (fun _ => ()) nearest := by
  refine ⟨fun i => ?_, fun i => ?_, fun _ _ _ => rfl, fun i j l hj _ hl => ?_⟩
  · by_cases h : i = 10 <;> simp [nearest, h]
  · by_cases h : i = 10 <;> simp [nearest, h]
  · have h1 : ‖(EuclideanSpace.single 0 1 : Plane)‖ = 1 := by simp
    by_cases hi : i = 10
    · subst hi
      have hl0 : l = 0 := by simpa [nearest] using hl
      subst hl0
      by_cases hj10 : j = 10
      · subst hj10; simp [line]
      · simp [line, hj10, dist_eq_norm, h1]
    · have hl10 : l = 10 := by simpa [nearest, hi] using hl
      subst hl10
      have hj10 : j ≠ 10 := by simpa [nearest, hi] using hj
      simp [line, hi, hj10, dist_eq_norm, h1]

-- A window must contain its own cell.
example : ¬ IsTenCellRegionalWindowFamily (fun _ : Fin 11 => (0 : Plane)) (fun _ => ())
    (fun i => univ.erase i) := fun h => by simpa using h.center_mem 0

-- A window has exactly ten cells.
example : ¬ IsTenCellRegionalWindowFamily (fun _ : Fin 10 => (0 : Plane)) (fun _ => ())
    (fun i => {i}) := fun h => by simpa using h.card_eq 0

end DomainsTest.Biology.Omics.FittedCellularNeighborhoods
