/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.RectangularGrid
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

open RectangularGrid Set BoxIntegral Filter
open scoped Topology

private def rect : Box (Fin 2) := ⟨0, ![2, 3], fun i => by fin_cases i <;> norm_num⟩
private def counts : Fin 2 → ℕ := ![2, 3]
private def upperRight (i : Fin 2) : Fin (counts i) :=
  ⟨if i = 0 then 1 else 2, by fin_cases i <;> decide⟩

-- The extreme index (1, 2) gives the upper-right unit cell of the 2-by-3 grid.
example : (gridCell rect counts upperRight).lower = ![1, 2] ∧
    (gridCell rect counts upperRight).upper = ![2, 3] := by
  constructor <;> funext i <;> fin_cases i <;> norm_num [gridCell, rect, counts, upperRight]

-- This unit cell fits inside the rectangle, but starts halfway between two cuts.
private noncomputable def shifted : Box (Fin 2) :=
  ⟨![1/2, 0], ![3/2, 1], fun i => by fin_cases i <;> norm_num⟩

-- Range equality admits the indexed cell and excludes the staggered cell of the same size.
example : ∃ π : Prepartition rect, π.boxes.card = 6 ∧ gridCell rect counts upperRight ∈ π ∧
    shifted ∉ π ∧ ∃ J ∈ π, (0 : Fin 2 → ℝ) ∈ Box.Icc J := by
  obtain ⟨π, -, hgrid, hnum, -, hcov⟩ := exists_partition_of_counts rect counts
    (fun i => by fin_cases i <;> decide)
  obtain ⟨J, hJ, h0⟩ := mem_iUnion₂.mp (hcov rect.lower_mem_Icc)
  refine ⟨π, ?_, ?_, ?_, J, hJ, h0⟩
  · simpa [counts, Fin.prod_univ_two] using hnum
  · change gridCell rect counts upperRight ∈ (π.boxes : Set _)
    rw [hgrid]
    exact Set.mem_range_self upperRight
  · intro hshift
    obtain ⟨j, heq⟩ := hgrid ▸ (show shifted ∈ (π.boxes : Set _) from hshift)
    have h := congrArg (fun B : Box (Fin 2) => B.lower 0) heq
    have hv : ((j 0 : ℕ) : ℝ) = 1/2 := by simpa [gridCell, rect, counts, shifted] using h
    rcases Nat.eq_zero_or_pos (j 0).val with hz | hp
    · norm_num [hz] at hv
    · have h1 : (1 : ℝ) ≤ (j 0 : ℕ) := by exact_mod_cast hp
      linarith

-- Mesh 2 does not divide the long side. The width bounds and grid membership hold together.
example : ∃ (π : Prepartition rect) (m : Fin 2 → ℕ), π.IsPartition ∧ (∀ i, 0 < m i) ∧
    (∀ j, gridCell rect m j ∈ π) ∧
    ∀ J ∈ π, ∀ i, 1 ≤ J.upper i - J.lower i ∧ J.upper i - J.lower i ≤ 2 := by
  obtain ⟨π, hπ, ⟨m, hm, hg⟩, hw, -⟩ := exists_partition_side_between rect (δ := 2) (by norm_num)
    (fun i => by fin_cases i <;> norm_num [rect])
  refine ⟨π, m, hπ, hm, ?_, by simpa using hw⟩
  intro j
  change gridCell rect m j ∈ (π.boxes : Set _)
  rw [hg]
  exact Set.mem_range_self j

-- Closed grid cells really include the original lower corner at each sufficiently small mesh.
example : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (s : Finset (Box (Fin 2))) (m : Fin 2 → ℕ),
    (s : Set _) = range (gridCell rect m) ∧ (0 : Fin 2 → ℝ) ∈ ⋃ J ∈ s, Box.Icc J ∧
    ∀ J ∈ s, δ / 2 ≤ J.upper 0 - J.lower 0 := by
  filter_upwards [eventually_closed_rectangle_partition rect] with δ hδ
  obtain ⟨s, ⟨m, -, hgrid⟩, heq, -, hw⟩ := hδ
  exact ⟨s, m, hgrid, heq.symm ▸ rect.lower_mem_Icc, fun J hJ => (hw J hJ 0).1⟩
