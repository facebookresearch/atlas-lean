/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.VertexModelEnergy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Concrete single-cell energies and shared-junction counts for two adjacent squares. -/

@[expose] public section

open EpithelialVertexModel Complex
open scoped NNReal

attribute [local instance] Complex.finrank_real_complex_fact

private def unitCell : Mesh 1 4 := ⟨fun _ => 1, fun _ => ⟨id⟩⟩
private noncomputable def positions : Fin 4 → ℂ := ![0, 1, 1 + I, I]
private noncomputable def material (g : ℝ≥0) : Material := ⟨1, 2, by norm_num, g⟩

private theorem area_one (i : Fin 1) : (unitCell.cellPolygon positions i).shoelaceArea = 1 := by
  change (⟨positions⟩ : Polygon ℂ 4).shoelaceArea = 1
  norm_num [Polygon.shoelaceArea, positions, Fin.sum_univ_succ, finRotate_apply, Complex.areaForm,
    Complex.mul_im]

private theorem perimeter_four (i : Fin 1) :
    (unitCell.cellPolygon positions i).cyclicPerimeter = 4 := by
  change (⟨positions⟩ : Polygon ℂ 4).cyclicPerimeter = 4
  norm_num [Polygon.cyclicPerimeter, positions, Fin.sum_univ_succ, finRotate_apply, Complex.dist_eq]

-- The unit square, with its counterclockwise boundary, is a tiling of its closed convex hull.
example : unitCell.IsTilingOf positions (convexHull ℝ (Set.range positions)) := by
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, ?_, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  · change Function.Injective positions
    intro a b h
    fin_cases a <;> fin_cases b <;> norm_num [positions, Complex.ext_iff] at *
  · rw [area_one]
    norm_num
  · change ∀ j k : Fin 4, 0 ≤ Complex.orientation.areaForm
      (positions (finRotate 4 j) - positions j) (positions k - positions j)
    intro j k
    fin_cases j <;> fin_cases k <;>
      norm_num [positions, finRotate_apply, Complex.areaForm, Complex.mul_im]
  · change (⋃ _ : Fin 1, convexHull ℝ (Set.range positions)) = _
    apply Set.ext
    intro x
    exact ⟨fun hx => (Set.mem_iUnion.1 hx).elim fun _ h => h,
      fun hx => Set.mem_iUnion.2 ⟨(0 : Fin 1), hx⟩⟩

-- An unmatched perimeter costs nothing when its modulus vanishes, but costs one at modulus two.
example : unitCell.preferredEnergy (fun _ => material 0) (fun _ => 5) positions = 0 := by
  norm_num [Mesh.preferredEnergy, area_one, perimeter_four, material]

example : unitCell.preferredEnergy (fun _ => material 2) (fun _ => 5) positions = 1 := by
  norm_num [Mesh.preferredEnergy, area_one, perimeter_four, material]

example : IsMinOn (unitCell.preferredEnergy (fun _ => material 2) (fun _ => 4)) Set.univ
    positions := by
  apply Mesh.isMinOn_preferredEnergy_of_targets
  · exact area_one
  · exact fun i _ => perimeter_four i

-- Signed junction tension can make the unshifted energy negative, even on a genuine square.
example : unitCell.energy (fun _ => material 0) (fun _ => -1) positions = -8 := by
  have edges : unitCell.junctions = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} := by decide
  simp only [Mesh.energy, area_one, perimeter_four, edges]
  norm_num [material, Finset.sum_insert, junctionLength, positions, Sym2.lift_mk, Complex.dist_eq,
    Sym2.eq_iff]

-- For matched perimeter tension, a singly incident side contributes one extra line term.
example : unitCell.energy (fun _ => material 1) (fun _ => -4) positions = -24 ∧
    unitCell.preferredEnergy (fun _ => material 1) (fun _ => 4) positions - 1 / 2 * 4 ^ 2 = -8 := by
  have honce : ∀ e ∈ unitCell.junctions, unitCell.sideCount e = 1 := by decide
  have edges : (unitCell.junctions.filter fun e => unitCell.sideCount e = 1) =
      {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} := by decide
  have boundary : (∑ e ∈ unitCell.junctions with unitCell.sideCount e = 1,
      (-4 : ℝ) * junctionLength positions e) = -16 := by
    rw [edges]
    norm_num [Finset.sum_insert, junctionLength, positions, Sym2.lift_mk, Complex.dist_eq,
      Sym2.eq_iff]
  have hp : unitCell.preferredEnergy (fun _ => material 1) (fun _ => 4) positions = 0 := by
    norm_num [Mesh.preferredEnergy, area_one, perimeter_four, material]
  constructor
  · rw [unitCell.energy_eq_preferredEnergy_sub_add_boundary (fun _ => material 1) (fun _ => -4)
      (fun _ => 4) positions (fun e he => .inl (honce e he)) (by intros; norm_num [material]),
      hp, boundary]
    norm_num [material]
  · norm_num [hp]

private def strip : Mesh 2 6 where
  extra := fun _ => 1
  boundary := ![⟨![0, 1, 4, 3]⟩, ⟨![1, 2, 5, 4]⟩]

-- The common side occurs with opposite orientations, but is only one of seven junctions.
example : strip.junction ⟨0, 1⟩ = strip.junction ⟨1, 3⟩ := by decide
example : strip.junctions.card = 7 := by decide
-- Only the six outside edges contribute to the free-boundary correction.
example : (strip.junctions.filter fun e => strip.sideCount e = 1).card = 6 := by decide
example : (Finset.univ.filter fun s : strip.Side => strip.junction s = s(1, 4)).card = 2 := by
  decide
example : (Finset.univ.filter fun s : strip.Side => strip.junction s = s(0, 1)).card = 1 := by
  decide

example : shapeIndex ⟨1, by norm_num⟩ 4 = 4 ∧ shapeIndex ⟨9, by norm_num⟩ 12 = 4 := by
  have h : Real.sqrt 9 = 3 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [shapeIndex, h]
