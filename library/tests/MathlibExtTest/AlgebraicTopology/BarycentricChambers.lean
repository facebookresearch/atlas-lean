/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.BarycentricChambers
import Mathlib.Tactic

/-! Check a point on a shared edge and two different ways that a pair of triangle cells meet. -/

noncomputable section
open Affine Set BarycentricChamber
open MathlibExt.Analysis.Convex.BarycentricSimplexMesh (child)
namespace BarycentricChamberTest

private def w : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
private lemma mass_one : ∑ i, w i = 1 := by norm_num [w, Fin.sum_univ_three]
private lemma nonneg (i : Fin 3) : 0 ≤ w i := by fin_cases i <;> norm_num [w]

-- The child weights on this wall are (1/4,0,3/4): no weight on the middle prefix.
example : weights (Equiv.refl _) w 0 = 1 / 4 ∧ weights (Equiv.refl _) w 1 = 0 ∧
    weights (Equiv.refl _) w 2 = 3 / 4 := by
  constructor
  · exact (weights_next (Equiv.refl _) w (0 : Fin 2)).trans (by norm_num [w])
  constructor
  · exact (weights_next (Equiv.refl _) w (1 : Fin 2)).trans (by norm_num [w])
  · exact (weights_last (Equiv.refl _) w).trans (by norm_num [w])

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

-- Swapping the tied entries retains the point; swapping a strictly larger entry does not.
example (S : Simplex ℝ E 2) : let x := Finset.univ.affineCombination ℝ S.points w
    x ∈ (child S (Equiv.swap 1 2)).closedInterior ∧
      x ∉ (child S (Equiv.swap 0 1)).closedInterior := by
  intro x
  rw [mem_child_iff _ _ mass_one nonneg, mem_child_iff _ _ mass_one nonneg]
  constructor
  · apply Fin.antitone_iff_succ_le.mpr; intro i; fin_cases i <;> norm_num [w, Equiv.swap_apply_def]
  · intro h; have bad := Fin.antitone_iff_succ_le.mp h (0 : Fin 2)
    norm_num [w, Equiv.swap_apply_def] at bad

-- Identity and the swap of the last two share the first vertex and the full centroid.
-- Swapping the first and last instead leaves only the full centroid.
private lemma cut_examples : cuts (Equiv.refl (Fin 3)) (Equiv.swap 1 2) = {0, 2} ∧
    cuts (Equiv.refl (Fin 3)) (Equiv.swap 0 2) = {2} := by
  constructor <;> ext i <;> fin_cases i <;> rw [mem_cuts] <;> decide

-- Thus the two opposite orderings meet at the full centroid, not along an entire edge.
example (S : Simplex ℝ E 2) : (child S (Equiv.refl _)).closedInterior ∩
    (child S (Equiv.swap 0 2)).closedInterior = {(child S (Equiv.refl _)).points 2} := by
  rw [intersection_hull, shared_vertices, cut_examples.2]; simp

-- All six closed children contain the parent centroid. This checks the factorial count
-- as well as the triangle's strict and tied comparisons above.
example (S : Simplex ℝ E 2) : Nat.card {p : Equiv.Perm (Fin 3) //
    Finset.univ.affineCombination ℝ S.points (fun _ ↦ 1 / 3) ∈ (child S p).closedInterior} = 6 := by
  let v : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hw : ∑ i, v i = 1 := by norm_num [v]
  rw [incident_count S hw (fun _ ↦ by norm_num [v])]
  let a : range v := ⟨v 0, 0, rfl⟩
  let : Unique (range v) := ⟨⟨a⟩, fun ⟨_, i, rfl⟩ ↦ Subtype.ext rfl⟩
  rw [Fintype.prod_unique]; change (Nat.card {i : Fin 3 // v i = v 0}).factorial = 6
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun i : Fin 3 ↦ (rfl : v i = v 0)))]
  rw [Nat.card_fin]; decide

-- Dimension zero has one cell: the drop after its only position is to zero.
example (w : Fin 1 → ℝ) (hw : ∑ i, w i = 1) : weights (Equiv.refl _) w 0 = 1 := by
  exact (weights_last (Equiv.refl _) w).trans (by simpa using hw)

end BarycentricChamberTest
