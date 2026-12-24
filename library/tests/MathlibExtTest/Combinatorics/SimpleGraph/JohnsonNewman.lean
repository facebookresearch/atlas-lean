/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.JohnsonNewman
import Mathlib.LinearAlgebra.Matrix.Notation

namespace JohnsonNewmanTest
open SimpleGraph SimpleGraph.JohnsonNewman Matrix Polynomial
open scoped Matrix BigOperators

-- Subdivide the three spokes of a claw: the bipartition has labels 0–3
-- on one side, and 4–6 on the other. Complementing each of the three
-- two-subsets of {0,1,2,3} gives a six-cycle and one isolated vertex.
private abbrev claw : SimpleGraph (Fin 7) := SimpleGraph.fromRel (fun i j =>
  i.val < 4 ∧ 4 ≤ j.val ∧ (i.val = 0 ∨ i.val + 3 = j.val))
private abbrev hex : SimpleGraph (Fin 7) := SimpleGraph.fromRel (fun i j =>
  i.val < 4 ∧ 4 ≤ j.val ∧ i.val ≠ 0 ∧ i.val + 3 ≠ j.val)
private def switch : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of (fun i j =>
  if i.val < 4 ∧ j.val < 4 then 1 / 2 - (if i = j then 1 else 0)
  else if i = j then 1 else 0)
private theorem positive : GeneralizedCospectral claw hex :=
  of_rational_regular claw hex switch (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : (clawᶜ.adjMatrix ℝ).charpoly = (hexᶜ.adjMatrix ℝ).charpoly := positive.2
example : ¬ Nonempty (claw ≃g hex) := by
  rintro ⟨e⟩
  have src : claw.degree 0 = 3 := by decide +kernel
  have dst : ∀ i, hex.degree i ≠ 3 := by decide +kernel
  exact dst (e 0) ((e.degree_eq 0).trans src)
example : ∀ k, walkTotal claw k = walkTotal hex k := walks_equal positive

-- K₁,₄ and C₄ plus an isolated vertex have the same ordinary spectrum.
-- Give an exact similarity witness, without assuming its row sums are one.
private abbrev star₄ : SimpleGraph (Fin 5) := SimpleGraph.fromRel (fun i _ => i = 0)
private abbrev square : SimpleGraph (Fin 5) := SimpleGraph.fromRel (fun i j =>
  i.val < 4 ∧ j.val < 4 ∧ ((i.val + 1) % 4 = j.val))
private def changeBasis : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1, 0, 1, 0, 0; 1/2, 1/2, -1/2, 1/2, 0; -1/2, 1, 1/2, 0, 0; 0, 0, 0, 1, 1; 0, 1/2, 0, 1/2, -1]
private def back : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1/2, 3/4, -1/4, -1/4, -1/4; 0, 3/4, 3/4, -1/4, -1/4; 1/2, -3/4, 1/4, 1/4, 1/4;
    0, -1/4, -1/4, 3/4, 3/4; 0, 1/4, 1/4, 1/4, -3/4]
private theorem sameOrdinary : (star₄.adjMatrix ℚ).charpoly = (square.adjMatrix ℚ).charpoly := by
  have intertwine : star₄.adjMatrix ℚ * changeBasis = changeBasis * square.adjMatrix ℚ := by
    decide +kernel
  have inv : changeBasis * back = 1 := by decide +kernel
  have similar := congrArg (· * back) intertwine
  rw [Matrix.mul_assoc, inv, Matrix.mul_one] at similar
  rw [similar, charpoly_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.mp inv, Matrix.one_mul]
example : (star₄.adjMatrix ℝ).charpoly = (square.adjMatrix ℝ).charpoly := by
  have mapA (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] :
      (G.adjMatrix ℚ).map (Rat.castHom ℝ) = G.adjMatrix ℝ := by
    ext i j; by_cases e : G.Adj i j <;> simp [adjMatrix_apply, e]
  rw [← mapA, ← mapA, charpoly_map, charpoly_map, sameOrdinary]
example : walkTotal star₄ 2 = 20 ∧ walkTotal square 2 = 16 := by decide +kernel
example : ¬ GeneralizedCospectral star₄ square := by
  intro h; exact (by decide +kernel : walkTotal star₄ 2 ≠ walkTotal square 2) (walks_equal h 2)

-- The two-sided version compares different label types directly. On singletons
-- the all-ones change of coordinates itself witnesses the criterion.
example : GeneralizedCospectral (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph Unit) := by
  apply (generalized_iff_two_sided _ _).mpr
  refine ⟨Matrix.of (fun _ _ => (1 : ℝ)), ?_, ?_, ?_, ?_⟩
  · ext i j; simp [Matrix.mul_apply]
  · ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j]
  · ext i; simp [Matrix.mulVec, dotProduct]
  · simp [adjMatrix_bot]

-- Different orders cannot satisfy the criterion, including the boundary at zero.
example : ¬ GeneralizedCospectral (⊥ : SimpleGraph (Fin 0)) (⊥ : SimpleGraph (Fin 1)) := by
  intro h; have e := congrArg natDegree h.1; simp only [charpoly_natDegree_eq_dim] at e; simp at e

end JohnsonNewmanTest
