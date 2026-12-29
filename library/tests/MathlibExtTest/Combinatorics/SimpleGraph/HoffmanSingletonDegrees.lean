/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.HoffmanSingletonDegrees
import Mathlib.Combinatorics.SimpleGraph.Star

namespace HoffmanSingletonDegreesTest
open SimpleGraph MooreDegrees Polynomial

-- These are arithmetic witnesses, not existence tests for graphs.
example : check 2 2 2 && check 3 5 4 && check 7 28 21 && check 57 1729 1520 := by decide +kernel
example : check 3 4 5 = false ∧ check 57 1520 1729 = false := by decide +kernel
example : check 21 243 198 = false := by decide +kernel

-- k=21 passes the square-discriminant test: 4·21−3 = 81. The trace nevertheless
-- requires divisibility by 9, incompatible with 9 not dividing 15.
example : ¬∃ f g : ℕ, ((f : ℝ) - g) * Real.sqrt (4 * (21 : ℝ) - 3) = 21 * (21 - 2) := by
  rintro ⟨f, g, tr⟩
  have impossible := degree_sieve (by decide : 2 ≤ 21) tr
  exact (by decide : ¬(21 = 2 ∨ 21 = 3 ∨ 21 = 7 ∨ 21 = 57)) impossible

-- Seventeen is of the form k²+1, but no diameter-two Moore graph has that order.
example (G : SimpleGraph (Fin 17)) : ¬MetaMathlibExt.IsMooreGraph G 2 := by
  classical
  intro h; obtain ⟨k, sr, allowed⟩ := hoffman_singleton h
  have size := sr.card; rw [Fintype.card_fin] at size
  rcases allowed with rfl | rfl | rfl | rfl <;> norm_num at size

-- At degree 57 the polynomial is forced, *if* the graph exists. The comparison
-- uses the characteristic polynomial of the actual adjacency matrix.
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : MetaMathlibExt.IsMooreGraph G 2) (v : V) (deg : G.degree v = 57) :
    Fintype.card V = 3250 ∧ (G.adjMatrix ℂ).charpoly =
      (X - C 57) * (X - C 7) ^ 1729 * (X - C (-8)) ^ 1520 := by
  obtain ⟨k, f, g, sr, ok, char⟩ := certified_profile h
  have kval := sr.regular v; rw [deg] at kval; subst k
  obtain ⟨two, total, tr⟩ := (check_iff ..).mp ok
  have table := profiles two total tr
  simp at table; obtain ⟨rfl, rfl⟩ := table
  have sq : Real.sqrt 225 = 15 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr
    (by norm_num)
  refine ⟨by simpa using sr.card, ?_⟩
  norm_num [root, sq] at char ⊢; exact char

-- A four-cycle fails the uniqueness of the common neighbor of opposite vertices.
example : ¬MetaMathlibExt.IsMooreGraph (cycleGraph 4) 2 := by
  intro h; have uniq := (local_routes h (by decide : (0 : Fin 4) ≠ 2)).2 (by decide +kernel)
  have one : (1 : Fin 4) ∈ (cycleGraph 4).commonNeighbors 0 2 := ⟨by decide, by decide⟩
  have three : (3 : Fin 4) ∈ (cycleGraph 4).commonNeighbors 0 2 := ⟨by decide, by decide⟩
  exact (by decide : (1 : Fin 4) ≠ 3) (uniq.unique one three)

-- A star has unique common neighbors for distinct nonadjacent pairs, but the
-- metric/girth assumptions must not be weakened to those local counts alone.
private abbrev claw := starGraph (0 : Fin 4)
private instance instDecidableRelClawAdj : DecidableRel claw.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (x = 0 ∨ y = 0)))
example : (∀ a b : Fin 4, claw.Adj a b → ¬∃ v, claw.Adj a v ∧ claw.Adj b v) ∧
    (∀ a b : Fin 4, a ≠ b → ¬claw.Adj a b → ∃! v, claw.Adj a v ∧ claw.Adj b v) ∧
    ¬MetaMathlibExt.IsMooreGraph claw 2 := by
  refine ⟨by decide +kernel, by unfold ExistsUnique; decide +kernel, ?_⟩
  intro h; obtain ⟨k, _, sr⟩ := parameters h
  have a := sr.regular 0; have b := sr.regular 1
  rw [show claw.degree 0 = 3 by decide +kernel] at a
  rw [show claw.degree 1 = 1 by decide +kernel] at b; omega

end HoffmanSingletonDegreesTest
