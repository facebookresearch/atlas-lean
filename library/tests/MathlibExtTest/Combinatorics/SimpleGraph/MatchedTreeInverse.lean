/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.MatchedTreeInverse
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases

namespace MatchedTreeInverseTest
open SimpleGraph SimpleGraph.MatchedTreeInverse Matrix

private abbrev T (n : ℕ) := pathGraph (2 * n)
private instance (n : ℕ) : DecidableRel (T n).Adj := fun u v =>
  decidable_of_iff _ (pathGraph_adj (u := u) (v := v)).symm

-- Pair 01, 23, ... along the path, using its original labels.
private def pairs (n : ℕ) : (T n).Subgraph where
  verts := Set.univ
  Adj x y := x ≠ y ∧ x.val / 2 = y.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  adj_sub := by
    intro a b h
    obtain ⟨ne, eq⟩ := h
    have diff : a.val ≠ b.val := fun e => ne (Fin.ext e)
    exact pathGraph_adj.mpr (by omega)
  edge_vert := fun _ => trivial
private instance (n : ℕ) : DecidableRel (pairs n).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ x.val / 2 = y.val / 2))
private theorem matched (n : ℕ) : (pairs n).IsPerfectMatching := by
  apply Subgraph.isPerfectMatching_iff.mpr; intro a
  let b : Fin (2 * n) := ⟨if a.val % 2 = 0 then a.val + 1 else a.val - 1, by split <;> omega⟩
  refine ⟨b, ?_, ?_⟩
  · change a ≠ b ∧ a.val / 2 = b.val / 2
    constructor
    · intro eq; have h := congrArg Fin.val eq; dsimp [b] at h; split at h <;> omega
    · dsimp [b]; split <;> omega
  · intro c h; obtain ⟨ne, eq⟩ := h; apply Fin.ext
    have d : a.val ≠ c.val := fun e => ne (Fin.ext e)
    dsimp [b]; split <;> omega

-- On P₄ a new edge appears between the ends, but the old middle edge disappears.
example : pathMatrix (pairs 2) 0 1 = 1 ∧ pathMatrix (pairs 2) 0 3 = -1 ∧
    pathMatrix (pairs 2) 1 2 = 0 ∧ pathMatrix (pairs 2) 0 0 = 0 := by decide +kernel
example : (inverseGraph (pairs 2)).Adj 0 3 ∧ ¬(inverseGraph (pairs 2)).Adj 1 2 := by
  decide +kernel
example : (T 2).map (partner (matched 2)) ≤ inverseGraph (pairs 2) :=
  spanning_copy (T := T 2) (M := pairs 2) (isTree_pathGraph_add_one 3) (matched 2)
example : ((T 2).adjMatrix ℚ)⁻¹ 0 3 = -1 := by
  rw [inverse_over (T := T 2) (M := pairs 2) ℚ (isTree_pathGraph_add_one 3) (matched 2)]
  change ((pathMatrix (pairs 2) 0 3 : ℤ) : ℚ) = -1
  exact_mod_cast (by decide +kernel : pathMatrix (pairs 2) 0 3 = -1)

-- One sign per vertex, shared by every pair: flip 2 and 3 but not 0 and 1.
private def sign (v : Fin 4) : ℤ := if v.val < 2 then 1 else -1
example : diagonal sign * pathMatrix (pairs 2) * diagonal sign =
    (inverseGraph (pairs 2)).adjMatrix ℤ := by
  ext i j; rw [mul_diagonal, diagonal_mul]; fin_cases i <;> fin_cases j <;> decide +kernel

-- An alternating five-edge path changes sign twice. Neither an unmatched start nor an
-- unmatched end qualifies merely because successive flags alternate.
example : pathMatrix (pairs 3) 0 5 = 1 := by decide +kernel
example : accepts true [false, true, false] = false ∧ accepts true [true, false] = false := by
  decide

-- Even on one edge, using an empty (nonperfect) matching gives a zero path entry,
-- whereas the true inverse has a one there. The perfect-matching hypothesis matters.
private abbrev emptyPair : (T 1).Subgraph := ⊥
private instance : DecidableRel emptyPair.Adj := fun _ _ => isFalse id
example : pathMatrix emptyPair 0 1 = 0 ∧ ((T 1).adjMatrix ℤ)⁻¹ 0 1 = 1 := by
  constructor
  · decide +kernel
  · rw [on_edge (T := T 1) (M := pairs 1) (isTree_pathGraph_add_one 1) (matched 1)
        (by decide : (T 1).Adj 0 1)]
    decide

end MatchedTreeInverseTest
