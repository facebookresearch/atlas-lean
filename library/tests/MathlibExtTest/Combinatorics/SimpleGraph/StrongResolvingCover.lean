/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.StrongResolvingCover

open Finset SimpleGraph SimpleGraph.StrongMetric

-- Two adjacent centers (0 and 1) each have two leaves. Putting one leaf landmark on each side,
-- here 2 and 4, distinguishes all six distance vectors, but leaves 3 and 5 mutually maximally
-- distant.
private def branch (i j : Fin 6) := (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨
  (i = 1 ∧ (j = 4 ∨ j = 5))
private instance : DecidableRel branch := fun i j => inferInstanceAs (Decidable
  ((i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ (i = 1 ∧ (j = 4 ∨ j = 5))))
private abbrev bush := SimpleGraph.fromRel branch
private instance : DecidableRel bush.Adj := fun i j => inferInstanceAs
  (Decidable (i ≠ j ∧ (branch i j ∨ branch j i)))

private def d (i j : Fin 6) : ℕ := if i = j then 0 else if bush.Adj i j then 1 else
  if i.val < 2 ∨ j.val < 2 ∨ (i.val < 4 ↔ j.val < 4) then 2 else 3
private lemma cert : tableCheck bush d = true := by decide +kernel
private lemma connected : bush.Connected := ((tableCheck_spec bush d).mp cert).1
private abbrev pair : Finset (Fin 6) := {2, 4}

example : (∀ x y : Fin 6, x ≠ y → ∃ w ∈ pair, bush.dist x w ≠ bush.dist y w) ∧
    ¬Generator bush pair := by
  constructor
  · simp only [← ((tableCheck_spec bush d).mp cert).2]; decide +kernel
  · rw [← coverCheck_spec bush cert]; decide +kernel

-- The displayed pair is minimum even for ordinary resolution: every smaller set fails.
example : IsLeast {k : ℕ | ∃ S : Finset (Fin 6), S.card = k ∧
    ∀ x y, x ≠ y → ∃ w ∈ S, bush.dist x w ≠ bush.dist y w} 2 := by
  simp only [← ((tableCheck_spec bush d).mp cert).2]
  constructor
  · exact ⟨pair, by decide, by decide +kernel⟩
  · rintro k ⟨S, rfl, ok⟩
    have bound : ∀ S : Finset (Fin 6), (∀ x y, x ≠ y → ∃ w ∈ S, d x w ≠ d y w) →
        2 ≤ S.card := by decide +kernel
    exact bound S ok

example : Generator bush ({2, 3, 4} : Finset (Fin 6)) ∧
    ¬Generator bush ({0, 1, 2} : Finset (Fin 6)) := by
  simp only [← coverCheck_spec bush cert]; decide +kernel

example : dimension bush = 3 := by
  have tree : bush.IsTree := isTree_iff_connected_and_card.mpr ⟨connected, by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide +kernel⟩
  rw [tree_dimension bush tree, Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel

-- A false table cannot certify a graph: the constant-zero proposal has no descending
-- neighbor for distinct endpoints. Direct distance evaluation agrees on a geodesic of length 3.
example : tableCheck bush (fun _ _ => 0) = false ∧ distance bush 3 5 = 3 ∧
    distance bush 0 3 = 1 := by decide +kernel

-- K₄ has every distinct pair mutually maximal (all endpoints are true twins). The singleton
-- graph has no pair to resolve and the empty set is optimal there.
example : dimEval (⊤ : SimpleGraph (Fin 4)) = 3 ∧ dimEval (⊥ : SimpleGraph (Fin 1)) = 0 := by
  decide +kernel

-- K₄ minus the edge 2--3: omitting 0,1 misses an *adjacent* true-twin pair, not an edge
-- of the ordinary complement. Omitting 2,3 misses the nonadjacent pair. A mixed pair works.
private abbrev diamond : SimpleGraph (Fin 4) := fromRel fun x y => x.val < 2 ∨ y.val < 2
private instance : DecidableRel diamond.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ ((x.val < 2 ∨ y.val < 2) ∨ (y.val < 2 ∨ x.val < 2))))
private def diamondDist (x y : Fin 4) : ℕ := if x = y then 0 else if diamond.Adj x y then 1 else 2

example : tableCheck diamond diamondDist = true ∧ coverCheck diamond diamondDist {2, 3} = false ∧
    coverCheck diamond diamondDist {0, 1} = false ∧ coverCheck diamond diamondDist {0, 2} = true ∧
    dimEval diamond = 2 := by decide +kernel

example : twinFreeNumber diamond = 2 := by
  obtain ⟨h, eq⟩ := (tableCheck_spec diamond diamondDist).mp (by decide +kernel)
  have opt := diameter_two_dimension diamond h (by simp only [← eq]; decide +kernel)
  have dim : dimension diamond = 2 := (dimEval_spec diamond h).symm.trans
    (by exact_mod_cast (show dimEval diamond = 2 by decide +kernel))
  rw [dim, Fintype.card_fin] at opt
  have sum : (2 : ℕ) + twinFreeNumber diamond = 4 := by exact_mod_cast opt
  omega
