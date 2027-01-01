/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Matching.FineDulmageMendelsohn

open SimpleGraph.FineDM Finset Function
open SimpleGraph.Plummer (neighbors)
namespace FineDMTest

-- In matched coordinates there are three blocks A={0,1}, B={2,3}, C={4}.
-- A points to B and C, but B and C are incomparable. Rename the columns so
-- a correct two-sided implementation cannot just return the row labels twice.
private abbrev I := Fin 5
private def renameCol : Equiv.Perm I := Equiv.swap 0 4
private abbrev raw (x z : I) := x.val / 2 = z.val / 2 ∨ (x = 0 ∧ z = 2) ∨ (x = 1 ∧ z = 4)
private def edge (x y : I) := raw x (renameCol y)
private instance : DecidableRel edge := fun x y => inferInstanceAs (Decidable (raw x (renameCol y)))
private def p : Matching edge := ⟨renameCol, by decide +kernel⟩
private def q : Matching edge := ⟨((Equiv.swap 0 1).trans (Equiv.swap 2 3)).trans renameCol,
  by decide +kernel⟩
private abbrev A : Finset I := {0, 1}
private abbrev B : Finset I := {2, 3}
private abbrev C : Finset I := {4}
private abbrev blocks : Finset (Finset I × Finset I) := {(A, {4, 1}), (B, B), (C, {0})}
example : partition edge p = blocks ∧ partition edge q = blocks ∧ p.val 0 ≠ q.val 0 := by
  decide +kernel
example : flood edge p 0 5 = univ ∧ flood edge p 2 5 = B ∧ flood edge p 4 5 = C := by
  decide +kernel
example : row edge 0 ≤ row edge 2 ∧ ¬row edge 2 ≤ row edge 4 := by
  rw [row_le_iff edge p, row_le_iff edge p, ← flood_iff, ← flood_iff]; decide +kernel
-- The B-right vertices have to be reserved for the B-rows; row 0 cannot use
-- column 2 despite being adjacent to it. Absence of an edge also gives rejection.
example : edge 0 2 ∧ ¬Allowed edge 0 2 := by rw [← isAllowed_iff edge p]; decide +kernel
example : barrier edge p 2 = B ∧ neighbors edge B = B ∧ 0 ∉ B := by decide +kernel
example : ¬edge 0 0 ∧ isAllowed edge p 0 0 = false := by decide +kernel
example : (rotate? edge p [0, 1]).map (fun m => m.val 0) = some 1 ∧
    (rotate? edge p [0, 2]).isNone = true ∧ (rotate? edge p [0, 0]).isNone = true := by
  decide +kernel
example : ∃ M : (SimpleGraph.Plummer.graph edge).Subgraph, M.IsPerfectMatching ∧
    M.Adj (.inl 0) (.inr 1) :=
  (allowed_iff_matching_edge edge ..).mp ((isAllowed_iff edge p ..).mp (by decide +kernel))
-- Exactly the five upper sets of this fork-shaped poset. The two incomparable
-- tight sets B and C both appear; no chain alone could list them all.
private def tightSets := (univ : Finset I).powerset.filter fun S => (neighbors edge S).card = S.card
example : tightSets = {∅, B, C, B ∪ C, univ} := by decide +kernel
example : ∀ x ∈ (B ∪ C) \ B, blockRows edge p x = C := by decide +kernel

-- Count the actual global bijections independently by testing the five-tuples
-- of right partners for injectivity and adjacency: 2 × 2 × 1 = 4, not 2 or 8.
private def assignments := (univ : Finset (I → I)).filter fun f =>
  (∀ x z : I, f x = f z → x = z) ∧ ∀ x, edge x (f x)
private noncomputable def countEquiv : Matching edge ≃ ↥assignments := by
  let f (m : Matching edge) : ↥assignments := ⟨m.val, mem_filter.mpr
    ⟨mem_univ _, (fun _ _ h => m.val.injective h), m.prop⟩⟩
  apply Equiv.ofBijective f; constructor
  · intro u v h; apply Subtype.ext; apply Equiv.ext; intro x
    exact congrFun (congrArg Subtype.val h) x
  · rintro ⟨g, gm⟩; obtain ⟨inj, ok⟩ := (mem_filter.mp gm).2
    exact ⟨⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp (fun _ _ => inj _ _)), ok⟩, rfl⟩
example : Nat.card (Matching edge) = 4 := by
  rw [Nat.card_congr countEquiv, Nat.card_eq_fintype_card, Fintype.card_coe]; decide +kernel

-- All edges can be allowed in a disconnected graph: that does *not* force
-- a single fine block. A missing edge within a block must not be certified either.
private def diag : Matching (fun x y : Fin 2 => x = y) := ⟨Equiv.refl _, fun _ => rfl⟩
example : (partition _ diag).card = 2 ∧ isAllowed _ diag 0 0 = true := by decide +kernel
private abbrev tri (x y : Fin 3) := x = y ∨ x + 1 = y
private def cyclic : Matching tri := ⟨Equiv.refl _, fun _ => Or.inl rfl⟩
example : (partition tri cyclic).card = 1 ∧ isAllowed tri cyclic 0 2 = false ∧
    isAllowed tri cyclic 0 1 = true := by decide +kernel

end FineDMTest
