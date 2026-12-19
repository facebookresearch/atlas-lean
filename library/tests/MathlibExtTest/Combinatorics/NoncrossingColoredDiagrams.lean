/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.NoncrossingColoredDiagrams
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Noncrossing slots, circular orders, dissection faces, and whole-chain moves -/

namespace NoncrossingColoredDiagrams.Tests

example : ChordsCross (0 : Fin 4) 2 1 3 ∧ ¬ ChordsCross (0 : Fin 4) 1 1 3 := by
  simp only [ChordsCross, Fin.sbtw_iff]
  decide

-- Numbering runs through every color in a block before advancing to the next block.
example {k m : ℕ} (x : Fin k) (c : Fin m) : (slot x c).val = x.val * m + c.val := by
  change c.val + m * x.val = x.val * m + c.val
  rw [Nat.mul_comm m x.val, Nat.add_comm]

-- Two colors joining the same pair of blocks may cross at the level of slots.
example : ChordsCross (slot (0 : Fin 2) (0 : Fin 2)) (slot (1 : Fin 2) (0 : Fin 2))
    (slot (0 : Fin 2) (1 : Fin 2)) (slot (1 : Fin 2) (1 : Fin 2)) := by
  simp only [ChordsCross, Fin.sbtw_iff]
  decide

-- A triangle's three successive boundary colors certify its clockwise face listing.
example (sides : SideColors 3 3) (h : ∀ i, sides s(i, finRotate 3 i) = some i) :
    FaceColors sides Finset.univ := by
  refine ⟨id, Function.injective_id, ?_, ?_, h⟩
  · simp
  · intro i j k hij hjk
    exact Fin.sbtw_iff.mpr (Or.inl ⟨hij, hjk⟩)

-- The underlying graph is the path 0--1--2 with the third color unused.
private def pathMatchings (swapped : Bool) : ColorMatchings 3 3 where
  act := if swapped then ![Equiv.swap 1 2, Equiv.swap 0 1, Equiv.refl _]
    else ![Equiv.swap 0 1, Equiv.swap 1 2, Equiv.refl _]
  involutive := by
    intro c x
    cases swapped <;> fin_cases c <;> fin_cases x <;> rfl

private def coloredPath (swapped : Bool) : ColoredTree 3 3 where
  toColorMatchings := pathMatchings swapped
  tree := by
    have hg : (pathMatchings swapped).graph = SimpleGraph.pathGraph 3 := by
      ext x y
      change (x ≠ y ∧ ∃ c, (pathMatchings swapped).act c x = y) ↔ _
      rw [SimpleGraph.pathGraph_adj]
      revert x y
      cases swapped <;> decide +kernel
    rw [hg]
    exact SimpleGraph.isTree_pathGraph_add_one 2
  separate := by cases swapped <;> decide +kernel

example : (coloredPath false).circularOrder = (finRotate 3).symm := by
  ext x
  fin_cases x <;> rfl

example : (coloredPath true).circularOrder = finRotate 3 := by
  ext x
  fin_cases x <;> rfl

-- All four boundary sides and the diagonal 0--2 are present; 1--3 is absent.
private def cutSquare (e : Sym2 (Fin 4)) : Option (Fin 3) :=
  if e = s(0, 2) then some 0
  else if e = s(0, 1) ∨ e = s(2, 3) then some 1
  else if e = s(1, 2) ∨ e = s(3, 0) then some 2 else none

example : IsFace cutSquare {0, 1, 2} ∧ IsFace cutSquare {0, 2, 3} ∧
    ¬ IsFace cutSquare Finset.univ := by
  let compatible (A : Finset (Fin 4)) := ∀ a ∈ A, ∀ b ∈ A, ∀ c d,
    (cutSquare s(c, d)).isSome → ¬ ChordsCross a b c d
  have cut (A : Finset (Fin 4)) (h : compatible A) (h₁ : 1 ∈ A) (h₃ : 3 ∈ A) : False := by
    apply h 1 h₁ 3 h₃ 0 2 (by decide)
    simp only [ChordsCross, Fin.sbtw_iff]
    decide
  change Maximal compatible {0, 1, 2} ∧ Maximal compatible {0, 2, 3} ∧
    ¬ Maximal compatible Finset.univ
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [compatible, ChordsCross, Fin.sbtw_iff]
    decide +kernel
  · intro A hA hsub v hv
    fin_cases v <;> first | decide | exact (cut A hA (hsub (by decide)) hv).elim
  · simp only [compatible, ChordsCross, Fin.sbtw_iff]
    decide +kernel
  · intro A hA hsub v hv
    fin_cases v <;> first | decide | exact (cut A hA hv (hsub (by decide))).elim
  · intro h
    exact cut _ h.1 (Finset.mem_univ _) (Finset.mem_univ _)

-- Before: 0 --red-- 1 --blue-- 2, with a green branch from 1 to 3.
-- After a right turn: 0 --blue-- 2 --red-- 1. The green edge is still 1--3,
-- not 2--3 as it would be after a global swap of vertices 1 and 2.
private def before : ColorMatchings 4 3 where
  act := ![Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 1 3]
  involutive := by
    intro c x
    fin_cases c <;> fin_cases x <;> rfl

private def afterTurn : ColorMatchings 4 3 where
  act := ![Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 1 3]
  involutive := by
    intro c x
    fin_cases c <;> fin_cases x <;> rfl

private theorem chain (x : Fin 4) : before.OnChain 0 1 0 x ↔ x ≠ 3 := by
  constructor
  · intro hx
    have closed : ∀ u v : Fin 4, u ≠ 3 →
        (before.act 0 u = v ∨ before.act 1 u = v) → v ≠ 3 := by decide +kernel
    induction hx with
    | refl => decide
    | tail _ step ih => exact closed _ _ ih step
  · intro hx
    have h1 : before.OnChain 0 1 0 1 := .single (Or.inl (by decide +kernel))
    have h2 : before.OnChain 0 1 0 2 := h1.tail (Or.inr (by decide +kernel))
    fin_cases x
    · exact .refl
    · exact h1
    · exact h2
    · exact (hx rfl).elim

example : before.TurnsTo afterTurn .right 0 1 0 ∧
    afterTurn.act 2 1 = 3 ∧ afterTurn.act 2 3 = 1 ∧ afterTurn.act 2 2 = 2 := by
  classical
  refine ⟨?_, by decide +kernel⟩
  intro c x
  simp only [chain]
  fin_cases c <;> fin_cases x <;> decide +kernel

end NoncrossingColoredDiagrams.Tests
