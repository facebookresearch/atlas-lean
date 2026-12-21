/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.MeetOverAllPaths
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases

/-! # Tests for the meet-over-all-paths comparison -/

open Cslib Cslib.StaticAnalysis Function

private abbrev Bits := Finset (Fin 3)

--   1
--  / \
-- 0   3
--  \ /
--   2
private def diamond : LTS (Fin 4) Unit where
  Tr p _ n := (p = 0 ∧ (n = 1 ∨ n = 2)) ∨ ((p = 1 ∨ p = 2) ∧ n = 3)

private theorem diamond_entry (p : Fin 4) : ¬ diamond.Tr p () 0 := by
  simp [diamond]

private theorem diamond_reach (n : Fin 4) : diamond.CanReach 0 n := by
  fin_cases n
  · exact LTS.CanReach.refl _ _
  · exact ⟨[()], .stepL (by simp [diamond]) .refl⟩
  · exact ⟨[()], .stepL (by simp [diamond]) .refl⟩
  · exact ⟨[(), ()], .stepL (s2 := 1) (by simp [diamond]) (.stepL (by simp [diamond]) .refl)⟩

private theorem diamond_edge_one (p : Fin 4) : diamond.Tr p () 1 ↔ p = 0 := by
  simp [diamond]

private theorem diamond_edge_two (p : Fin 4) : diamond.Tr p () 2 ↔ p = 0 := by
  simp [diamond]

private theorem diamond_edge_three (p : Fin 4) : diamond.Tr p () 3 ↔ p = 1 ∨ p = 2 := by
  simp [diamond]

private def transfers (merge : Bits →o Bits) : Fin 4 → Bits →o Bits :=
  ![OrderHom.const Bits {0}, OrderHom.id, OrderHom.const Bits {1}, merge]

-- The merge emits a new bit only if both branch bits have arrived together.
private def both : Bits →o Bits where
  toFun x := if 0 ∈ x ∧ 1 ∈ x then {2} else ∅
  monotone' x y h := by
    by_cases hx : 0 ∈ x ∧ 1 ∈ x
    · have hy : 0 ∈ y ∧ 1 ∈ y := ⟨h hx.1, h hx.2⟩
      simp [hx, hy]
    · simp [hx]

private theorem diamond_paths_one (merge : Bits →o Bits) (v : Bits) :
    v ∈ pathValues diamond 0 (fun i x => transfers merge i x) {2} 1 ↔ v = {0} := by
  rw [mem_pathValues_of_ne _ _ (by decide : (1 : Fin 4) ≠ 0)]
  simp [diamond_edge_one, pathValues_entry _ _ _ _ diamond_entry, transfers, eq_comm]

private theorem diamond_paths_two (merge : Bits →o Bits) (v : Bits) :
    v ∈ pathValues diamond 0 (fun i x => transfers merge i x) {2} 2 ↔ v = {1} := by
  rw [mem_pathValues_of_ne _ _ (by decide : (2 : Fin 4) ≠ 0)]
  simp [diamond_edge_two, pathValues_entry _ _ _ _ diamond_entry, transfers, eq_comm]

private theorem diamond_paths_merge (merge : Bits →o Bits) :
    pathValues diamond 0 (fun i x => transfers merge i x) {2} 3 = {merge {0}, merge {1}} := by
  ext v
  rw [mem_pathValues_of_ne _ _ (by decide : (3 : Fin 4) ≠ 0)]
  have hmerge (w : Bits) : transfers merge 3 w = merge w := rfl
  simp [diamond_edge_three, or_and_right, exists_or, diamond_paths_one, diamond_paths_two,
    hmerge, eq_comm]

private theorem diamond_map (merge : Bits →o Bits) (x : Fin 4 → Bits) :
    forwardMap diamond 0 (transfers merge) {2} diamond_reach x =
      ![{0}, x 0, {1}, merge (x 1 ⊔ x 2)] := by
  have h1 : predecessors diamond 1 = {0} := by
    ext p
    simp [diamond_edge_one]
  have h3 : predecessors diamond 3 = {1, 2} := by
    ext p
    simp [diamond_edge_three]
  funext n
  fin_cases n
  · change forwardMap diamond 0 (transfers merge) {2} diamond_reach x 0 = {0}
    rw [forwardMap_entry]
    rfl
  · change forwardMap diamond 0 (transfers merge) {2} diamond_reach x 1 = x 0
    rw [forwardMap_of_ne _ _ _ _ (by decide : (1 : Fin 4) ≠ 0)]
    simp [h1, transfers]
  · change forwardMap diamond 0 (transfers merge) {2} diamond_reach x 2 = {1}
    rw [forwardMap_of_ne _ _ _ _ (by decide : (2 : Fin 4) ≠ 0)]
    rfl
  · change forwardMap diamond 0 (transfers merge) {2} diamond_reach x 3 = merge (x 1 ⊔ x 2)
    rw [forwardMap_of_ne _ _ _ _ (by decide : (3 : Fin 4) ≠ 0)]
    simp [h3, transfers]

private def solution (merge : Bits →o Bits) : Fin 4 → Bits :=
  ![{0}, {0}, {1}, merge ({0} ⊔ {1})]

-- The equations force each coordinate, so this hand-computed fixed point is least.
private theorem diamond_least (merge : Bits →o Bits) :
    IsLeast (fixedPoints (forwardMap diamond 0 (transfers merge) {2} diamond_reach))
      (solution merge) := by
  constructor
  · show forwardMap diamond 0 (transfers merge) {2} diamond_reach (solution merge) = solution merge
    rw [diamond_map]
    rfl
  · intro x hx
    have heq : forwardMap diamond 0 (transfers merge) {2} diamond_reach x = x := hx
    rw [diamond_map] at heq
    have h0 : x 0 = {0} := (congrFun heq 0).symm
    have h1 : x 1 = {0} := (congrFun heq 1).symm.trans h0
    have h2 : x 2 = {1} := (congrFun heq 2).symm
    have h3 : x 3 = merge ({0} ⊔ {1}) := by
      rw [← h1, ← h2]
      exact (congrFun heq 3).symm
    intro n
    fin_cases n
    · exact h0.ge
    · exact h1.ge
    · exact h2.ge
    · exact h3.ge

-- Without distributivity, each path emits nothing but the fixed point emits bit 2.
example :
    IsLUB (pathValues diamond 0 (fun i x => transfers both i x) {2} 3) ∅ ∧
    IsLeast (fixedPoints (forwardMap diamond 0 (transfers both) {2} diamond_reach))
      (solution both) ∧ (solution both) 3 = {2} ∧ (∅ : Bits) < {2} := by
  refine ⟨?_, diamond_least both, by decide, by decide⟩
  rw [diamond_paths_merge, show both {0} = ∅ by decide, show both {1} = ∅ by decide]
  simp

-- With the identity at the merge, the two paths give bits 0 and 1 separately,
-- and their join agrees with the independently computed fixed point.
example :
    IsLUB (pathValues diamond 0 (fun i x => transfers OrderHom.id i x) {2} 3)
      ({0} ⊔ {1}) ∧
    IsLeast (fixedPoints (forwardMap diamond 0 (transfers OrderHom.id) {2} diamond_reach))
      (solution OrderHom.id) ∧ (solution OrderHom.id) 3 = {0, 1} := by
  refine ⟨?_, diamond_least OrderHom.id, by decide⟩
  rw [diamond_paths_merge]
  exact isLUB_pair

private def looping : LTS (Fin 2) Unit := ⟨fun _ _ n => n = 1⟩

private def increment (i : Fin 2) (x : Fin 3) : Fin 3 :=
  if i = 0 then x else ![1, 2, 2] x

-- Traversing the loop changes the path join: the direct path gives 1, then a loop gives 2.
example : IsLUB (pathValues looping 0 increment 0 1) (2 : Fin 3) := by
  have h0 : (0 : Fin 3) ∈ pathValues looping 0 increment 0 0 := by
    rw [pathValues_entry _ _ _ _ (fun _ => by simp [looping])]
    decide
  have h1 : (1 : Fin 3) ∈ pathValues looping 0 increment 0 1 :=
    (mem_pathValues_of_ne _ _ (by decide)).2 ⟨0, by simp [looping], 0, h0, by decide⟩
  have h2 : (2 : Fin 3) ∈ pathValues looping 0 increment 0 1 :=
    (mem_pathValues_of_ne _ _ (by decide)).2 ⟨1, by simp [looping], 1, h1, by decide⟩
  exact ⟨fun x _ => Fin.le_last x, fun _ h => h h2⟩

-- Client of the comparison: in the distributive diamond, the two witness vectors coincide.
example : ∃ x : Fin 4 → Bits,
    IsLeast (fixedPoints (forwardMap diamond 0 (transfers OrderHom.id) {2} diamond_reach)) x ∧
    ∀ n, IsLUB (pathValues diamond 0 (fun i a => transfers OrderHom.id i a) {2} n) (x n) := by
  obtain ⟨mfp, mop, hfp, hpaths, -, heq⟩ :=
    meet_over_all_paths_le_fixed_point diamond 0 (transfers OrderHom.id) {2}
      diamond_entry diamond_reach
  have hdistrib (n : Fin 4) (x y : Bits) :
      transfers OrderHom.id n (x ⊔ y) =
        transfers OrderHom.id n x ⊔ transfers OrderHom.id n y := by
    fin_cases n <;> simp [transfers]
  exact ⟨mfp, hfp, heq hdistrib ▸ hpaths⟩
