/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ImpartialOrdinalSum

/-! # Boundary cases for the finite colon principle -/

namespace MathlibExtTest.ImpartialOrdinalSum

open MetaMathlibExt.SpragueGrundy

private abbrev Z := nimHeap 0
private abbrev O := nimHeap 1
private noncomputable abbrev D := gameSum O O
private abbrev off : O.Pos := (0 : Fin 2)
private abbrev onHeap : O.Pos := (1 : Fin 2)
private abbrev pair (a b : O.Pos) : D.Pos := (a, b)
private abbrev stack (a : O.Pos) (b : Option O.Pos) : (ordinalSum O O).Pos := (a, b)

local instance instDecidableEqGamePos (G : ImpartialGame) : DecidableEq G.Pos := G.eqDec

-- From the two live heaps there are exactly two options, and no upper move after deletion.
example : (ordinalSum O O).moves (stack onHeap (some onHeap)) =
    {stack off none, stack onHeap (some off)} := by decide

example : (ordinalSum O O).moves (stack off none) = ∅ := by decide

private theorem options_zero : optionNimbers Z Z.start = ∅ := by
  let := Z.eqDec
  have h : Z.moves Z.start = ∅ := by decide
  simp [optionNimbers, h]

private theorem value_zero : nimber Z Z.start = 0 := by
  apply (nimber_eq_iff _ _ _).2
  simp [options_zero]

private theorem options_off : optionNimbers O off = ∅ := by
  have hz : O.moves off = ∅ := by decide
  simp [optionNimbers, hz]

private theorem value_one : nimber O O.start = 1 := by
  have h₀ : nimber O off = 0 := (nimber_eq_iff _ _ _).2 (by simp [options_off])
  have h : O.moves O.start = {off} := by decide
  apply (nimber_eq_iff _ _ _).2
  simp [optionNimbers, h, h₀]

private theorem options_double : optionNimbers D D.start = {1} := by
  have h₀ : D.moves (pair off off) = ∅ := by decide
  have n₀ : nimber D (pair off off) = 0 := (nimber_eq_iff _ _ _).2 (by simp [optionNimbers, h₀])
  have single (p : D.Pos) (h : D.moves p = {pair off off}) : nimber D p = 1 := by
    apply (nimber_eq_iff _ _ _).2
    simp [optionNimbers, h, n₀]
  have hl : nimber D (pair off onHeap) = 1 := single _ (by decide)
  have hr : nimber D (pair onHeap off) = 1 := single _ (by decide)
  have h : D.moves D.start = {pair off onHeap, pair onHeap off} := by decide
  simp [optionNimbers, h, hl, hr]

-- Equal base nimbers (both zero), but the same upper *1 yields respectively 1 and 2.
example : nimber Z Z.start = 0 ∧ nimber D D.start = 0 ∧
    nimber (ordinalSum Z O) (ordinalSum Z O).start = 1 ∧
    nimber (ordinalSum D O) (ordinalSum D O).start = 2 := by
  refine ⟨value_zero, (nimber_eq_iff _ _ _).2 (by simp [options_double]), ?_, ?_⟩
  · change nimber (ordinalSum Z O) (Z.start, some O.start) = 1
    simp [nimber_ordinalSum, options_zero, value_one]
  · change nimber (ordinalSum D O) (D.start, some O.start) = 2
    rw [nimber_ordinalSum, options_double, value_one]
    exact Nat.nth_count (p := (· ∉ ({1} : Finset ℕ))) (n := 2) (by decide)

-- In the upper slot the same two games *are* interchangeable, for every base.
example (B : ImpartialGame) (p : B.Pos) :
    nimber (ordinalSum B Z) (p, some Z.start) = nimber (ordinalSum B D) (p, some D.start) := by
  apply nimber_ordinalSum_congr_upper
  rw [value_zero, eq_comm]
  exact (nimber_eq_iff _ _ _).2 (by simp [options_double])

-- Different terminal base positions have the same (empty) option set. The conclusion
-- compares all option nimbers after adding an arbitrary upper game, not just the mex.
example (H : ImpartialGame) (q : H.Pos) :
    optionNimbers (ordinalSum Z H) (Z.start, some q) =
      optionNimbers (ordinalSum O H) (off, some q) := by
  exact optionNimbers_ordinalSum_congr_base _ _ _ _ _ _ (options_zero.trans options_off.symm)

end MathlibExtTest.ImpartialOrdinalSum
