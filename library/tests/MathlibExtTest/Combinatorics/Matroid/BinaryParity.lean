/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.BinaryEulerian

open Matroid Set

namespace BinaryParityTests

universe v

variable {α : Type v} {M : Matroid α} [M.Finite]

-- A three-element intersection rules out a binary representation.
example {C D : Set α} (hc : M.IsCircuit C) (hd : M.IsCocircuit D) (h : (C ∩ D).ncard = 3) :
    ¬IsRepresentableOver.{0, v, v} (ZMod 2) M := by
  intro hM
  have he := (binary_circuit_tests M).1.mp hM C D hc hd
  rw [h, Nat.even_iff] at he
  contradiction

-- The symmetric difference condition is vacuous for the free matroid on a finite subset.
example {E : Set α} (he : E.Finite) :
    letI : (freeOn E).Finite := ⟨he⟩
    IsRepresentableOver.{0, v, v} (ZMod 2) (freeOn E) := by
  let _ : (freeOn E).Finite := ⟨he⟩
  refine (binary_circuit_tests _).2.mpr fun C _ hc _ _ ↦ ?_
  exact (hc.dep.not_indep (freeOn_indep hc.subset_ground)).elim

variable (hM : IsRepresentableOver.{0, v, v} (ZMod 2) M)

include hM

-- A minor may contract and delete the same set, even outside the ground set.
example (X : Set α) : IsRepresentableOver.{0, v, v} (ZMod 2) (M ／ X ＼ X) :=
  (binary_dual_and_minors hM).2.2 _ (M.contract_delete_isMinor X X)

-- The empty cycle is allowed, including when there are no circuits.
example : ∃ L : List (Set α), (∀ C ∈ L, M.IsCircuit C) ∧ L.Pairwise Disjoint ∧
    (⋃ C ∈ L, C) = ∅ := by
  apply ((binary_even_cocircuit_test hM).1 ∅ (empty_subset _)).mpr
  simp

-- A loop of M rules out a partition of the dual ground set into dual circuits.
example {i : α} (hi : M.IsCircuit {i}) :
    ¬∃ L : List (Set α), (∀ C ∈ L, M✶.IsCircuit C) ∧ L.Pairwise Disjoint ∧
      (⋃ C ∈ L, C) = M✶.E := by
  intro hp
  simpa using (binary_even_cocircuit_test hM).2.2.mpr hp {i} hi

end BinaryParityTests
