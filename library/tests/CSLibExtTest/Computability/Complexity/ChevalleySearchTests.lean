/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.ChevalleySearch
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Tests for the three explicit Chevalley relations and their certificates. -/

namespace Cslib.Complexity.ModularTotalSearch.Chevalley.Tests

open MetaMathlibExt.BitstringEncoding

private abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

-- Over F₃, picking X and X³ yields X⁴, which reduces to X². Picking 1 gives exponent zero.
private abbrev row : ExplicitSystem := [[[1], [3]]]

private def mixed : Choice 3 row
  | ⟨0, _⟩ => some fun k => k

example : choiceCode 3 mixed = [[0, 1]] := by decide

example : termExponent 3 1 mixed 0 = 2 := by decide

example : termExponent 3 1 (f := row) (fun _ => none) 0 = 0 := by decide

-- Two copies cancel in the polynomial over F₂, but either position is a valid witness.
private abbrev twice : ExplicitSystem := [[[1], [1]]]

private def pick (k : Fin 2) : Choice 2 twice
  | ⟨0, _⟩ => some fun _ => k

private theorem cancelled : polynomial 2 1 [[1], [1]] = 0 := by
  simp [polynomial, ← map_add, show (1 : ZMod 2) + 1 = 0 by decide]

example : cwPolynomial 2 1 twice = 1 := by
  have h : Finsupp.equivFunOnFinite.symm (fun _ : Fin 1 => (0 : ℕ)) = 0 := by ext; simp
  simp [cwPolynomial, twice, cancelled, reduceExponent, MvPolynomial.support_one, h]

example : ¬DegreeFailure 2 (twice, [0]) (false, bitEncode (1 : ℕ)) := by
  simp [DegreeFailure, twice, cancelled]

example (k : Fin 2) : chevalleySearch two .general (bitEncode ((twice, [0]) : Input))
    (bitEncode (false, bitEncode [[k.val]])) = true := by
  have hv : Valid 2 (twice, [0]) := by simp [Valid, twice, zeros, cancelled]
  rw [chevalleySearch, decodedSearch_eq_true_iff_of_valid (bitDecode_bitEncode _) hv]
  refine ⟨_, rfl, Or.inl ⟨pick k, rfl, ?_⟩⟩
  revert k
  decide

-- With no equations in one variable, 1 is a second zero; the degree test does not fail.
example : chevalleySearch two .chevalley (bitEncode (([], [0]) : Input))
    (bitEncode (true, bitEncode [1])) = true := by
  have hv : Valid 2 ([], [0]) := by simp [Valid, zeros]
  rw [chevalleySearch, decodedSearch_eq_true_iff_of_valid (bitDecode_bitEncode _) hv]
  refine ⟨_, rfl, Or.inr ⟨fun _ => 1, ⟨by simp [zeros], ?_⟩, rfl⟩⟩
  exact fun h => absurd (congrFun h 0) (by decide)

example : ¬DegreeFailure 2 ([], [0]) (false, bitEncode (0 : ℕ)) := by simp [DegreeFailure]

-- A zero-dimensional empty system meets the degree threshold with equality.
example : chevalleySearch two .chevalley (bitEncode (([], []) : Input))
    (bitEncode (false, bitEncode (0 : ℕ))) = true := by
  have hv : Valid 2 ([], []) := by simp [Valid, zeros]
  rw [chevalleySearch, decodedSearch_eq_true_iff_of_valid (bitDecode_bitEncode _) hv]
  exact ⟨_, rfl, Or.inl ⟨le_rfl, rfl⟩⟩

-- A swap has order two; the identity cannot stand in for it.
private theorem swapCode : PermutationCode 2 2 [1, 0] (Equiv.swap 0 1) :=
  ⟨Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩, by decide⟩

example : ¬PermutationCode 2 2 [0, 1] 1 := by simp [PermutationCode]

example : chevalleySearch two .withSymmetry
    (bitEncode ((([], [0, 0]), [], [1, 0]) : SymmetryInput))
    (bitEncode (true, bitEncode [1, 1])) = true := by
  have hv : Valid 2 ([], [0, 0]) := by simp [Valid, zeros]
  have h : SymmetryValid 2 (([], [0, 0]), [], [1, 0]) := ⟨hv, hv, _, swapCode⟩
  rw [chevalleySearch, decodedSearch_eq_true_iff_of_valid (bitDecode_bitEncode _) h]
  refine ⟨_, rfl, Or.inr (Or.inr ⟨fun _ => 1, ⟨by simp [zeros], ?_⟩, rfl⟩)⟩
  exact fun he => absurd (congrFun he 0) (by decide)

-- The swap fixes (1,1), which lies in V_g but not in the zero set of X₀.
example : SymmetrySolution 2 (([], [0, 0]), [[[1, 0]]], [1, 0]) (true, bitEncode [1, 1]) := by
  refine Or.inr (Or.inl ⟨_, swapCode, fun _ => 1, ⟨⟨by simp [zeros], ?_⟩, ?_⟩, rfl⟩)
  · simp [zeros, polynomial, MvPolynomial.eval_monomial, Finsupp.prod]
  · exact fun h => h.2 rfl

-- A malformed exponent vector gives exactly the empty answer.
example (y : List Bool) : chevalleySearch two .general (bitEncode (([[[]]], [0]) : Input)) y =
    true ↔ y = [] := by
  rw [chevalleySearch]
  apply decodedSearch_eq_true_iff_of_not_valid
  simp [Valid]

end Cslib.Complexity.ModularTotalSearch.Chevalley.Tests
