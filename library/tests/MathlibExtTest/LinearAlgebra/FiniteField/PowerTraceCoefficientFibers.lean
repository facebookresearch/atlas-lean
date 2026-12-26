/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.PowerTraceCoefficientFibers
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

namespace Matrix.PowerTraceFiberTests

open Polynomial

private abbrev Prefix (K : Type*) [Field K] (p n k : ℕ) (a : ℕ → K) :=
  {c : Fin k → K // ∃ A : Matrix (Fin n) (Fin n) K,
    (fun j : Fin k => A.charpoly.coeff (n - (j.val + 1))) = c ∧
    ∀ j < k, ¬ p ∣ j + 1 → (A ^ (j + 1)).trace = a (j + 1)}
private abbrev Full (K : Type*) [Field K] (p n k : ℕ) (a : ℕ → K) :=
  {f : K[X] // ∃ A : Matrix (Fin n) (Fin n) K, A.charpoly = f ∧
    ∀ j < k, ¬ p ∣ j + 1 → (A ^ (j + 1)).trace = a (j + 1)}

-- p divides k. Every binary prescription at 1 and 3 leaves c₂ and c₄ free, plus one tail entry.
example (a : ℕ → ZMod 2) : Nat.card (Prefix (ZMod 2) 2 5 4 a) = 4 ∧
    Nat.card (Full (ZMod 2) 2 5 4 a) = 8 := by
  constructor
  · refine (charpoly_prefix_powerTrace_fiber (ZMod 2) 2 (n := 5) (k := 4) (by decide) a).2.trans ?_
    rw [Nat.card_eq_fintype_card, ZMod.card]; decide
  · refine (natCard_charpoly_of_prescribed_powerTraces (ZMod 2) 2
      (n := 5) (k := 4) (by decide) a).trans ?_
    rw [Nat.card_eq_fintype_card, ZMod.card]; decide

-- k < p. The two prescribed traces fix the prefix uniquely; only the constant term is free.
example (a : ℕ → ZMod 3) : Nat.card (Prefix (ZMod 3) 3 3 2 a) = 1 ∧
    Nat.card (Full (ZMod 3) 3 3 2 a) = 3 := by
  constructor
  · refine (charpoly_prefix_powerTrace_fiber (ZMod 3) 3 (n := 3) (k := 2) (by decide) a).2.trans ?_
    rw [Nat.card_eq_fintype_card, ZMod.card]; decide
  · refine (natCard_charpoly_of_prescribed_powerTraces (ZMod 3) 3
      (n := 3) (k := 2) (by decide) a).trans ?_
    rw [Nat.card_eq_fintype_card, ZMod.card]; decide

-- Independently enumerate the 16 binary quartics by testing traces of their companion matrices.
private def companion (c : Fin 4 → ZMod 2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![0, 0, 0, -c 3; 1, 0, 0, -c 2; 0, 1, 0, -c 1; 0, 0, 1, -c 0]

example : (Finset.univ.filter fun c =>
    (companion c).trace = 1 ∧ (companion c ^ 3).trace = 0).card = 4 := by decide +kernel

end Matrix.PowerTraceFiberTests
