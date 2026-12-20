/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.RankOneConstraintSystem
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Tests for rank-1 constraint systems: the vector `z = (W, 1, x)`, satisfying and
non-satisfying pairs, codes and the decision problem over `ZMod 5`, and the R1CS of a small
arithmetic circuit. -/

namespace Cslib.Crypto.Protocols.R1CSTests

open Matrix

/-- The R1CS of `x ↦ x³` over `ZMod 5`, with `z = (x², x³, 1, x)`: constraint `0` is
`x · x = x²` and constraint `1` is `x² · x = x³`. -/
abbrev cube : R1CS (ZMod 5) where
  m := 2
  n := 4
  ℓ := 1
  A := !![0, 0, 0, 1; 1, 0, 0, 0]
  B := !![0, 0, 0, 1; 0, 0, 0, 1]
  C := !![1, 0, 0, 0; 0, 1, 0, 0]
  ℓ_lt_n := by decide

-- A witness has `n - ℓ - 1 = 2` entries, and `z` lists the witness, then `1`, then `x`.
example : cube.n - cube.ℓ - 1 = 2 := rfl

example : cube.z ![3] ![4, 2] = ![4, 2, 1, 3] := by
  decide

-- At `x = 3`: `3 · 3 = 9 = 4` and `4 · 3 = 12 = 2` in `ZMod 5`.
example : cube.IsSatisfying ![3] ![4, 2] := by
  decide

-- A wrong value of `x³` breaks constraint `1` only.
example : ¬ cube.IsSatisfying ![3] ![4, 3] := by
  decide

example : (cube.A *ᵥ cube.z ![3] ![4, 3]) 0 * (cube.B *ᵥ cube.z ![3] ![4, 3]) 0 =
    (cube.C *ᵥ cube.z ![3] ![4, 3]) 0 := by
  decide

-- The entry-by-entry reading of satisfaction.
example : ∀ i, (cube.A *ᵥ cube.z ![3] ![4, 2]) i * (cube.B *ᵥ cube.z ![3] ![4, 2]) i =
    (cube.C *ᵥ cube.z ![3] ![4, 2]) i :=
  (R1CS.isSatisfying_iff cube ![3] ![4, 2]).1 (by decide)

/-- The elements of `ZMod 5`, which is `Fin 5`, written as `0, …, 4`. -/
def val5 : ZMod 5 ↪ ℕ :=
  ⟨Fin.val (n := 5), Fin.val_injective⟩

-- The code lists `m, n, ℓ`, the rows of `A`, `B` and `C`, and the instance.
example : cube.code val5 ![3] =
    (2, 4, 1, [[0, 0, 0, 1], [1, 0, 0, 0]], [[0, 0, 0, 1], [0, 0, 0, 1]],
      [[1, 0, 0, 0], [0, 1, 0, 0]], [3]) :=
  rfl

-- The code of a satisfiable structure with an instance is accepted.
example : r1csSatDec val5 (MetaMathlibExt.BitstringEncoding.bitEncode (cube.code val5 ![3])) =
    true := by
  simp only [r1csSatDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq]
  exact ⟨cube, ![3], rfl, ![4, 2], by decide⟩

-- A tuple with `ℓ = n` is the code of no structure, so it is rejected.
example : r1csSatDec val5 (MetaMathlibExt.BitstringEncoding.bitEncode
    ((1, 1, 1, [[0]], [[0]], [[0]], [0]) : R1CS.Code)) = false := by
  simp only [r1csSatDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_false_iff_not, not_exists, not_and]
  intro S x hS
  have hn : S.n = 1 := congrArg (fun t : R1CS.Code => t.2.1) hS
  have hℓ : S.ℓ = 1 := congrArg (fun t : R1CS.Code => t.2.2.1) hS
  have := S.ℓ_lt_n
  omega

/-- An R1CS over `ZMod 5` that no witness satisfies: one constraint `0 · 0 = 1` on `z = (1)`. -/
abbrev unsat : R1CS (ZMod 5) where
  m := 1
  n := 1
  ℓ := 0
  A := !![0]
  B := !![0]
  C := !![1]
  ℓ_lt_n := by decide

example : ∀ W, ¬ unsat.IsSatisfying ![] W := by
  decide

open Cslib.Complexity.Algebraic

/-- The circuit `a ↦ a · a + a` over `ZMod 5`: gate `0` multiplies the input by itself, gate
`1` adds the input to gate `0`, and the output is gate `1`. -/
abbrev sqAdd : ArithmeticCircuit (ZMod 5) (Fin 1) Unit where
  size := 2
  gate
    | 0 => .mul (.input 0) (.input 0)
    | 1 => .add (.node ⟨0, by decide⟩) (.input 0)
  output _ := .node 1

-- Gate `0` is its only multiplication gate.
theorem sqAdd_mulGate (i : {i : Fin sqAdd.size // ∃ x y, sqAdd.gate i = .mul x y}) :
    (i : Fin sqAdd.size) = 0 := by
  obtain ⟨i, x, y, h⟩ := i
  fin_cases i
  · rfl
  · cases h

theorem sqAdd_card : Nat.card {i : Fin sqAdd.size // ∃ x y, sqAdd.gate i = .mul x y} = 1 :=
  Nat.card_eq_one_iff_exists.2 ⟨⟨0, .input 0, .input 0, rfl⟩, fun i => Subtype.ext
    (sqAdd_mulGate i)⟩

-- The R1CS that expresses `sqAdd` has one constraint and `1 + 1 + 1 = 3` variables, and at the
-- input `2` its only satisfying witness is the value `2 · 2 = 4` of the multiplication gate.
example : ∃ (S : R1CS (ZMod 5)) (h : S.ℓ = 1), S.m = 1 ∧ S.n = 3 ∧
    ∀ W : S.Witness, S.IsSatisfying (![2] ∘ Fin.cast h) W ↔ ∀ t, W t = 4 := by
  obtain ⟨S, h, σ, O, hm, hn, hS⟩ := R1CS.exists_of_arithmeticCircuit sqAdd sqAdd_card
  have hval : ∀ t, sqAdd.evaluateNode ![2] (σ t) = 4 := fun t => by
    rw [sqAdd_mulGate, ArithmeticCircuit.evaluateNode.eq_1]
    rfl
  refine ⟨S, h, hm, hn, fun W => ?_⟩
  rw [(hS ![2]).1 W]
  constructor
  · rintro rfl t
    exact hval t
  · intro hW
    funext t
    rw [hW, hval]

end Cslib.Crypto.Protocols.R1CSTests
