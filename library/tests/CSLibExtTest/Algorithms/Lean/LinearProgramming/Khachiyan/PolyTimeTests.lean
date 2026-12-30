/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.LinearProgramming.Khachiyan.PolyTime

/-!
# Tests for the polynomial-time bound of Khachiyan's ellipsoid method

Clients of `Cslib.Algorithms.Lean.LinearProgramming.Khachiyan.isPolyTime_lpAlgo` and of the
composed closure lemmas for the helpers of the algorithm:

* the decision problem that decodes a bit string as an instance and runs `lpAlgo` on it, rejecting
  bit strings that do not decode, is in `P`;
* helper lemmas instantiated with a dimension read off the length of a list in the input;
* the loop lemma `isPolyTime_ellipsoidDecide` instantiated on its own, with the size parameters of
  `lpAlgo`.
-/

public section

open MetaMathlibExt ComplexityTheory BitstringEncoding Cslib.Complexity Cslib.Complexity.PolyTimeKit
open Cslib.Algorithms.Lean.LinearProgramming.Khachiyan

namespace CSLibExtTest.Algorithms.Lean.LinearProgramming.Khachiyan.PolyTimeTests

/-! ### The decision procedure -/

example : IsPolyTime lpAlgo := isPolyTime_lpAlgo

/-- Decode a bit string as an instance and run `lpAlgo`; reject bit strings that do not decode. -/
noncomputable def lpAlgoDec : DecisionProblem := fun x =>
  match bitDecode (α := List (List (ℕ × Bool)) × List (ℕ × Bool)) x with
  | some i => lpAlgo i
  | none => false

theorem lpAlgoDec_mem_P : lpAlgoDec ∈ P :=
  mem_P_of_decode isPolyTime_lpAlgo fun x => by
    unfold lpAlgoDec
    cases bitDecode (α := List (List (ℕ × Bool)) × List (ℕ × Bool)) x <;> rfl

/-! ### Helpers with the dimension read off the input -/

-- The length of a list is bounded by its encoding length, as a polynomial bound.
private theorem length_le_X (l : List ℤ) :
    l.length ≤ (Polynomial.X : Polynomial ℕ).eval (bitEncode l).length := by
  rw [Polynomial.eval_X]
  exact length_le_length_bitEncode l

-- The dot product of a list with itself, over its own length.
example : IsPolyTime fun u : List ℤ => dotD u.length u u :=
  isPolyTime_dotD (polyListLength isPolyTime_id) isPolyTime_id isPolyTime_id Polynomial.X
      length_le_X

-- The initial state in dimension `|u|` with scale `2^|u|`.
example : IsPolyTime fun u : List ℤ => initState u.length u.length :=
  isPolyTime_initState (polyListLength isPolyTime_id) (polyListLength isPolyTime_id) Polynomial.X
      length_le_X
    Polynomial.X length_le_X

-- The single-row system with row `u`, as a function of `u`.
private theorem isPolyTime_single : IsPolyTime fun u : List ℤ => List.replicate 1 u :=
  polyListReplicate (isPolyTime_const 1) isPolyTime_id (Polynomial.C 1) fun _ => by simp

-- One step of the method from the initial state, in dimension `|u|`, with the row `u`.
example : IsPolyTime fun u : List ℤ =>
    step u.length u.length 1 (pow2 u.length) (List.replicate 1 u) [0]
      (initState u.length u.length) :=
  isPolyTime_step (polyListLength isPolyTime_id) (polyListLength isPolyTime_id)
    (isPolyTime_const 1)
    (isPolyTime_pow2 (polyListLength isPolyTime_id) Polynomial.X length_le_X)
    isPolyTime_single (isPolyTime_const [0])
    (isPolyTime_initState (polyListLength isPolyTime_id) (polyListLength isPolyTime_id)
      Polynomial.X length_le_X Polynomial.X length_le_X)
    Polynomial.X length_le_X Polynomial.X length_le_X

/-! ### The loop on its own -/

-- The run of `ellipsoidDecide` on the system with the single row `u` and right-hand side `0`,
-- in dimension `|u|`, with one row and size parameter `|u|`.
example : IsPolyTime fun u : List ℤ =>
    ellipsoidDecide (List.replicate 1 u) [0] u.length 1 u.length :=
  isPolyTime_ellipsoidDecide isPolyTime_single (isPolyTime_const [0])
    (polyListLength isPolyTime_id) (isPolyTime_const 1) (polyListLength isPolyTime_id)
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) fun u => by
      have := length_le_length_bitEncode u
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega

end CSLibExtTest.Algorithms.Lean.LinearProgramming.Khachiyan.PolyTimeTests
