/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.XorMissingString
import Mathlib.Tactic.FinCases

/-! Finite checks for the output relation, repetitions, and the strict size promise. -/

namespace Cslib.Complexity.XorMissingString.Tests

open Cslib.XorMissingStringWanted

-- On three bits both parties have two distinct words. Choosing different bit positions
-- for their varying bit gives four distinct XORs; choosing the same bit gives only two.
private def varies (k : Fin 3) (i : Fin 2) (j : Fin 3) : Bool := decide (i = 1 ∧ j = k)

example : (missingWords (varies 0) (varies 1)).card = 4 ∧
    (missingWords (varies 0) (varies 0)).card = 6 := by decide

example : (xorMissingString 3 2).val (varies 0) (varies 1) (fun j => decide (j = 2)) ∧
    ¬ (xorMissingString 3 2).val (varies 0) (varies 1) (fun _ => false) := by
  rw [(xorMissingString 3 2).property, (xorMissingString 3 2).property]; unfold ValidAnswer; decide

-- At the even-length boundary all four words can occur. But if both inputs repeat
-- the zero word, three words are still missing; none is an answer to the promised relation.
private def bitAt (k i j : Fin 2) : Bool := decide (i = 1 ∧ j = k)
private def zeroWords (_ : Fin 2) (_ : Fin 2) := false

example : (missingWords (bitAt 0) (bitAt 1)).card = 0 ∧
    (missingWords zeroWords zeroWords).card = 3 := by decide

example : ValidAnswer zeroWords zeroWords (fun _ => true) ∧
    ¬ (xorMissingString 2 2).val zeroWords zeroWords (fun _ => true) := by
  rw [(xorMissingString 2 2).property]; unfold ValidAnswer; decide

-- The empty binary word is the sole missing word when both lists are empty. With one
-- copy per party it is itself a cross-pair XOR and disappears.
example : (missingWords (n := 0) (m := 0) (fun i => i.elim0) (fun i => i.elim0)).card = 1 ∧
    (missingWords (n := 0) (m := 1) (fun _ i => i.elim0) (fun _ i => i.elim0)).card = 0 := by
  decide

-- The sharpness construction at width four gives seven missing words for size three,
-- and zero for five, for which index repetitions are unavoidable in each two-bit block.
example : (∃ x y : Fin 3 → Fin 4 → Bool, (missingWords x y).card = 7) ∧
    (∃ x y : Fin 5 → Fin 4 → Bool, (missingWords x y).card = 0) :=
  ⟨exists_even_sharp 2 3, exists_even_sharp 2 5⟩

example (x y : Fin 2 → Fin 3 → Bool) : 4 ≤ (missingWords x y).card ∧
    ∃ s, (xorMissingString 3 2).val x y s :=
  ⟨(missingWords_lower_bound x y).1, (missingWords_lower_bound x y).2 (by decide)⟩

-- Each list here is injective, even though using the same varying bit makes cross-pairs
-- collide. The equality criterion detects the collision in the product of the two lists.
example : Function.Injective (varies 0) ∧ ¬ Function.Injective
    (fun p : Fin 2 × Fin 2 => fun k => Bool.xor (varies 0 p.1 k) (varies 0 p.2 k)) := by
  constructor
  · intro i j heq
    fin_cases i <;> fin_cases j <;> first | rfl | cases congrFun heq 0
  · intro inj; have eq := (missingWords_eq_iff (varies 0) (varies 0) (by decide)).mpr inj
    have six : (missingWords (varies 0) (varies 0)).card = 6 := by decide
    rw [six] at eq; contradiction

-- Above the boundary, saturation is an existence statement, not a guarantee for every input.
example : (missingWords (n := 2) (m := 3) (fun _ _ => false) (fun _ _ => false)).card = 3 := by
  decide

end Cslib.Complexity.XorMissingString.Tests
