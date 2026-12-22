/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.GapHamming

/-! # Tests for the Gap-Hamming Distance promise problem -/

open MathlibExt.Computability.CommunicationComplexity
open MathlibExt.Computability.CommunicationComplexity.GapHammingWanted

-- With `n = 4` and gap `g = 1`, inputs at Hamming distance `4 ≥ 4/2 + 1` are answered `true`.
example : (gapHamming 4 1 one_pos).1 (fun _ => false) (fun _ => true) = some true := by
  refine ((gapHamming 4 1 one_pos).2 _ _).1.mpr ?_
  have hd : hammingDist (fun _ : Fin 4 => false) (fun _ : Fin 4 => true) = 4 := by decide
  rw [hd]
  norm_num

-- Equal inputs, at distance `0 ≤ 4/2 - 1`, are answered `false`.
example (x : Fin 4 → Bool) : (gapHamming 4 1 one_pos).1 x x = some false := by
  refine ((gapHamming 4 1 one_pos).2 x x).2.mpr ?_
  rw [hammingDist_self]
  norm_num

-- Inputs at distance `2`, strictly between the thresholds `1` and `3`, are outside the promise.
example :
    (gapHamming 4 1 one_pos).1 (fun _ => false) (fun i => decide (i.val < 2)) = none := by
  have hd : hammingDist (fun _ : Fin 4 => false) (fun i : Fin 4 => decide (i.val < 2)) = 2 := by
    decide
  have h := (gapHamming 4 1 one_pos).2 (fun _ => false) (fun i => decide (i.val < 2))
  rw [hd] at h
  cases hv : (gapHamming 4 1 one_pos).1 (fun _ => false) (fun i => decide (i.val < 2)) with
  | none => rfl
  | some b =>
    cases b
    · have := h.2.mp hv
      norm_num at this
    · have := h.1.mp hv
      norm_num at this

-- A total problem read as a promise problem keeps its randomized complexity: equality of 100-bit
-- strings has promise complexity at most `11` at error `2⁻¹⁰`.
example : promiseRandComplexity (fun x y => some (eqFn 100 x y)) (1 / 2 ^ 10) ≤ 11 := by
  rw [promiseRandComplexity_some (eqFn 100)]
  exact randComplexity_eqFn_le 100 10

-- The promise matters: answering `true` with no communication solves the problem defined only
-- where Alice's bit is set, with error `0` there, but on the excluded input `(false, false)` it
-- errs with probability `1` for the total problem that returns Alice's bit.
example :
    let f : Bool → Bool → Option Bool := fun x _ => if x then some true else none
    let P : RandomizedProtocol Bool Bool := Convexity.StdSimplex.single (Protocol.output true)
    P.cost = 0 ∧ (∀ x y b, f x y = some b → P.error (fun _ _ => b) x y ≤ 0) ∧
      P.error (fun x _ => x) false false = 1 := by
  intro f P
  refine ⟨?_, fun x y b h => ?_, ?_⟩
  · simp [P, RandomizedProtocol.cost, Protocol.depth]
  · cases x <;> simp [f] at h
    subst h
    simp [P, RandomizedProtocol.error, errorIndicator, Protocol.eval]
  · simp [P, RandomizedProtocol.error, errorIndicator, Protocol.eval]

-- So that promise problem has complexity `0` at error `0`, witnessed by the same protocol.
example :
    promiseRandComplexity (fun (x : Bool) (_ : Bool) => if x then some true else none) 0 = 0 := by
  refine Nat.eq_zero_of_le_zero
    (Nat.sInf_le ⟨Convexity.StdSimplex.single (Protocol.output true), ?_, fun x y b h => ?_⟩)
  · simp [RandomizedProtocol.cost, Protocol.depth]
  · cases x <;> simp at h
    subst h
    simp [RandomizedProtocol.error, errorIndicator, Protocol.eval]
