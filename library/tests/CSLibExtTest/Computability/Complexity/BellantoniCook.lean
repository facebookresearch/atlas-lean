/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.BellantoniCook
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-!
# Tests for the Bellantoni–Cook safe-recursion function algebra

The initial functions are members, and so are functions built from them: `S₁(; S₁(; y))` by safe
composition, the concatenation `⊕(x; y) = y · 2^|x| + x` of binary notations by safe recursion on
its normal argument `x`, and `⊕(x; x)` by safe composition, which fills a safe position with a
normal argument.
-/

open Cslib.BellantoniCookWanted

namespace BellantoniCookTest

-- The initial functions are members.
example : bcZero ∈ bellantoniCook.carrier 0 0 := bellantoniCook.closed.1

example (m n : ℕ) (j : Fin (m + n)) : bcProj m n j ∈ bellantoniCook.carrier m n :=
  bellantoniCook.closed.2.1 m n j

example (i : Fin 2) : bcSucc i ∈ bellantoniCook.carrier 0 1 := bellantoniCook.closed.2.2.1 i

example : bcPred ∈ bellantoniCook.carrier 0 1 := bellantoniCook.closed.2.2.2.1

example : bcCond ∈ bellantoniCook.carrier 0 3 := bellantoniCook.closed.2.2.2.2.1

-- Safe composition: `S₁(; S₁(; y)) = 4y + 3`, with one safe and no normal argument.
example : (fun _ y ↦ 4 * y 0 + 3 : BCFun 0 1) ∈ bellantoniCook.carrier 0 1 := by
  have h := bellantoniCook.closed.2.2.2.2.2.1 (h := bcSucc 1) (gs := Fin.elim0)
    (ts := fun _ ↦ bcSucc 1) (bellantoniCook.closed.2.2.1 1) (fun k ↦ k.elim0)
    (fun _ ↦ bellantoniCook.closed.2.2.1 1)
  convert h using 1
  funext x y
  simp only [bcSucc, Fin.isValue, Fin.val_one]
  ring

-- The binary length `|2z + i| = |z| + 1` of a positive number.
private lemma size_two_mul_add (z : ℕ) (i : Fin 2) (h : 0 < 2 * z + i.val) :
    Nat.size (2 * z + i.val) = Nat.size z + 1 := by
  rcases i with ⟨_ | _ | i, hi⟩
  · dsimp only at h ⊢
    have hz : Nat.bit false z ≠ 0 := by
      rw [Nat.bit_val]
      omega
    simpa [Nat.bit_val] using Nat.size_bit hz
  · simpa [Nat.bit_val] using Nat.size_bit (b := true) (n := z) (by simp [Nat.bit_val])
  · omega

-- Concatenation of binary notations, `⊕(x; y) = y · 2^|x| + x`: the bits of `y` followed by those
-- of `x`, with `|x|` the binary length of `x`.
private def concat : BCFun 1 1 := fun x y ↦ y 0 * 2 ^ Nat.size (x 0) + x 0

-- Safe recursion on the normal argument `x`: `⊕(0; y) = y` and `⊕(2z + i; y) = Sᵢ(; ⊕(z; y))`,
-- where the step reads only its last safe argument, the recursive value.
private lemma concat_mem : concat ∈ bellantoniCook.carrier 1 1 := by
  obtain ⟨-, hproj, hsucc, -, -, hcomp, hrec⟩ := bellantoniCook.closed
  refine hrec (p := 0) (q := 1) (g := bcProj 0 1 (Fin.natAdd 0 0)) (hproj 0 1 _)
    (fun i ↦ hcomp (p := 1) (q := 2) (h := bcSucc i) (gs := Fin.elim0)
      (ts := fun _ ↦ bcProj 1 2 (Fin.natAdd 1 (Fin.last 1))) (hsucc i) (fun k ↦ k.elim0)
      (fun _ ↦ hproj 1 2 _)) ?_ ?_
  · intro x y hx
    simp only [concat, bcProj, Fin.append_right, hx, Nat.size_zero, pow_zero, mul_one, add_zero]
  · intro x y z i hx hpos
    simp only [concat, bcProj, bcSucc, Fin.append_right, Fin.snoc_last, Fin.cons_zero]
    rw [hx, size_two_mul_add z i (hx ▸ hpos), pow_succ]
    ring

-- Safe composition `⊕(x; x) = x · 2^|x| + x`: the normal argument `x` fills the normal position of
-- `⊕` and, through a projection, its safe position too.
example : (fun x _ ↦ x 0 * 2 ^ Nat.size (x 0) + x 0 : BCFun 1 0) ∈ bellantoniCook.carrier 1 0 := by
  have h := bellantoniCook.closed.2.2.2.2.2.1 (h := concat)
    (gs := fun _ ↦ bcProj 1 0 (Fin.castAdd 0 0)) (ts := fun _ ↦ bcProj 1 0 (Fin.castAdd 0 0))
    concat_mem (fun _ ↦ bellantoniCook.closed.2.1 1 0 _) (fun _ ↦ bellantoniCook.closed.2.1 1 0 _)
  convert h using 1
  funext x y
  simp only [concat, bcProj, Fin.append_left]

end BellantoniCookTest
