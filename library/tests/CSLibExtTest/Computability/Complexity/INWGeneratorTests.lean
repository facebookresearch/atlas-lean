/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.INWGenerator

/-! # Tests for the Impagliazzo–Nisan–Wigderson generator -/

namespace Cslib.Complexity.INW.Tests

open MathlibExt.Combinatorics

/-- The complete graph with loops on `{0,1}^n` and labels `{0,1}^n`: the edge labelled `y` at `x`
leads to `x xor y` and carries the same label there. -/
private def xorGraph (n : ℕ) : RotationMap (Fin n → Bool) (Fin n → Bool) where
  rot p := (fun i => xor (p.1 i) (p.2 i), p.2)
  rot_rot p := by
    obtain ⟨x, y⟩ := p
    ext i <;> simp

/-- The graph in which every edge is a loop. -/
private def loops (V L : Type*) : RotationMap V L where
  rot p := p
  rot_rot _ := rfl

-- Seed lengths add the label lengths.
example : seedLength 1 2 ![3, 5] = 9 := rfl

example : seedLength 1 2 ![3, 5] = 1 + ∑ j, ![3, 5] j := seedLength_eq_add_sum 1 2 _

-- Depth zero outputs its seed as one block.
example (x : Fin 2 → Bool) :
    generator 2 (by decide) 0 ![] (fun j => j.elim0) x 0 = x := rfl

/-- One level with blocks of one bit and one-bit labels in the xor graph. -/
private def oneLevel : (Fin (seedLength 1 1 ![1]) → Bool) → Fin (2 ^ 1) → Fin 1 → Bool :=
  generator 1 (by decide) 1 ![1] (fun j => match j with
    | 0 => xorGraph _)

-- The seed `(x, y)` is split as vertex then label, and the output is `x` followed by the
-- neighbour `x xor y`.
example : oneLevel ![true, false] = ![![true], ![true]] := by decide

example : oneLevel ![true, true] = ![![true], ![false]] := by decide

example : oneLevel ![false, true] = ![![false], ![true]] := by decide

-- With loops instead, the second half repeats the first: the graph decides the second half.
example :
    generator 1 (by decide) 1 ![1] (fun _ => loops _ _) ![false, true] = ![![false], ![false]] := by
  decide

/-- Two levels: blocks of one bit, one-bit labels at the first level and two-bit labels at the
second, all in xor graphs. The seed has `1 + 1 + 2 = 4` bits and the output `2 ^ 2` blocks. -/
private def twoLevels : (Fin (seedLength 1 2 ![1, 2]) → Bool) → Fin (2 ^ 2) → Fin 1 → Bool :=
  generator 1 (by decide) 2 ![1, 2] (fun j => match j with
    | 0 => xorGraph _
    | 1 => xorGraph _)

-- For the seed `(x, y₁, y₂) = (1, 0, (1, 1))`, the first half is the one-level output on
-- `(1, 0)`, that is `(1, 1)`, and the second half is the one-level output on
-- `(1, 0) xor (1, 1) = (0, 1)`, that is `(0, 1)`.
example : twoLevels ![true, false, true, true] = ![![true], ![true], ![false], ![true]] := by
  decide

-- The recursion step: the first half of the output on `(x, y)` is the depth-`k` output on `x`,
-- and the second half is the depth-`k` output on the endpoint of the edge labelled `y` at `x`.
example (b : ℕ) (hb : 1 ≤ b) (k : ℕ) (d : Fin (k + 1) → ℕ)
    (H : (j : Fin (k + 1)) →
      RotationMap (Fin (seedLength b j (fun i => d (Fin.castLE j.isLt.le i))) → Bool)
        (Fin (d j) → Bool))
    (x : Fin (seedLength b k (Fin.init d)) → Bool) (y : Fin (d (Fin.last k)) → Bool)
    (i : Fin (2 ^ k)) :
    generator b hb (k + 1) d H (Fin.append x y)
        (Fin.cast (Nat.two_pow_succ k).symm (Fin.castAdd _ i))
      = generator b hb k (Fin.init d) (fun j => H j.castSucc) x i ∧
    generator b hb (k + 1) d H (Fin.append x y)
        (Fin.cast (Nat.two_pow_succ k).symm (Fin.natAdd _ i))
      = generator b hb k (Fin.init d) (fun j => H j.castSucc) ((H (Fin.last k)).rot (x, y)).1 i := by
  refine ⟨?_, ?_⟩ <;> rw [generator_succ] <;>
    simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.append_left, Fin.append_right]

end Cslib.Complexity.INW.Tests
