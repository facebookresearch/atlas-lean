/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTapeSimulation

/-!
# Tests for time-bounded runs and simulations of random-tape machines

A one-step machine that prints its first random bit shows the zeros beyond the random word, the
deadline, and what the clocked simulation and the expansion of a number in the input do to it.
-/

open Turing Cslib.Turing Cslib.Turing.RandomTapeTM

namespace CSLibExtTest.RandomTapeSimulation

/-- The machine that prints the bit under its random head and halts. -/
def coin : RandomTapeTM 0 1 where
  start := 0
  transition _ _ w := ⟨0, fun _ ↦ (none, 0), w 0, none⟩
  readOnly _ _ _ := rfl

theorem coin_printWithin (x w : List Bool) : coin.printWithin x w 1 = some [w.getD 0 false] := by
  rw [printWithin_eq_some_iff, run_eq_iterate]
  exact ⟨rfl, rfl⟩

/-! ### Time-bounded runs -/

example : randomWordTape [true] 0 = true := rfl
example : randomWordTape [true] 1 = false := rfl
example : randomWordTape [true] (-1) = false := rfl

/-- Beyond the random word the machine reads a zero. -/
example : coin.printWithin [] [] 1 = some [false] := coin_printWithin [] []

/-- Nothing is printed before the machine halts. -/
example (x w : List Bool) : coin.printWithin x w 0 = none := rfl

example (x w : List Bool) (t : ℕ) :
    coin.printWithin x w (t + 1) = some [w.getD 0 false] :=
  printWithin_mono (Nat.le_add_left 1 t) (coin_printWithin x w)

/-- Bits that cannot be read within the time bound do not matter. -/
example (x w v : List Bool) (b : Bool) :
    coin.printWithin x (b :: w ++ v) 1 = coin.printWithin x (b :: w) 1 :=
  coin.printWithin_append x (b :: w) v (by simp)

example : ∃ M : RandomTapeTM 1 2, ∀ y w : List Bool,
    M.printWithin (true :: true :: false :: true :: false :: y) w 6 = some [true, false] := by
  obtain ⟨M, hM⟩ := exists_printBlock
  exact ⟨M, fun y w ↦ hM [true, false] y w 6 le_rfl⟩

/-! ### The first bits -/

example : firstBits 2 (some [true, true, true]) = [true, true] := by decide
example : firstBits 2 (some [true, true]) = [true, true] := by decide
/-- Too short an output gives the fixed word, not the output filled up with zeros. -/
example : firstBits 3 (some [true]) = [false, false, false] := by decide
example : firstBits 2 none = [false, false] := by decide
example : firstBits 0 (some [true]) = [] := by decide

/-! ### Clocked simulation -/

example : clockedInput 1 2 [false] = [true, false, true, true, false, false] := by decide

/-- With the clock `1` and `n = 1` the machine prints its random bit. With `n = 3` the one bit is
too short, and with the clock `0` the machine does not halt in time: both give the fixed word
`000`. All hold for every input `x`, within a time that does not depend on `x`. -/
example : ∃ N : RandomTapeTM 4 10, ∀ x : List Bool,
    N.printWithin (clockedInput 1 1 x) [true] 16 = some [true] ∧
      N.printWithin (clockedInput 3 1 x) [true] 24 = some [false, false, false] ∧
      N.printWithin (clockedInput 3 0 x) [true] 20 = some [false, false, false] := by
  obtain ⟨N, hN⟩ := coin.exists_clocked
  refine ⟨N, fun x ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [hN 1 1 x [true] 16 le_rfl, coin_printWithin]
    rfl
  · rw [hN 3 1 x [true] 24 le_rfl, coin_printWithin]
    rfl
  · rw [hN 3 0 x [true] 20 le_rfl]
    rfl

/-! ### Expanding a number in the input -/

/-- The number `5` has three binary digits, so its description has seven bits. -/
example : ∃ (N : RandomTapeTM 4 7) (b : List Bool), b.length = 7 ∧ ∀ y : List Bool,
    N.printWithin (List.replicate 7 true ++ false :: (b ++ y)) [true] 196 = some [true] := by
  obtain ⟨N, hN⟩ := coin.exists_expanded
  obtain ⟨b, hb, h⟩ := hN 5
  have hb7 : b.length = 7 := hb
  refine ⟨N, b, hb7, fun y ↦ ?_⟩
  have := h y [true] [true] 1 196 (by norm_num) (coin_printWithin _ _)
  rwa [hb7] at this

/-- For `n = 0` the description is one bit. -/
example : ∃ (N : RandomTapeTM 4 7) (b : List Bool), b.length = 1 ∧ ∀ y : List Bool,
    N.printWithin (true :: false :: (b ++ y)) [] 16 = some [false] := by
  obtain ⟨N, hN⟩ := coin.exists_expanded
  obtain ⟨b, hb, h⟩ := hN 0
  have hb1 : b.length = 1 := hb
  refine ⟨N, b, hb1, fun y ↦ ?_⟩
  have := h y [] [false] 1 16 (by norm_num) (coin_printWithin _ _)
  rwa [hb1] at this

/-! ### The sampler -/

/-- The sampler reads its drawn length as a big-endian number, the first bit the most
significant. -/
example : Nat.ofBitsBE [] = 0 := rfl
example : Nat.ofBitsBE [true, false, true] = 5 := rfl
example : Nat.ofBitsBE [false, true, true] = 3 := rfl

/-- With `n = 1` the sampler reads one bit `r` after the first `t = 1` random bits, and copies
the next `r` bits as a program; the coin machine then prints its first random bit. -/
example : ∃ N : RandomTapeTM 8 32, ∀ b r p₀ : Bool,
    N.printWithin (clockedInput 1 1 []) [b, r, p₀, false] 91 = some [b] := by
  obtain ⟨N, hN⟩ := coin.exists_sampler
  refine ⟨N, fun b r p₀ ↦ ?_⟩
  rw [hN 1 1 [] _ 91 (by norm_num) (by simp [Nat.size_one]), coin_printWithin]
  rfl

end CSLibExtTest.RandomTapeSimulation
