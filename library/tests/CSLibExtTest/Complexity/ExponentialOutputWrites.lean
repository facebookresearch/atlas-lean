/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.ExponentialOutputWrites
public meta import CSLibExt.Complexity.ExponentialOutputWrites

open OutputWrites MetaMathlibExt
#guard output [none,some true,none,some false] == [true,false]
#guard (Computability.encodeNat (2^(2^3))).length == 9
example (x : Nat) : x+1 ≤ ((Computability.encodeNat (2^x)).map some).length := by
  apply write_floor; simp [output, List.reduceOption]

-- The main result on the canonical family that writes each output bit in one action.
example : ¬∃ f : Nat → Nat, Cslib.PolynomiallyBounded f ∧
    ∀ n, ((Computability.encodeNat (2^(2^n))).map some).length ≤
      f (Computability.encodeNat (2^n)).length :=
  no_poly (fun x => (Computability.encodeNat (2^x)).map some)
    (fun x => by simp [output, List.reduceOption])

-- Input zero: a trace with silent actions that writes the one-bit output of `2^0`.
example : output [none, some true, none] = Computability.encodeNat (2^0) := rfl
example : 0+1 ≤ [none, some true, none].length := write_floor 0 _ rfl
