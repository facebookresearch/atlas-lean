/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Sweep

open MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

example (p : ℕ → Option Bool) (a : Bool) : accumulate p 0 a [] = a := rfl

example : accumulate (fun _ => none) 0 false [true, false] = false := rfl

example : accumulate (fun j => if j = 1 then some false else none) 0 false
    [true, false, true] = true := rfl

example (p : ℕ → Option Bool) (a b : Bool) :
    Nonempty ((sweep p 0 2).Fill (external [false, a, b])
      (external [accumulate p 0 false [a, b], a, b])) :=
  (sweep_drives p 2).realizes.complete _ _ ⟨(false, [a, b]), rfl, rfl, rfl⟩

example (p : ℕ → Option Bool) : (sweep p 0 2).height = 545 := (sweep_size p 0 2).2
