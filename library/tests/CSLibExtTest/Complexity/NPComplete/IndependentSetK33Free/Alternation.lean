/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Alternation

open MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

example : alternation (fun x y : ℕ => if x < y then 1 else 0) 0 2 1 3 = 1 := by decide
example : alternation (fun x y : ℕ => if x < y then 1 else 0) 0 3 1 2 = 0 := by decide

example (G : SimpleGraph ℕ) (A : ℕ → ℕ → ℕ → ZMod 2) (x : ℕ) :
    walkPotential A (G := G) (.nil (u := x)) 0 = 0 := rfl
