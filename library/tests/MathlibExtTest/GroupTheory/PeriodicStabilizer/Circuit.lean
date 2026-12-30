/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Circuit

/-! Cut a four-cycle into two transpositions and read the two tails. -/

open Equiv Equiv.Perm MathlibExt.GroupTheory.PeriodicStabilizer

example (F : Perm (Fin 4)) (h : Circuit F 0 [1, 2, 3]) :
    Circuit (swap 0 2 * F) 0 [1] ∧ Circuit (swap 0 2 * F) 2 [3] :=
  Circuit.cut (xs := [1]) (ys := [3]) h

example (F : Perm Bool) (h : F false = true) (k : F true = false)
    (xs : List Bool) (hc : Circuit F false xs) : xs = [true] :=
  hc.unique ⟨by decide, h, k⟩
