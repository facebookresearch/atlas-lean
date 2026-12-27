/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WindowChainsFor26284PointMultiple

#print axioms MathlibExt.NumberTheory.window_chains_for_26284_point_multiple

namespace WindowChainsFor26284PointMultipleTest
open MathlibExt.NumberTheory

-- No instruction leaves the registers unchanged.
example (xs : List ℤ) : windowRegisterRun [] xs = xs := rfl

-- One doubling of register zero, on a general additive type.
example {A : Type*} [Zero A] [Add A] (x : A) : windowRegisterRun [(0,0)] [x] = [x, x + x] := by
  simp [windowRegisterRun]

-- An out-of-range register index reads `0`.
example : windowRegisterRun [(5,0)] [(1 : ℕ)] = [1, 1] := by decide

end WindowChainsFor26284PointMultipleTest
