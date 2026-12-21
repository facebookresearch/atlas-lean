/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareTriangularPell

-- 36 is both the eighth triangular number and the sixth square.
example : (Nat.squareTriangularPellEquiv ⟨(8, 6), by decide +kernel⟩).val = (17, 12) := rfl

example : (Nat.squareTriangularPellEquiv.symm ⟨(17, 12), by decide +kernel⟩).val = (8, 6) := rfl
