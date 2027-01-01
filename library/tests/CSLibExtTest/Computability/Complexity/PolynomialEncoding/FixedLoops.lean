/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.FixedLoops

/-! Tests for fixed loops and finite tables: the body of a fixed loop may depend on the loop
variable in any way, and a finite table is given by its values alone. -/

open Cslib.Complexity.PolynomialEncoding

#print axioms PolyRaw.flatMap_fixed
#print axioms PolyRaw.of_forall_ge_eq_zero

-- The loop variable selects between a copy of the input and its successor.
example : PolyRaw fun n : ℕ => [true, false].flatMap fun b => if b then [n, n] else [n + 1] :=
  PolyRaw.flatMap_fixed _ fun b _ => by
    cases b
    · exact PolyRaw.singleton PolyRaw.succ
    · exact PolyRaw.cons PolyRaw.id (PolyRaw.singleton PolyRaw.id)

-- A table with the values `5` and `7` at `0` and `1`, and `0` from `2` on.
example : PolyRaw fun j : ℕ => if j = 0 then 5 else if j = 1 then 7 else 0 :=
  PolyRaw.of_forall_ge_eq_zero 2 _ fun j hj => by
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
