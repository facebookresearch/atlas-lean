/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Natural floors of quotients separated by a full step -/

namespace Nat

/-- **Scaled natural floors are strictly ordered after a full step.** If $u > 0$, $a \ge 0$,
and $a + u \le b$, then $\lfloor a/u\rfloor_+ < \lfloor b/u\rfloor_+$. -/
public theorem floor_div_lt_floor_div_of_add_le {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorSemiring K] {a b u : K}
    (hu : 0 < u) (ha : 0 ≤ a) (hab : a + u ≤ b) :
    ⌊a / u⌋₊ < ⌊b / u⌋₊ := by
  have h1 : a / u + 1 ≤ b / u := by
    rw [div_add_one hu.ne', div_le_div_iff_of_pos_right hu]
    exact hab
  calc ⌊a / u⌋₊ < ⌊a / u⌋₊ + 1 := Nat.lt_succ_self _
    _ = ⌊a / u + 1⌋₊ := (Nat.floor_add_one (div_nonneg ha hu.le)).symm
    _ ≤ ⌊b / u⌋₊ := Nat.floor_le_floor h1

end Nat
