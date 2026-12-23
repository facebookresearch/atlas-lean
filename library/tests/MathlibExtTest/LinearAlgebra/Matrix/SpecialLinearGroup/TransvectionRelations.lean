/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.SpecialLinearGroup.TransvectionRelations

import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Tests for relations among elementary transvections

The commutator relation, the column subgroup and its action, and the lower bound on the size of
`SLₙ(R)`, in `SL₃` over small `ZMod p`.
-/

open Matrix Matrix.SpecialLinearGroup

namespace MathlibExtTest.LinearAlgebra.Matrix.SpecialLinearGroup.TransvectionRelations

/-- The commutator relation `[E_01(1), E_12(1)] = E_02(1)` in `SL₃(ZMod 5)`. -/
example : transvection (show (0 : Fin 3) ≠ 1 by decide) (1 : ZMod 5) *
    transvection (show (1 : Fin 3) ≠ 2 by decide) 1 *
    transvection (show (0 : Fin 3) ≠ 1 by decide) (-1) *
    transvection (show (1 : Fin 3) ≠ 2 by decide) (-1) =
      transvection (show (0 : Fin 3) ≠ 2 by decide) 1 := by
  simpa using transvection_commutator (show (0 : Fin 3) ≠ 1 by decide)
    (show (1 : Fin 3) ≠ 2 by decide) (show (0 : Fin 3) ≠ 2 by decide) (1 : ZMod 5) 1

/-- `SL₃(ZMod 5)` has at least `5` elements. -/
example : 5 ≤ Fintype.card (SpecialLinearGroup (Fin 3) (ZMod 5)) := by
  simpa using card_le_card_specialLinearGroup (R := ZMod 5) (show (0 : Fin 3) ≠ 1 by decide)

/-- The column subgroup at `(x, 0)` is a single transvection. -/
example (x : ZMod 7) :
    columnTransvection (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide) (x, 0) =
      transvection (show (0 : Fin 3) ≠ 2 by decide) x :=
  columnTransvection_fst _ _ x

/-- The column subgroup turns sums into products. -/
example (v w : ZMod 7 × ZMod 7) :
    columnTransvection (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide) (v + w) =
      columnTransvection (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide) v *
        columnTransvection (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide) w :=
  columnTransvection_add _ _ v w

/-- `E_01(1)` acts on column `2` by `(x, y) ↦ (x + y, y)`. -/
example (v : ZMod 7 × ZMod 7) :
    transvection (show (0 : Fin 3) ≠ 1 by decide) 1 *
        columnTransvection (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide) v =
      columnTransvection (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide)
          (v.1 + v.2, v.2) * transvection (show (0 : Fin 3) ≠ 1 by decide) 1 := by
  simpa using transvection_mul_columnTransvection (show (0 : Fin 3) ≠ 1 by decide)
    (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide) (1 : ZMod 7) v

end MathlibExtTest.LinearAlgebra.Matrix.SpecialLinearGroup.TransvectionRelations

end
