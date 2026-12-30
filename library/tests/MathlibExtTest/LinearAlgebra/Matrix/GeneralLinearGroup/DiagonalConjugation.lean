/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.DiagonalConjugation

/-! # Diagonal conjugation over a noncommutative coefficient ring -/

namespace Matrix.GeneralLinearGroup

private abbrev Coeff := Matrix (Fin 2) (Fin 2) ℤ

private def upper : Coeffˣ := elementary 0 1 (by decide) 1
private def lower : Coeffˣ := elementary 1 0 (by decide) 1

private def entries (i : Fin 2) : Coeffˣ := if i = 0 then upper else lower

private def a : Coeff := ↑(upper * lower)

/-- Conjugate the actual outer transvection and inspect one entry of its coefficient matrix. -/
example :
    ((↑((diagonalOfUnits entries * elementary 0 1 (by decide) a *
      (diagonalOfUnits entries)⁻¹ : GL (Fin 2) Coeff)) : Matrix (Fin 2) (Fin 2) Coeff) 0 1)
      0 1 = 2 := by
  rw [diagonalOfUnits_mul_elementary_mul_inv, coe_elementary]
  decide

/-- Reversing the three coefficient factors gives a different integer in the same position. -/
example : ((↑(lower⁻¹) : Coeff) * a * (upper : Coeff)) 0 1 = 3 := by decide

example (g : GL (Fin 2) Coeff) :
    g ∈ (elementarySubgroup (Fin 2) Coeff).map
        (MulAut.conj (diagonalOfUnits entries)).toMonoidHom ↔
      g ∈ elementarySubgroup (Fin 2) Coeff := by
  rw [elementarySubgroup_map_conj_diagonalOfUnits]

example (d : Fin 0 → ℤˣ) : diagonalOfUnits d = 1 := by
  apply Units.ext
  exact Matrix.ext fun i _ => Fin.elim0 i

end Matrix.GeneralLinearGroup
