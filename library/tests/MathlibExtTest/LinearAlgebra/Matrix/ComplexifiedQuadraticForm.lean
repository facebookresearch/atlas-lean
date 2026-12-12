/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.ComplexifiedQuadraticForm
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Tests for the real part of the complex quadratic form of a real matrix

* For `Y = (3)` and `v = (1 + 2 i)`, `Re(v^* Y v) = 3 · 1² + 3 · 2² = 15`.
-/

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.Matrix.ComplexifiedQuadraticForm

open _root_.Matrix

/-- `Re(v^* Y v) = 15` for `Y = (3)` and `v = (1 + 2 i)`. -/
example : (star ![(⟨1, 2⟩ : ℂ)] ⬝ᵥ
    (!![3] : Matrix (Fin 1) (Fin 1) ℝ).map ((↑) : ℝ → ℂ) *ᵥ ![(⟨1, 2⟩ : ℂ)]).re = 15 := by
  rw [re_star_dotProduct_map_ofReal_mulVec]
  norm_num [dotProduct, mulVec]

end MathlibExtTest.LinearAlgebra.Matrix.ComplexifiedQuadraticForm
