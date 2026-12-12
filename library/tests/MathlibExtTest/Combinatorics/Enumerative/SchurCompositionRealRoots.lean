/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SchurCompositionRealRoots

open Polynomial MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.SchurCompositionRealRoots

-- `f = (X - 1) (X + 2)` has real zeros of both signs, and `g = X (X + 3)` has the zeros `0` and
-- `-3`, both `≤ 0`, so the composition `∑ k! aₖ cₖ Xᵏ` splits.
example :
    let f : ℝ[X] := (X - C 1) * (X - C (-2))
    let g : ℝ[X] := (X - C 0) * (X - C (-3))
    (∑ k ∈ Finset.range (min f.natDegree g.natDegree + 1),
      C ((k.factorial : ℝ) * f.coeff k * g.coeff k) * X ^ k).Splits := by
  intro f g
  refine schur_factorial_hadamard_real_roots ((Splits.X_sub_C 1).mul (Splits.X_sub_C (-2)))
    ((Splits.X_sub_C 0).mul (Splits.X_sub_C (-3))) (Or.inl fun x hx => ?_)
  simp [g] at hx
  obtain ⟨-, h | h⟩ := hx <;> linarith

end MathlibExtTest.Combinatorics.Enumerative.SchurCompositionRealRoots
