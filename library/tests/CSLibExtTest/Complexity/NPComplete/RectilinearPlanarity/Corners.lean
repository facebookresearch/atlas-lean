/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Corners

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open StatMech.Onsager StatMech.Onsager.BaseCase
open StatMech.Onsager.GeneralUmlaufsatz

open StatMech.Onsager.Orientation

private def square (i : Fin 4) := i

private theorem closedSquare : ∑ i, stepOf (square i) = 0 := by decide +kernel

example : ons_turnPow (square 0) (square (0 + 1)) = 1 := by
  have hs : Function.Injective (pos square) := by
    intro i j
    exact (by decide +kernel : ∀ k l, pos square k = pos square l → k = l) i j
  have he := junction_turn closedSquare hs (by decide) (by decide +kernel) 0 0
    (by decide +kernel)
  have h : (0 : ZMod 2) ≠ leftParity square 0 := by decide +kernel
  simpa only [h, ↓reduceIte] using he

example : siteParity square (2, 0) = siteParity square (2, -1) := by
  exact parity_along_path closedSquare (.single ⟨by decide +kernel, by decide +kernel,
    3, by decide⟩)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
