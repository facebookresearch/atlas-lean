/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CornerFreeGridColors

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example (z : Fin 18 → Fin 18 → Fin 1) :
    ∃ x y d : ℕ, 0 < d ∧ ∃ (hx : x+d < 18) (hy : y+d < 18),
      z ⟨x,by omega⟩ ⟨y,by omega⟩ = z ⟨x+d,hx⟩ ⟨y,by omega⟩ ∧
      z ⟨x,by omega⟩ ⟨y,by omega⟩ = z ⟨x,by omega⟩ ⟨y+d,hy⟩ := by
  apply corner_free_grid_colors z
  decide
