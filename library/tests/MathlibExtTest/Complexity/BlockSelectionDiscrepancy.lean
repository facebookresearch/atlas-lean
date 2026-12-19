/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BlockSelectionDiscrepancy

open BooleanCube Finset
open scoped BigOperators

-- With no selected point per block because there are no blocks, the character is constant.
open scoped Classical in
example (e : (Σ _ : Fin 0, Unit) ≃ Fin 0) (A : Finset (BoolCube 0)) :
    |𝔼 x, if x ∈ A then (1 : ℝ) else 0| ≤ 1 := by
  simpa using block_selection_discrepancy (fun _ : Fin 0 => Unit) e A univ
