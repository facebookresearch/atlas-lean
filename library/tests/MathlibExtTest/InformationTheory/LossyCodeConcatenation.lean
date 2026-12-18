/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.LossyCodeConcatenation

open InformationTheory Finset Real Filter
open scoped Topology

-- A noiseless binary source at zero Hamming budget is feasible at every block length.
example := by
  let d := fun x y : Bool => if x=y then (0:ℝ) else 1
  have h := lossy_code_concatenation (fun _ : Bool => (1:ℝ)/2) (by norm_num) (by norm_num)
    d (by intro x y; dsimp [d]; split <;> norm_num) 0
  have limits := h (by intro n; refine ⟨_,id,rfl,?_⟩; simp [d])
  exact limits.2.2.1 1 2
