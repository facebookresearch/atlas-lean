/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Truth
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded Grid

example : Kernel.KernelFeasible (ArrayData.mk 1 2 (fun _ c => c)).graph := by
  apply (ArrayData.feasible_iff _ (by simp)).mpr
  refine ⟨fun _ => true, ?_⟩
  intro r hr
  rfl

example : ¬Kernel.KernelFeasible (ArrayData.mk 2 1 (fun r _ => r+1)).graph := by
  rw [ArrayData.feasible_iff _ (by simp)]
  rintro ⟨x, h⟩
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  simp [ArrayData.scan, Tile.east] at a b
  simp [a] at b
