/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Active
open MetaMathlibExt.Complexity.NPComplete PlanarKernelDegreeBounded

example : labels [(0,2), (2,0)] = [0,2,2,0] := rfl

example : entering [(0,2), (2,0), (3,0)] 0 = 2 ∧ leaving [(0,2), (2,0), (3,0)] 0 = 1 :=
  by decide

example : Kernel.KernelFeasible (42, [(0,2)]) := by
  apply (kernel_iff (by simp [Kernel.WellFormed])).mpr
  refine ⟨fun i => decide (i ≠ 0), fun x => ?_⟩
  simp

example {n : ℕ} : Kernel.KernelFeasible (n, []) := by
  apply (kernel_iff (by simp [Kernel.WellFormed])).mpr
  exact ⟨fun _ => true, by simp [Solves]⟩
