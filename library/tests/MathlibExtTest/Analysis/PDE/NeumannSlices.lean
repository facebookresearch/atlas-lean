/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannSlices

/-!
# Pairing with a time-independent spatial test

The tensor with time factor one recovers integration of the spatial pairing.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

example {U : Set (E 3)} (u : SpaceTimeL2 U 1) (v : ScalarL2 U) :
    ∃ w : SpaceTimeL2 U 1,
      (∀ᵐ t ∂volume.restrict (Ioo 0 1), slice w t = v) ∧
      ⟪u, w⟫ = ∫ t in Ioo 0 1, ⟪slice u t, v⟫ := by
  have h : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Ioo 0 1)) := memLp_const 1
  exact ⟨tensor v h, by simpa using slice_tensor v h, by simpa using (inner_tensor u v h).2⟩
