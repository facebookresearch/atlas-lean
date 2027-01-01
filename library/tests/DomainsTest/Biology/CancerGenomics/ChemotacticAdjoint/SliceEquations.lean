/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticAdjoint.SliceEquations

/-!
# Testing by the unknown on a slice

On a smooth bounded domain in three dimensions, test the integrated zero-terminal
equation with unit diffusion by the field's own slice and weak gradient at almost
every time in `(0, 1)`.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann
open Domains.Biology.CancerGenomics.ChemotacticAdjoint

example {Ω : Set (E 3)} (hΩ : IsSmoothBoundedDomain Ω)
    {u F : SpaceTimeL2 Ω 1} {g : Fin 3 → SpaceTimeL2 Ω 1}
    (h : ZeroTerminal u 1 g F) (hg : WeakGrad u g) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 1), ‖slice u t‖ ^ 2 + ⟪gradLater g t, gradSlice g t⟫ =
      ⟪later (volume.restrict (Ioo 0 1)) (slice F) t, slice u t⟫ := by
  filter_upwards [h.slices hΩ one_pos, hg.slices] with t ht hd
  simpa [real_inner_self_eq_norm_sq] using ht _ _ hd
