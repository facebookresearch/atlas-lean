/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Equations

/-!
# Terminal terms in the limit

On a bounded spatial set in three dimensions with unit time horizon, take a
simultaneous limit along a nontrivial filter. A positive-time test pairs with
the full middle terminal datum. The first component has zero terminal datum.
-/

open Set Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann
open Domains.Biology.CancerGenomics.ChemotacticAdjoint

variable {Ω : Set (E 3)} {D : Data Ω 1} {L : Filter ℕ} [L.NeBot]
  {R : ℕ → Run D} {w : Fields Ω 1} (hΩ : Bornology.IsBounded Ω) (hw : Limits L R w)
  {ψ : E 3 × ℝ → ℝ} (h : IsSpaceTimeTestFunction (univ ×ˢ Ioi 0) ψ)

include hw hΩ

example : ⟪w.q, jointD Ω 1 h (0, 1)⟫ + D.b * gradPair w.dq h =
    D.b * ⟪D.forceQ w.p w.q w.r w.vp w.vr, joint Ω 1 h⟫ +
      ⟪D.terminal, test Ω (section_test h 1)⟫ :=
  (hw.equations hΩ).q ψ h

example : ⟪w.p, jointD Ω 1 h (0, 1)⟫ = ⟪w.vp, joint Ω 1 h⟫ :=
  (hw.equations hΩ).vp ψ h
