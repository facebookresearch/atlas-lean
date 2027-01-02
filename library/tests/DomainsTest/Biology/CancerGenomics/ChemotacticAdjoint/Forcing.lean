/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Forcing

/-!
# Averaged source on the terminal cell

At the first step the middle force uses the prescribed terminal value and
the current rates. Its pairing passes to each simultaneous limit.
-/

open Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
open Domains.Biology.CancerGenomics.ChemotacticAdjoint

variable {Ω : Set (E 3)} {D : Data Ω 1}

example (r : Run D) (h : 0 < r.grid.count) :
    IsStep (D.b * r.grid.h) D.terminal
      (r.grid.average 0 (D.forceQ (r.old Node.p) (r.old Node.q) (r.old Node.r)
        (r.rate Node.p) (r.rate Node.r))) (r.x 1).q (r.x 1).dq := by
  simpa only [r.scheme.initial, Data.start] using r.stepQ 0 h

example {L : Filter ℕ} {R : ℕ → Run D} {w : Fields Ω 1} (h : Limits L R w)
    (v : SpaceTimeL2 Ω 1) :
    Tendsto (fun i => ⟪D.forceQ ((R i).old Node.p) ((R i).old Node.q) ((R i).old Node.r)
      ((R i).rate Node.p) ((R i).rate Node.r), v⟫) L (𝓝 ⟪D.forceQ w.p w.q w.r w.vp w.vr, v⟫) :=
  Against.fixed h.forceQ v
