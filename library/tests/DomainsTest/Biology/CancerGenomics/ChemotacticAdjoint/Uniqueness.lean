/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Uniqueness

/-!
# Uniqueness across grids

On a smooth bounded domain in three dimensions with unit time horizon, two
simultaneous limits for the same data have the same three L² values, even for
unrelated nontrivial filters and runs.
-/

open Filter
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticAdjoint

example {Ω : Set (E 3)} {D : Data Ω 1} {w z : Fields Ω 1} (hΩ : IsSmoothBoundedDomain Ω)
    {L K : Filter ℕ} [L.NeBot] [K.NeBot] {R S : ℕ → Run D}
    (hw : Limits L R w) (hz : Limits K S z) : w.p = z.p ∧ w.q = z.q ∧ w.r = z.r :=
  (hw.equations hΩ.isBounded).unique (hz.equations hΩ.isBounded) hΩ one_pos
