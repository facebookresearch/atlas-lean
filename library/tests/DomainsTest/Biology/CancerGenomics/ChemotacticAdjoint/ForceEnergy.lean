/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticAdjoint.ForceEnergy

/-!
# No energy after a given time

When the remaining energy is zero, all three integrated homogeneous
forces vanish.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann
open Domains.Biology.CancerGenomics.ChemotacticAdjoint

variable {Ω : Set (E 3)}
local notation "μ" => Measure.restrict volume (Ioo (0 : ℝ) 1)

example (D : Data Ω 1) (w : Fields Ω 1) (t : ℝ) (ht : later μ w.energy t = 0) :
    later μ (slice (D.a • D.forceP w.p w.q w.r)) t = 0 ∧
    later μ (slice (D.reaction w)) t = 0 ∧ later μ (slice (D.forceR w.p w.q w.r)) t = 0 := by
  obtain ⟨_, _, _, _, _, _, hp, hq, hr⟩ := D.force_energy w
  simpa [ht] using And.intro (hp t) (And.intro (hq t) (hr t))
