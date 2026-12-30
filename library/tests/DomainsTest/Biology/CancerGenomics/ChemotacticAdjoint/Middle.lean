/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Middle

/-!
# Zero representatives and the tracking error

When the fields and both gradients in the middle equation are represented
by zero, the two tracking terms cancel on every positive-time test.
-/

open MeasureTheory Set
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl
open Domains.Biology.CancerGenomics.ChemotacticAdjoint

variable {M : Model} {c : CostData} {ū : Control} {μb φb σb : SpaceTime → ℝ}
  {D : Data M.Ω M.T} {w : Fields M.Ω M.T}

local notation "ν" => Measure.prod (Measure.restrict volume M.Ω)
  (Measure.restrict volume (Ioo 0 M.T))

example (hd : Matches M c ū μb φb σb D) (hw : Equations D w)
    (hp : ⇑w.p =ᵐ[ν] 0) (hq : ⇑w.q =ᵐ[ν] 0) (hr : ⇑w.r =ᵐ[ν] 0)
    (hdq : ∀ j, ⇑(w.dq j) =ᵐ[ν] 0) (hdr : ∀ j, ⇑(w.dr j) =ᵐ[ν] 0)
    {ψ : SpaceTime → ℝ} (h : IsSpaceTimeTestFunction (univ ×ˢ Ioi 0) ψ) :
    c.b₁ * (∫ z in M.Q, (φb z - c.targetQ z) * ψ z) +
      c.b₂ * (∫ x in M.Ω, (φb (x, M.T) - c.targetΩ x) * ψ (x, M.T)) = 0 := by
  simpa using ((hd.middle (w := w) (Dq := 0) (Dr := 0) hp hq hr hdq hdr hw.vp hw.r).mp
    hw.q ψ h).symm
