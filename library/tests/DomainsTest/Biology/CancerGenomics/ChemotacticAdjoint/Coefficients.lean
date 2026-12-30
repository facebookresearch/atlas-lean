/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Coefficients

/-!
# Vanishing terminal tracking

The lower bound of a consistent box is admissible. For a strong state at
that control, a zero terminal cost weight gives zero middle terminal data.
-/

open MeasureTheory
open Domains.Biology.CancerGenomics.ChemotacticTumourControl
open Domains.Biology.CancerGenomics.ChemotacticAdjoint

example {M : Model} {c : CostData} {B : ControlBox} (hM : M.Assumptions)
    (hc : c.Assumptions M) (hB : B.Assumptions M) (hz : c.b₂ = 0)
    {μb φb σb : SpaceTime → ℝ} (hy : M.IsStateSolution B.lower μb φb σb) :
    ∃ D, Matches M c B.lower μb φb σb D ∧ D.terminal = 0 := by
  obtain ⟨D, hd⟩ := exists_matches hM hc (M.lower_mem_admissibleControls hB) hy
  refine ⟨D, hd, Lp.ext (hd.terminal.trans ?_)⟩
  simpa [hz] using! (Lp.coeFn_zero ℝ 2 (volume.restrict M.Ω)).symm
