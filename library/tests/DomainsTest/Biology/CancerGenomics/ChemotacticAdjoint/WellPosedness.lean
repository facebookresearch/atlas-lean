/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticAdjoint.WellPosedness

/-!
# Adjoint at the lower admissible control

For a strong state at the lower control, select a solution and compare
any other solution to it up to null sets of the cylinder.
-/

open MeasureTheory
open Domains.Biology.CancerGenomics.ChemotacticTumourControl
open WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted

example {M : Model} (hM : M.Assumptions) {c : CostData} (hc : c.Assumptions M)
    {B : ControlBox} (hB : B.Assumptions M) {μb φb σb : SpaceTime → ℝ}
    (hy : M.IsStateSolution B.lower μb φb σb) :
    ∃ p q r, M.IsAdjointSolution c B.lower μb φb σb p q r ∧
      ∀ x y z, M.IsAdjointSolution c B.lower μb φb σb x y z →
        x =ᵐ[volume.restrict M.Q] p ∧ y =ᵐ[volume.restrict M.Q] q ∧
          z =ᵐ[volume.restrict M.Q] r := by
  obtain ⟨⟨p, q, r, h⟩, hu⟩ := exists_unique_adjointSolution M hM c hc B hB B.lower
    (M.lower_mem_admissibleControls hB) μb φb σb hy
  exact ⟨p, q, r, h, fun x y z hx => hu x y z p q r hx h⟩
