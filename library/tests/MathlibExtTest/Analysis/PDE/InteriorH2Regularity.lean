/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.InteriorH2Regularity

/-!
# Interior regularity of a Poisson solution on a ball

Apply the estimate to the Dirichlet solution on the radius-two ball with constant forcing one.
Its gradient has square-integrable weak partials on the concentric unit ball.
-/

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted

example : ∃ u : E 2 → ℝ, IsWeakSolutionOn (Metric.ball 0 2) laplacianCoeff 0 0 (fun _ => 1) u ∧
    ∃ Du : Fin 2 → E 2 → ℝ, (∀ i, IsWeakPartialDerivOn (Metric.ball 0 1) i u (Du i)) ∧
      ∀ i j, ∃ v, MemLp v 2 (volume.restrict (Metric.ball 0 1)) ∧
        IsWeakPartialDerivOn (Metric.ball 0 1) j (Du i) v := by
  obtain ⟨hU, hUb, hs, ha, hbd, hb, hc, hθ, hell, hV, hVc, hVU⟩ :=
    interior_H2_regularity_hypotheses_laplacian 2
  let : IsFiniteMeasure ((volume : Measure (E 2)).restrict (Metric.ball 0 2)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono (subset_closure (s := Metric.ball (0 : E 2) 2))).trans_lt
        hUb.isCompact_closure.measure_lt_top).ne
  have hf : MemLp (fun _ : E 2 => (1 : ℝ)) 2 (volume.restrict (Metric.ball 0 2)) := memLp_const _
  obtain ⟨u, -, hu, -⟩ := existsUnique_weakSolution_poisson (n := 2) (by decide) hU hUb hf
  obtain ⟨C, hC⟩ := interior_H2_regularity hU hUb laplacianCoeff 0 0 hs ha hbd hb hc hθ hell
    hV hVc hVU
  obtain ⟨Du, D2, hDu, hD2, -⟩ := hC u _ hf hu
  exact ⟨u, hu, Du, fun i => (hDu i).2, fun i j => ⟨D2 i j, hD2 i j⟩⟩
