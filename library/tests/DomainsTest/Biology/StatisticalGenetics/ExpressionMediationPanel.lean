/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.ExpressionMediationPanel
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory StatisticalGenetics.ExpressionMediation
open MathlibExt.Biology.StatisticalGenetics.LDScore

namespace ExpressionMediationPanelTest

-- Two individuals, one marker and one gene. All trait variance goes through expression.
private def panel (_ : Unit) : Matrix (Fin 2) (Fin 1) ℝ :=
  fun n _ => if n = 0 then 1 else -1

example :
    causalMediatedHeritability ((Measure.dirac ()).prod (uniformOn (Set.univ : Set (Fin 2))))
      (Finset.univ : Finset (Fin 1)) (fun j z => panel z.1 z.2 j)
      (fun _ _ _ => 1) (fun _ _ => 1) = 1 := by
  have hX : IsStandardized (panel ()) := by
    intro j
    norm_num [panel, Fin.sum_univ_two]
  have h := heritability_decomposition (μ := Measure.dirac ()) (X := panel)
    (B := fun _ (_ : Fin 1) _ => 1) (α := fun _ _ => 1) (γ := fun _ _ => 0)
    (ε := fun _ _ => 0) (D := Finset.univ) (a := 1) (q := 0)
    (fun _ _ => Measurable.of_discrete)
    (ae_of_all _ fun _ => ⟨hX, fun j k hjk => (hjk (Subsingleton.elim j k)).elim⟩)
    (fun _ => aemeasurable_const) (fun _ _ => aemeasurable_const)
    (ae_of_all _ fun _ => by norm_num [phenotype, mediatedEffect, panel, Fin.sum_univ_two])
    (fun _ _ => memLp_const _) (by
      constructor
      · exact measurable_iff_comap_le.mp measurable_const
      · exact fun _ _ => memLp_const _
      · intro i _ j _
        simp [Subsingleton.elim i j, Pi.mul_def])
    (fun _ => memLp_const _) (by simp)
  simpa [meanCisHeritability, cisHeritability] using h.2.1

end ExpressionMediationPanelTest
