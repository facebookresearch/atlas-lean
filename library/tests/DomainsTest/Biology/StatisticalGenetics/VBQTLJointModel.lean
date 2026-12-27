/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.VBQTLJointModel

/-!
# Tests for the VBQTL joint expression model

The first test applies `WantedExt.Biology.VBQTLJointModelWanted.vbqtl_joint_model`: under its
joint law, the gene, known-factor and hidden-factor precisions have the product of their Gamma
priors as their joint law. The second checks that without hidden factors the hidden-factor
linear predictor vanishes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace DomainsTest.Biology.StatisticalGenetics.VBQTLJointModel

open WantedExt.Biology.VBQTLJointModelWanted

/-- Under the VBQTL joint law, the three precision blocks have the product of their Gamma priors
as their joint law. -/
theorem map_precisions_vbqtl_joint_model (G J N C K : ℕ)
    (s : Fin N × Fin J → ℝ) (f : Fin C × Fin J → ℝ)
    (aτ bτ aα bα aβ bβ : ℝ) (pAss : unitInterval)
    (haτ : 0 < aτ) (hbτ : 0 < bτ) (haα : 0 < aα) (hbα : 0 < bα)
    (haβ : 0 < aβ) (hbβ : 0 < bβ) :
    ((vbqtl_joint_model G J N C K s f aτ bτ aα bα aβ bβ pAss haτ hbτ haα hbα haβ hbβ).1 :
        Measure (State G J N C K)).map (fun z => z.1.1.1) =
      (Measure.pi fun _ : Fin G => gammaMeasure aτ bτ).prod
        ((Measure.pi fun _ : Fin C => gammaMeasure aα bα).prod
          (Measure.pi fun _ : Fin K => gammaMeasure aβ bβ)) := by
  have h := (vbqtl_joint_model G J N C K s f aτ bτ aα bα aβ bβ pAss haτ hbτ haα hbα haβ
    hbβ).2.2.1
  have hcomp : (fun z : State G J N C K => z.1.1.1) =
      Prod.fst ∘ fun z : State G J N C K => z.1.1 := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (by fun_prop), h.map_eq, rootLaw,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- Without hidden factors, the hidden-factor linear predictor is zero. -/
theorem predictor_two_of_no_hidden_factors (G J N C : ℕ)
    (s : Fin N × Fin J → ℝ) (f : Fin C × Fin J → ℝ) (r : Roots G J N C 0)
    (l : Loadings G C 0) (gj : Fin G × Fin J) :
    predictor G J N C 0 s f r l 2 gj = 0 := by
  simp [predictor]

end DomainsTest.Biology.StatisticalGenetics.VBQTLJointModel
