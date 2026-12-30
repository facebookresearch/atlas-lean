/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.NeymanScottGroups
import MathlibExt.Probability.Statistics.PanelWithin

/-! # Tests of the Neyman–Scott Gaussian group model -/

namespace MathlibExtTest.Probability.Statistics.NeymanScottGroups

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.NeymanScott
open scoped NNReal

-- The coordinates under the product of the laws `N(α i, σ²)` form a Gaussian group model, so
-- the hypotheses of the model can hold together.
example {n T : ℕ} (hn : 1 ≤ n) (hT : 2 ≤ T) (α : Fin n → ℝ) (σsq : ℝ≥0) (hσ : 0 < σsq) :
    IsGaussianGroupModel (Measure.pi fun p : Fin n × Fin T => gaussianReal (α p.1) σsq) α σsq
      (fun i t x => x (i, t)) := by
  have hind : iIndepFun
      (fun p : Fin n × Fin T => fun x : Fin n × Fin T → ℝ => x (p.1, p.2) - α p.1)
      (Measure.pi fun p : Fin n × Fin T => gaussianReal (α p.1) σsq) :=
    iIndepFun_pi (X := fun (p : Fin n × Fin T) (y : ℝ) => y - α p.1) fun _ => by fun_prop
  have hlaw (i : Fin n) (t : Fin T) : HasLaw (fun x : Fin n × Fin T → ℝ => x (i, t) - α i)
      (gaussianReal 0 σsq) (Measure.pi fun p : Fin n × Fin T => gaussianReal (α p.1) σsq) := by
    refine ⟨Measurable.aemeasurable (by fun_prop), ?_⟩
    have h1 : (Measure.pi fun p : Fin n × Fin T => gaussianReal (α p.1) σsq).map
        (fun x => x (i, t)) = gaussianReal (α i) σsq :=
      (measurePreserving_eval (fun p : Fin n × Fin T => gaussianReal (α p.1) σsq) (i, t)).map_eq
    have h2 : (Measure.pi fun p : Fin n × Fin T => gaussianReal (α p.1) σsq).map
        (fun x => x (i, t) - α i) =
        ((Measure.pi fun p : Fin n × Fin T => gaussianReal (α p.1) σsq).map
          (fun x => x (i, t))).map (fun y => y - α i) :=
      (Measure.map_map (g := fun y : ℝ => y - α i) (f := fun x : Fin n × Fin T → ℝ => x (i, t))
        (by fun_prop) (by fun_prop)).symm
    rw [h2, h1, gaussianReal_map_sub_const, sub_self]
  exact ⟨hn, hT, hσ, hind, hlaw⟩

-- With no observation the group likelihood is the empty product `1`.
example (y : Fin 0 → ℝ) (a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) : groupLikelihood y a v hv = 1 := by
  simp [groupLikelihood]

-- A group whose observations all agree has within-group sum of squares `0`.
example (c : ℝ) (i : Fin 2) : withinSumSq (fun (_ : Fin 2) (_ : Fin 3) => c) i = 0 := by
  have h : groupMean Prod.fst (fun _ : Fin 2 × Fin 3 => c) i = c := by
    rw [MathlibExt.Probability.Statistics.PanelWithin.groupMean_fst]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  simp [withinSumSq, h]

end MathlibExtTest.Probability.Statistics.NeymanScottGroups
